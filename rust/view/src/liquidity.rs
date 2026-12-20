//! One source-bound execution inventory shared by the economic compiler and custody.
//!
//! An inverse-book law permits deriving an alternative native route from one canonical book
//! observation. A later or earlier callback for the alias is retained as separate evidence; its
//! quantity is not combined with the authoritative quantity. Without that cited law, distinct
//! native books remain distinct resources even when their terminal payouts are complementary.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use exact::instant::UtcInstant;
use exact::liquidity::{ResourceCapacity, RouteCapacity, RouteUse};
use exact::name::Agreement;
use exact::num::{Cmp, Mag, Sign, Q};
use exact::schema::{ParamValue, Side};

use crate::market::{Folded, Market, SocketBook};
use crate::{
    scoped_key, DispatchOutcome, Key, LifecycleKind, Listing, ReserveKey, SharedResourceKey,
    VenueTermRecord, VenueTermRule, View,
};

/// Collision-free native execution identity. The rational price and scoped name remain values,
/// not hashes or formatted strings; the quantity belongs to the inventory and its observation.
#[derive(Clone, PartialEq, Eq)]
pub struct NativeRouteKey {
    pub origin: String,
    pub listing: Agreement,
    pub side: Side,
    pub price: Q,
}

impl Ord for NativeRouteKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.origin
            .cmp(&other.origin)
            .then_with(|| {
                self.listing
                    .id()
                    .registry()
                    .cmp(other.listing.id().registry())
            })
            .then_with(|| self.listing.id().code().cmp(other.listing.id().code()))
            .then_with(|| matches!(self.side, Side::Buy).cmp(&matches!(other.side, Side::Buy)))
            .then_with(|| rational_order(&self.price, &other.price))
    }
}

impl PartialOrd for NativeRouteKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn rational_order(left: &Q, right: &Q) -> Ordering {
    match left.compare(right) {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}

fn flip(side: Side) -> Side {
    match side {
        Side::Buy => Side::Sell,
        Side::Sell => Side::Buy,
    }
}

fn resource_key(key: &NativeRouteKey) -> SharedResourceKey {
    SharedResourceKey {
        origin: key.origin.clone(),
        canonical_listing: key.listing.clone(),
        canonical_side: key.side,
        canonical_price: key.price.clone(),
    }
}

fn native_resource_key(key: &SharedResourceKey) -> NativeRouteKey {
    NativeRouteKey {
        origin: key.origin.clone(),
        listing: key.canonical_listing.clone(),
        side: key.canonical_side,
        price: key.canonical_price.clone(),
    }
}

/// Complete source context of the current canonical book. Numeric counters from different
/// streams or epochs are never treated as comparable observations.
#[derive(Clone, PartialEq, Eq)]
pub struct BookObservation {
    pub origin: String,
    pub listing: Agreement,
    pub stream_id: u64,
    pub epoch: u64,
    pub cut: u64,
    pub sequence: Option<u64>,
}

impl BookObservation {
    /// The observation of `book`, the full book of `listing` on `origin` as one socket stated it.
    pub fn of(origin: &str, listing: &Agreement, book: &SocketBook) -> Self {
        Self {
            origin: origin.to_owned(),
            listing: listing.clone(),
            stream_id: book.stream_id,
            epoch: book.epoch,
            cut: book.cut,
            sequence: book.last_sequence,
        }
    }
}

impl Ord for BookObservation {
    fn cmp(&self, other: &Self) -> Ordering {
        self.origin
            .cmp(&other.origin)
            .then_with(|| {
                self.listing
                    .id()
                    .registry()
                    .cmp(other.listing.id().registry())
            })
            .then_with(|| self.listing.id().code().cmp(other.listing.id().code()))
            .then_with(|| self.stream_id.cmp(&other.stream_id))
            .then_with(|| self.epoch.cmp(&other.epoch))
            .then_with(|| self.cut.cmp(&other.cut))
            .then_with(|| self.sequence.cmp(&other.sequence))
    }
}

impl PartialOrd for BookObservation {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// The selected effective, scoped governing term and its recorded declaration lineage.
#[derive(Clone, PartialEq, Eq)]
pub struct SharedBookMirrorBinding {
    pub canonical_listing: Agreement,
    pub term: VenueTermRecord,
    pub records: Vec<Mag>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirrorResolutionError {
    ConflictingRules { term_ids: Vec<String> },
    MissingProvenance { term_id: String },
    InvalidRule { term_id: String },
    MissingRetainedSource { term_id: String, doc_key: String },
    ConflictingSource { term_id: String, doc_key: String },
    SupersededSource { term_id: String, doc_key: String },
}

#[derive(Clone, PartialEq, Eq)]
pub struct ResourceBinding {
    pub id: u64,
    pub key: SharedResourceKey,
    pub observation: Arc<BookObservation>,
    pub records: Arc<[Mag]>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct RouteBinding {
    pub id: u64,
    pub key: NativeRouteKey,
    pub resource_key: SharedResourceKey,
    pub authoritative: Arc<BookObservation>,
    pub native_observation: Option<Arc<BookObservation>>,
    pub mirror: Option<Arc<SharedBookMirrorBinding>>,
    pub records: Arc<[Mag]>,
}

#[derive(Clone, PartialEq, Eq)]
pub enum LiquidityObligationKind {
    ListingMissing,
    AuthoritativeBookMissing { canonical_listing: Agreement },
    GoverningRule { error: MirrorResolutionError },
    ResourceConflict { key: SharedResourceKey },
    RouteConflict { key: NativeRouteKey },
}

#[derive(Clone, PartialEq, Eq)]
pub struct LiquidityObligation {
    pub origin: String,
    pub listing: Agreement,
    pub kind: LiquidityObligationKind,
    pub records: Vec<Mag>,
}

/// Immutable identity of the resource consumed by a recorded native order intent.
#[derive(Clone, PartialEq, Eq)]
pub struct RecordedRouteUse {
    pub native: NativeRouteKey,
    pub resource: SharedResourceKey,
    pub observation: BookObservation,
    pub quantity: Q,
    pub mirror_term: Option<VenueTermRecord>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct RecordedLiquidityReservation {
    pub cut: u64,
    pub uses: Vec<RecordedRouteUse>,
    /// An exclusive native solicitation consumes bilateral capacity.
    pub solicitation: Option<String>,
}

impl RecordedLiquidityReservation {
    /// A refusal can return a resource only if this submission has no
    /// conflicting acceptance, uncertain dispatch, or live liability.
    pub fn definitively_refused(&self, view: &View, key: &ReserveKey) -> bool {
        let Some(dispatches) = view.liquidity_dispatches().get(key) else {
            return false;
        };
        !view.open_reserves().contains_key(key)
            && dispatches.iter().any(|(cut, _)| *cut >= self.cut)
            && dispatches.iter().all(|(_, outcome)| matches!(
                outcome, DispatchOutcome::PreSendRefused | DispatchOutcome::VenueRejected
            ))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiquidityReservationConflict {
    pub key: ReserveKey,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReservationBindingReason {
    ConflictingRecord,
    MissingRecord,
    MissingNativeRoute,
    ResourceChanged,
    MirrorRuleChanged,
    InvalidQuantity,
    ObservationRegressed,
    ClosureEvidenceMissing,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReservationBindingError {
    pub reservation: ReserveKey,
    pub use_index: Option<usize>,
    pub reason: ReservationBindingReason,
}

impl std::fmt::Display for ReservationBindingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "liquidity reservation {:?}, use {:?}: {:?}",
            self.reservation, self.use_index, self.reason
        )
    }
}

impl std::error::Error for ReservationBindingError {}

/// Positive integer IDs are local indices of this complete inventory. Persistence uses the
/// full bindings, so discovering another resource cannot change an outstanding order's identity.
#[derive(Clone, Default)]
pub struct LiquidityInventory {
    pub resources: Vec<ResourceCapacity>,
    pub routes: Vec<RouteCapacity>,
    pub resource_bindings: Vec<ResourceBinding>,
    pub route_bindings: Vec<RouteBinding>,
    pub obligations: Vec<LiquidityObligation>,
    eligible_books: BTreeMap<(String, Key), Agreement>,
}

// A price level borrows its quantity from the immutable cut. Every level on one book
// shares its observation. The insertion index links a route to one pending resource;
// published IDs are assigned only after conflict removal, in canonical key order.
struct PendingResource {
    index: usize,
    observation: Arc<BookObservation>,
    capacity: Q,
    records: Arc<[Mag]>,
}

struct PendingRoute {
    resource: usize,
    capacity: Q,
    observation: Arc<BookObservation>,
    native_observation: Option<Arc<BookObservation>>,
    mirror: Option<Arc<SharedBookMirrorBinding>>,
    records: Arc<[Mag]>,
}

fn extend_records(target: &mut Vec<Mag>, additional: &[Mag]) {
    target.extend_from_slice(additional);
    target.sort_unstable_by(|a, b| match a.compare(b) {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    });
    target.dedup_by(|a, b| matches!(a.compare(b), Cmp::Equal));
}

fn lifecycle_targets(listing: &Listing) -> Vec<Key> {
    let mut targets = vec![scoped_key(listing.agreement.id())];
    for param in &listing.params {
        if let ParamValue::Agreement { agreement } = &param.value {
            let key = scoped_key(agreement.id());
            if !targets.contains(&key) {
                targets.push(key);
            }
        }
    }
    targets
}

pub(crate) fn retired_parts(
    view: &View,
    origin: &str,
    agreement: &Agreement,
    close: &crate::ScheduledTradingClose,
    targets: &[Key],
    at: &UtcInstant,
) -> bool {
    if view.is_in_maintenance(origin) || view.payout_fix(agreement).is_some() {
        return true;
    }
    match close {
        crate::ScheduledTradingClose::Declared(close) if !at.strictly_before(close) => return true,
        crate::ScheduledTradingClose::Conflicting(_) => return true,
        crate::ScheduledTradingClose::Declared(_) | crate::ScheduledTradingClose::Absent => {}
    }
    targets.iter().any(|key| {
        view.lifecycle_signals()
            .get(key)
            .and_then(|history| {
                history
                    .iter()
                    .filter(|event| {
                        event.origin == origin
                            && !matches!(event.kind, LifecycleKind::CorporateAction)
                            && event.effective_at.as_ref().is_none_or(|effective| {
                                !matches!(effective.ticks_ns().compare(at.ticks_ns()), Cmp::Greater)
                            })
                    })
                    .max_by_key(|event| event.cut)
            })
            .is_some_and(|event| {
                matches!(
                    event.kind,
                    LifecycleKind::Halted | LifecycleKind::Closed | LifecycleKind::Finalized
                )
            })
    })
}

/// Lifecycle is checked at query time as well as when frames are folded. A delayed snapshot
/// after a halt cannot make the listing executable again without an observed activation/resume.
pub fn retired(view: &View, origin: &str, listing: &Listing, at: &UtcInstant) -> bool {
    let close = listing.scheduled_trading_close();
    let targets = lifecycle_targets(listing);
    retired_parts(view, origin, &listing.agreement, &close, &targets, at)
}

/// A native price and an execution resource have distinct identities. For
/// an inverse market the conId, payout and wire stay native; both the price
/// and its receipt come from the publisher-designated opposite side.
pub struct ExecutionBook<'a> {
    /// The listing whose book is authoritative: the order's own, or the mirror's canonical one.
    pub canonical: Agreement,
    pub authority: &'a SocketBook,
    pub mirror: Option<SharedBookMirrorBinding>,
}

impl ExecutionBook<'_> {
    pub fn canonical(&self, side: Side, price: &Q) -> (Side, Q) {
        match &self.mirror {
            Some(binding) => {
                let VenueTermRule::SharedBookMirror(rule) = &binding.term.rule else {
                    unreachable!()
                };
                (flip(side), rule.full_payout.sub(price))
            }
            None => (side, price.clone()),
        }
    }

    /// Native bid or ask, with the quantity of its one physical level.
    pub fn touch(&self, side: Side) -> Option<(Q, Q)> {
        let physical = if self.mirror.is_some() {
            flip(side)
        } else {
            side
        };
        let level = match physical {
            Side::Buy => self.authority.bids.first()?,
            Side::Sell => self.authority.asks.first()?,
        };
        let (_, price) = self.canonical(physical, &level.price);
        Some((price, level.qty))
    }
}

impl Folded {
    /// The book an order on `listing` executes against: its own, or the one a cited mirror law
    /// makes authoritative for it, read from the market's cells.
    pub fn execution_book(
        &self,
        origin: &str,
        listing: &Agreement,
        at: &UtcInstant,
    ) -> Option<ExecutionBook<'_>> {
        let view = &self.view;
        let Ok(mirror) = view.shared_book_mirror_binding(origin, listing, at) else {
            return None;
        };
        let canonical = match &mirror {
            Some(m) => &m.canonical_listing,
            None => listing,
        };
        let authority = self.market.book(origin, canonical)?;
        if retired(view, origin, &view.listing(listing)?, at)
            || (mirror.is_some() && retired(view, origin, &view.listing(canonical)?, at))
        {
            return None;
        }
        Some(ExecutionBook { canonical: canonical.clone(), authority, mirror })
    }

    /// Same as [`Self::execution_book`], reusing an already-resolved [`Listing`] so callers never
    /// re-resolve the same listing lineage twice.
    pub fn execution_book_with_listing(
        &self,
        origin: &str,
        listing: &crate::state::Listing,
        at: &UtcInstant,
    ) -> Option<ExecutionBook<'_>> {
        let view = &self.view;
        let Ok(mirror) = view.shared_book_mirror_binding_with_listing(origin, listing, at) else {
            return None;
        };
        let canonical = match &mirror {
            Some(m) => &m.canonical_listing,
            None => &listing.agreement,
        };
        let authority = self.market.book(origin, canonical)?;
        if retired(view, origin, listing, at)
            || (mirror.is_some() && retired(view, origin, &view.listing(canonical)?, at))
        {
            return None;
        }
        Some(ExecutionBook { canonical: canonical.clone(), authority, mirror })
    }
}

/// Maximum total native quantity that can take each side of a book.
/// The boundary level is always retained at its full displayed size.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderReach {
    pub buy: Q,
    pub sell: Q,
}

type Scope = BTreeMap<String, BTreeMap<Key, (Agreement, Option<OrderReach>)>>;

mod prepared;
pub use prepared::PreparedBook;
use prepared::BookPlan;

mod index;
pub use index::{DepthIndex, MenuChanges, PortfolioInventory};
pub(crate) use index::DepthEvents;

fn accumulate(total: &mut Option<OrderReach>, reach: &Option<OrderReach>) {
    match (total.as_mut(), reach) {
        (Some(amount), Some(extra)) => {
            amount.buy = amount.buy.add(&extra.buy);
            amount.sell = amount.sell.add(&extra.sell);
        }
        _ => *total = None,
    }
}

fn mirror_origins(view: &View) -> BTreeSet<&str> {
    view.all_structural_venue_terms()
        .filter(|term| matches!(term.rule, VenueTermRule::SharedBookMirror(_)))
        .map(|term| term.origin.as_str())
        .collect()
}

impl LiquidityInventory {
    pub fn at(folded: &Folded, at: &UtcInstant) -> Self {
        Self::build(&folded.view, &folded.market, at, None)
    }

    /// Project the same inventory onto a roster, never onto a price or
    /// level count. Include every outstanding and already consumed use,
    /// including uses of an alias absent from the proposed roster. Indices
    /// are local: compare native identities, not ordinals, between scopes.
    pub fn for_orders(
        folded: &Folded,
        at: &UtcInstant,
        orders: impl IntoIterator<Item = (String, Agreement)>,
    ) -> Self {
        Self::for_orders_with_market(&folded.view, &folded.market, at, orders)
    }

    /// Like [`Self::for_orders`], reading books from an explicit `market` (such as a single-listing
    /// Plane 2 shared-memory cell snapshot) while keeping all custody reservations and venue terms
    /// from `view` without cloning `view`.
    pub fn for_orders_with_market(
        view: &View,
        market: &Market,
        at: &UtcInstant,
        orders: impl IntoIterator<Item = (String, Agreement)>,
    ) -> Self {
        let books = &view.reservation_index().books;
        if market.cells().len() >= books.len() {
            return Self::for_order_prefixes(view, market, at, orders.into_iter().map(|(o, l)| (o, l, None)));
        }
        // A custody cell can display a reserved route only through its own
        // native book or through a declared mirror. Keep every mirror candidate
        // because a missing authority is itself a binding obligation.
        let mirrors = mirror_origins(view);
        let mut scope = Scope::new();
        for (origin, listing) in orders {
            scope.entry(origin).or_default().insert(scoped_key(listing.id()), (listing, None));
        }
        for cell in market.cells() {
            let key = scoped_key(cell.listing.id());
            if cell.book.is_some() && books.contains_key(&(cell.origin.clone(), key.clone())) {
                scope.entry(cell.origin.clone()).or_default().insert(key, (cell.listing.clone(), None));
            }
        }
        for origin in &mirrors {
            let start = ((*origin).to_owned(), (Vec::new(), Vec::new()));
            for ((venue, key), listing) in books.range(start..).take_while(|((o, _), _)| o == origin) {
                scope.entry(venue.clone()).or_default().insert(key.clone(), (listing.clone(), None));
            }
        }
        Self::include_resting(view, &mut scope);
        Self::compile(view, market, at, Some(&scope), &mirrors)
    }

    /// Project onto quantities reachable from the touch across all accounts.
    /// An unrestricted order or reservation needs the entire native book.
    /// Mirrored origins retain every authoritative level for alias matching.
    pub fn for_order_prefixes(
        view: &View,
        market: &Market,
        at: &UtcInstant,
        orders: impl IntoIterator<Item = (String, Agreement, Option<OrderReach>)>,
    ) -> Self {
        let scope = Self::order_scope(view, orders);
        Self::build(view, market, at, Some(&scope))
    }

    fn order_scope(
        view: &View,
        orders: impl IntoIterator<Item = (String, Agreement, Option<OrderReach>)>,
    ) -> Scope {
        let mut scope = Scope::new();
        let reserved = view.reservation_index().books.iter()
            .map(|((origin, _), listing)| (origin.clone(), listing.clone(), None));
        for (origin, listing, reach) in orders.into_iter().chain(reserved) {
            scope.entry(origin).or_default().entry(scoped_key(listing.id()))
                .and_modify(|(_, total)| accumulate(total, &reach))
                .or_insert((listing, reach));
        }
        Self::include_resting(view, &mut scope);
        scope
    }

    fn include_resting(view: &View, scope: &mut Scope) {
        for resting in view.resting_orders() {
            let origin = resting.key.0;
            let key = scoped_key(resting.listing.id());
            // A maker order can occupy an inverse book even if its submission
            // took no depth and hence supplied no native reservation uses.
            if scope.get(&origin).is_some_and(|books| books.contains_key(&key))
                || view.structural_venue_terms_for(&origin)
                    .any(|term| matches!(term.rule, VenueTermRule::SharedBookMirror(_)))
            {
                scope.entry(origin).or_default().insert(key, (resting.listing, None));
            }
        }
    }

    /// Public discovery has no account, reservation, word or funding inputs.
    pub fn for_quotes(
        folded: &Folded,
        at: &UtcInstant,
        quotes: impl IntoIterator<Item = (String, Agreement)>,
    ) -> Self {
        let mut scope = Scope::new();
        for (origin, listing) in quotes {
            scope
                .entry(origin)
                .or_default()
                .insert(scoped_key(listing.id()), (listing, None));
        }
        Self::build(&folded.view, &folded.market, at, Some(&scope))
    }

    fn build(view: &View, market: &Market, at: &UtcInstant, scope: Option<&Scope>) -> Self {
        let mirrors = mirror_origins(view);
        Self::compile(view, market, at, scope, &mirrors)
    }

    fn compile(
        view: &View, market: &Market, at: &UtcInstant, scope: Option<&Scope>,
        mirror_origins: &BTreeSet<&str>,
    ) -> Self {
        let mut inventory = Self::default();
        let origins: BTreeSet<String> = match scope {
            Some(orders) => orders.keys().cloned().collect(),
            None => market
                .cells()
                .iter()
                .filter(|cell| cell.book.is_some())
                .map(|cell| cell.origin.clone())
                .chain(
                    view.all_structural_venue_terms()
                        .map(|term| term.origin.clone()),
                )
                .collect(),
        };
        if scope.is_none() {
            for cell in market.cells() {
                let Some(book) = &cell.book else {
                    continue;
                };
                if !view.has_listing_key(&scoped_key(cell.listing.id())) {
                    inventory.obligations.push(LiquidityObligation {
                        origin: cell.origin.clone(),
                        listing: cell.listing.clone(),
                        kind: LiquidityObligationKind::ListingMissing,
                        records: vec![Mag::from_u64(book.cut)],
                    });
                }
            }
        }
        let plans = origins.iter().filter_map(|origin| {
            if view.is_in_maintenance(origin) {
                return None;
            }
            let has_mirrors = mirror_origins.contains(origin.as_str());
            let candidates: Box<dyn Iterator<Item = Listing> + '_> = if let Some(selected) = scope {
                Box::new(selected[origin].values().filter_map(|(id, _)| view.listing(id)))
            } else if has_mirrors {
                Box::new(view.resolved_listings())
            } else {
                Box::new(
                    market
                        .cells()
                        .iter()
                        .filter(move |cell| cell.book.is_some() && &cell.origin == origin)
                        .filter_map(|cell| view.listing(&cell.listing)),
                )
            };
            let candidates = candidates.filter_map(move |listing| {
                BookPlan::resolve(view, origin, listing, at, has_mirrors, Some(market))
            });
            Some((origin.clone(), has_mirrors, candidates))
        });
        Self::assemble(market, scope, inventory, plans)
    }

    fn assemble<I, P>(
        market: &Market, scope: Option<&Scope>, mut inventory: Self,
        plans: impl IntoIterator<Item = (String, bool, I)>,
    ) -> Self
    where
        I: IntoIterator<Item = P>,
        P: std::borrow::Borrow<BookPlan>,
    {
        let mut resources: BTreeMap<NativeRouteKey, PendingResource> = BTreeMap::new();
        let mut routes: BTreeMap<NativeRouteKey, PendingRoute> = BTreeMap::new();
        // A book is evidence by its observation; what governs a listing is its declaration
        // lineage, shared across every capacity and route the book backs.
        let mut canonical_records: BTreeMap<BookObservation, Arc<[Mag]>> = BTreeMap::new();
        let mut conflicting_resources = BTreeSet::new();
        let mut conflicting_routes = BTreeSet::new();
        for (origin, has_mirrors, candidates) in plans {
            for candidate in candidates {
                let listing = candidate.borrow();
                let mirror = match &listing.binding {
                    Ok(binding) => binding.clone(),
                    Err(error) => {
                        inventory.obligations.push(LiquidityObligation {
                            origin: origin.clone(),
                            listing: listing.agreement.clone(),
                            kind: LiquidityObligationKind::GoverningRule { error: error.clone() },
                            records: listing.records.clone(),
                        });
                        continue;
                    }
                };
                let native_book = market.book(&origin, &listing.agreement);
                let canonical_listing = match &mirror {
                    Some(binding) => &binding.canonical_listing,
                    None => &listing.agreement,
                };
                let Some(authority) = market.book(&origin, canonical_listing) else {
                    if mirror.is_some() {
                        inventory.obligations.push(LiquidityObligation {
                            origin: origin.clone(),
                            listing: listing.agreement.clone(),
                            kind: LiquidityObligationKind::AuthoritativeBookMissing {
                                canonical_listing: canonical_listing.clone(),
                            },
                            records: listing.records.clone(),
                        });
                    }
                    continue;
                };
                let Some(canonical) = listing.authority_records() else {
                    inventory.obligations.push(LiquidityObligation {
                        origin: origin.clone(),
                        listing: canonical_listing.clone(),
                        kind: LiquidityObligationKind::ListingMissing,
                        records: vec![Mag::from_u64(authority.cut)],
                    });
                    continue;
                };
                if listing.authority_retired {
                    continue;
                }
                inventory.eligible_books.insert(
                    (origin.clone(), scoped_key(listing.agreement.id())),
                    listing.agreement.clone(),
                );
                let observation = Arc::new(BookObservation::of(&origin, canonical_listing, authority));
                let native_observation = if mirror.is_none() {
                    Some(observation.clone())
                } else {
                    native_book.map(|book| Arc::new(BookObservation::of(&origin, &listing.agreement, book)))
                };
                let authority_records = canonical_records
                    .entry(observation.as_ref().clone())
                    .or_insert_with(|| Arc::from(canonical))
                    .clone();
                let records: Arc<[Mag]> = if mirror.is_none() {
                    authority_records.clone()
                } else {
                    let mut records = authority_records.as_ref().to_vec();
                    extend_records(&mut records, &listing.records);
                    if let Some(binding) = &mirror {
                        extend_records(&mut records, &binding.records);
                    }
                    Arc::from(records)
                };
                let reach = scope.filter(|_| !has_mirrors).and_then(|selected| {
                    selected[&origin].get(&scoped_key(listing.agreement.id()))?.1.as_ref()
                });
                for side in [Side::Buy, Side::Sell] {
                    let ladder = if matches!(side, Side::Buy) {
                        &authority.asks
                    } else {
                        &authority.bids
                    };
                    let mut remaining = reach.map(|r| match side {
                        Side::Buy => r.buy.clone(),
                        Side::Sell => r.sell.clone(),
                    });
                    for idx in 0..ladder.len() {
                        let Some(level) = ladder.get(idx) else {
                            break;
                        };
                        if let Some(left) = &mut remaining {
                            if !left.is_positive() {
                                break;
                            }
                            *left = left.sub(&level.qty);
                        }
                        let price = level.price;
                        let qty = level.qty;
                        let canonical_key = NativeRouteKey {
                            origin: origin.clone(),
                            listing: canonical_listing.clone(),
                            side,
                            price: price.clone(),
                        };
                        let (native_side, native_price) =
                            match mirror.as_ref().map(|binding| &binding.term.rule) {
                                Some(VenueTermRule::SharedBookMirror(rule)) => {
                                    (flip(side), rule.full_payout.sub(&price))
                                }
                                _ => (side, price.clone()),
                            };
                        let key = NativeRouteKey {
                            origin: origin.clone(),
                            listing: listing.agreement.clone(),
                            side: native_side,
                            price: native_price,
                        };
                        let resource = if let Some(existing) = resources.get(&canonical_key) {
                            if existing.observation != observation || existing.capacity != qty {
                                conflicting_resources.insert(canonical_key.clone());
                                inventory.obligations.push(LiquidityObligation {
                                    origin: origin.clone(),
                                    listing: listing.agreement.clone(),
                                    kind: LiquidityObligationKind::ResourceConflict {
                                        key: resource_key(&canonical_key),
                                    },
                                    records: records.as_ref().to_vec(),
                                });
                            }
                            existing.index
                        } else {
                            let index = resources.len();
                            resources.insert(
                                canonical_key,
                                PendingResource {
                                    index,
                                    observation: observation.clone(),
                                    capacity: qty.clone(),
                                    records: authority_records.clone(),
                                },
                            );
                            index
                        };
                        let pending = PendingRoute {
                            resource,
                            capacity: qty,
                            observation: observation.clone(),
                            native_observation: native_observation.clone(),
                            mirror: mirror.clone(),
                            records: records.clone(),
                        };
                        if let Some(existing) = routes.get(&key) {
                            if existing.resource != pending.resource
                                || existing.capacity != pending.capacity
                                || existing.observation != pending.observation
                            {
                                conflicting_routes.insert(key.clone());
                                inventory.obligations.push(LiquidityObligation {
                                    origin: origin.clone(),
                                    listing: listing.agreement.clone(),
                                    kind: LiquidityObligationKind::RouteConflict {
                                        key: key.clone(),
                                    },
                                    records: records.as_ref().to_vec(),
                                });
                            }
                        } else {
                            routes.insert(key, pending);
                        }
                    }
                }
            }
        }
        drop(canonical_records);
        let mut indices = vec![None; resources.len()];
        let count = resources.len() - conflicting_resources.len();
        inventory.resources.reserve_exact(count);
        inventory.resource_bindings.reserve_exact(count);
        let mut source_ids: BTreeMap<(String, Key, u64, u64), u64> = BTreeMap::new();
        let mut observation_ids: BTreeMap<BookObservation, u64> = BTreeMap::new();
        for (key, pending) in resources {
            if conflicting_resources.contains(&key) {
                continue;
            }
            indices[pending.index] = Some(inventory.resources.len());
            let id =
                u64::try_from(inventory.resources.len()).expect("resource inventory fits u64") + 1;
            let source_key = (
                pending.observation.origin.clone(),
                scoped_key(pending.observation.listing.id()),
                pending.observation.stream_id,
                pending.observation.epoch,
            );
            let next_source =
                u64::try_from(source_ids.len()).expect("source inventory fits u64") + 1;
            let source = *source_ids.entry(source_key).or_insert(next_source);
            let observation = match observation_ids.get(pending.observation.as_ref()) {
                Some(id) => *id,
                None => {
                    let id = u64::try_from(observation_ids.len())
                        .expect("observation inventory fits u64")
                        + 1;
                    observation_ids.insert(pending.observation.as_ref().clone(), id);
                    id
                }
            };
            inventory.resources.push(ResourceCapacity {
                id,
                source,
                observation,
                capacity: pending.capacity.clone(),
            });
            inventory.resource_bindings.push(ResourceBinding {
                id,
                key: SharedResourceKey {
                    origin: key.origin,
                    canonical_listing: key.listing,
                    canonical_side: key.side,
                    canonical_price: key.price,
                },
                observation: Arc::clone(&pending.observation),
                records: pending.records,
            });
        }
        drop(source_ids);
        drop(observation_ids);
        routes.retain(|key, route| {
            !conflicting_routes.contains(key) && indices[route.resource].is_some()
        });
        inventory.routes.reserve_exact(routes.len());
        inventory.route_bindings.reserve_exact(routes.len());
        for (key, pending) in routes {
            let id = u64::try_from(inventory.routes.len()).expect("route inventory fits u64") + 1;
            let index = indices[pending.resource].expect("retained resource");
            let resource = &inventory.resources[index];
            let resource_id = resource.id;
            inventory.routes.push(RouteCapacity {
                id,
                resource_id,
                source: resource.source,
                observation: resource.observation,
                units: Q::one(),
                capacity: pending.capacity.clone(),
            });
            inventory.route_bindings.push(RouteBinding {
                id,
                key,
                resource_key: inventory.resource_bindings[index].key.clone(),
                authoritative: Arc::clone(&pending.observation),
                native_observation: pending.native_observation,
                mirror: pending.mirror,
                records: pending.records,
            });
        }
        inventory
    }

    pub fn route(&self, key: &NativeRouteKey) -> Option<&RouteBinding> {
        match self
            .route_bindings
            .binary_search_by(|binding| binding.key.cmp(key))
        {
            Ok(index) => Some(&self.route_bindings[index]),
            Err(_) => None,
        }
    }

    pub fn route_capacity(&self, id: u64) -> Option<&RouteCapacity> {
        let index = id.checked_sub(1)?;
        let index = match usize::try_from(index) {
            Ok(index) => index,
            Err(_) => return None,
        };
        self.routes.get(index).filter(|route| route.id == id)
    }

    pub fn resource_capacity(&self, id: u64) -> Option<&ResourceCapacity> {
        let index = id.checked_sub(1)?;
        let index = match usize::try_from(index) {
            Ok(index) => index,
            Err(_) => return None,
        };
        self.resources.get(index).filter(|resource| resource.id == id)
    }

    pub fn resource(&self, key: &SharedResourceKey) -> Option<&ResourceBinding> {
        let native = native_resource_key(key);
        match self
            .resource_bindings
            .binary_search_by(|binding| native_resource_key(&binding.key).cmp(&native))
        {
            Ok(index) => Some(&self.resource_bindings[index]),
            Err(_) => None,
        }
    }

    pub fn routes_for<'a>(
        &'a self,
        origin: &str,
        listing: &Agreement,
    ) -> std::slice::Iter<'a, RouteBinding> {
        let compare = |binding: &RouteBinding| {
            binding
                .key
                .origin
                .as_str()
                .cmp(origin)
                .then_with(|| {
                    binding
                        .key
                        .listing
                        .id()
                        .registry()
                        .cmp(listing.id().registry())
                })
                .then_with(|| binding.key.listing.id().code().cmp(listing.id().code()))
        };
        let start = self
            .route_bindings
            .partition_point(|binding| compare(binding) == Ordering::Less);
        let stop = start
            + self.route_bindings[start..]
                .partition_point(|binding| compare(binding) == Ordering::Equal);
        self.route_bindings[start..stop].iter()
    }

    /// A live, source-bound book exists for this native listing, including an explicitly empty
    /// book or a licensed mirror derived from one authoritative canonical observation.
    pub fn has_native_book(&self, origin: &str, listing: &Agreement) -> bool {
        self.eligible_books
            .contains_key(&(origin.to_owned(), scoped_key(listing.id())))
    }

    pub fn eligible_listings(&self) -> impl Iterator<Item = (&str, &Agreement)> {
        self.eligible_books
            .iter()
            .map(|((origin, _), listing)| (origin.as_str(), listing))
    }
}

impl Folded {
    pub fn liquidity_inventory(&self, at: &UtcInstant) -> LiquidityInventory {
        LiquidityInventory::at(self, at)
    }
}

trait InventoryRead {
    fn local_routes(&self) -> Option<&[RouteBinding]> {
        None
    }
    fn lookup(&self, key: &NativeRouteKey) -> Option<(u64, &RouteBinding)>;
    fn has_resource(&self, key: &SharedResourceKey) -> bool;
    fn capacity(&self, id: u64) -> Option<RouteCapacity>;
    fn shared_capacity(&self, id: u64) -> Option<ResourceCapacity>;
}

impl InventoryRead for LiquidityInventory {
    fn local_routes(&self) -> Option<&[RouteBinding]> {
        Some(&self.route_bindings)
    }
    fn lookup(&self, key: &NativeRouteKey) -> Option<(u64, &RouteBinding)> {
        self.route(key).map(|route| (route.id, route))
    }
    fn has_resource(&self, key: &SharedResourceKey) -> bool {
        self.resource(key).is_some()
    }
    fn capacity(&self, id: u64) -> Option<RouteCapacity> {
        self.route_capacity(id).cloned()
    }
    fn shared_capacity(&self, id: u64) -> Option<ResourceCapacity> {
        self.resource_capacity(id).cloned()
    }
}

fn cap_use(
    inventory: &impl InventoryRead,
    route_rem: &mut BTreeMap<u64, Q>,
    resource_rem: &mut BTreeMap<u64, Q>,
    route_id: u64,
    wanted: &Q,
) -> Option<RouteUse> {
    if !wanted.is_positive() {
        return None;
    }
    let route = inventory.capacity(route_id)?;
    let resource = inventory.shared_capacity(route.resource_id)?;
    let Q::Of {
        sign: Sign::Pos,
        size: units,
    } = &route.units
    else {
        return None;
    };
    let r_left = route_rem
        .entry(route_id)
        .or_insert_with(|| route.capacity.clone());
    let res_left = resource_rem
        .entry(route.resource_id)
        .or_insert_with(|| resource.capacity.clone());
    let max_by_resource = res_left.over(Sign::Pos, units);
    let take = wanted.min(r_left).min(&max_by_resource);
    if !take.is_positive() {
        return None;
    }
    *r_left = r_left.sub(&take);
    *res_left = res_left.sub(&take.mul(&route.units));
    Some(RouteUse {
        route_id,
        quantity: take,
    })
}

impl RecordedRouteUse {
    pub(crate) fn invalid_reason(&self, key: &ReserveKey) -> Option<ReservationBindingReason> {
        if self.quantity.is_negative() {
            return Some(ReservationBindingReason::InvalidQuantity);
        }
        if self.native.origin != key.0
            || self.observation.origin != self.resource.origin
            || self.observation.listing != self.resource.canonical_listing
        {
            return Some(ReservationBindingReason::ResourceChanged);
        }
        None
    }
}

fn bind_reservation_uses_into(
    key: &ReserveKey,
    reservation: &RecordedLiquidityReservation,
    inventory: &impl InventoryRead,
    route_rem: &mut BTreeMap<u64, Q>,
    resource_rem: &mut BTreeMap<u64, Q>,
    uses: &mut Vec<RouteUse>,
) -> Result<(), ReservationBindingError> {
    for (index, usage) in reservation.uses.iter().enumerate() {
        let fail = |reason| ReservationBindingError {
            reservation: key.clone(),
            use_index: Some(index),
            reason,
        };
        if let Some(reason) = usage.invalid_reason(key) {
            return Err(fail(reason));
        }
        let Some((id, route)) = inventory.lookup(&usage.native) else {
            // If the underlying shared resource is still displayed in `inventory` under another
            // route (for example, a mirrored alias halted or its mirror law vanished while the
            // canonical book still quotes that level), fail closed so the shared depth cannot be
            // double-spent. Otherwise neither this route nor any mirror displays depth on that
            // level (the level was swept/cancelled, or its market retired), so zero displayed
            // liquidity remains to exclude and unrelated levels/venues stay admissible.
            if inventory.has_resource(&usage.resource) {
                return Err(fail(ReservationBindingReason::MissingNativeRoute));
            }
            continue;
        };
        if route.resource_key != usage.resource {
            return Err(fail(ReservationBindingReason::ResourceChanged));
        }
        if route.mirror.as_ref().map(|mirror| &mirror.term) != usage.mirror_term.as_ref() {
            return Err(fail(ReservationBindingReason::MirrorRuleChanged));
        }
        if route.authoritative.cut < usage.observation.cut {
            return Err(fail(ReservationBindingReason::ObservationRegressed));
        }
        // A standing reservation cannot exclude more than 100% of the level's currently displayed
        // route and shared-resource capacity: saturating to displayed capacity leaves zero
        // available depth on that level/resource (blocking any new take there) without making
        // unrelated levels, listings, or venues infeasible when displayed depth shrinks.
        if let Some(capped) = cap_use(inventory, route_rem, resource_rem, id, &usage.quantity)
        {
            uses.push(capped);
        }
    }
    Ok(())
}

/// Rebind one recorded liquidity reservation onto `inventory`, appending its `RouteUse`s to
/// `uses`. Used both for folded reservations in [`reserved_uses`] and for pending boundary
/// commitments not yet folded into the view.
pub fn bind_reservation_uses(
    key: &ReserveKey,
    reservation: &RecordedLiquidityReservation,
    inventory: &LiquidityInventory,
    uses: &mut Vec<RouteUse>,
) -> Result<(), ReservationBindingError> {
    let mut route_rem = BTreeMap::new();
    let mut resource_rem = BTreeMap::new();
    bind_reservation_uses_into(
        key,
        reservation,
        inventory,
        &mut route_rem,
        &mut resource_rem,
        uses,
    )
}

/// Rebind every outstanding use to the current complete inventory. Integer IDs never persist
/// across this boundary. A source-generation change preserves the full held quantity; it does
/// not release it. A closed cash reserve is not by itself a liquidity-release certificate.
pub fn reserved_uses(
    view: &View,
    inventory: &LiquidityInventory,
) -> Result<Vec<RouteUse>, ReservationBindingError> {
    reserved_uses_with_extra(view, inventory, &[])
}

/// Like [`reserved_uses`], additionally binding `extra` pending boundary reservations whose
/// intents were sequenced after `view.cut_u64()` and are not yet in `view.liquidity_reservations()`.
pub fn reserved_uses_with_extra(
    view: &View,
    inventory: &LiquidityInventory,
    extra: &[(ReserveKey, &RecordedLiquidityReservation)],
) -> Result<Vec<RouteUse>, ReservationBindingError> {
    rebind(view, inventory, extra)
}

fn rebind(
    view: &View,
    inventory: &impl InventoryRead,
    extra: &[(ReserveKey, &RecordedLiquidityReservation)],
) -> Result<Vec<RouteUse>, ReservationBindingError> {
    check_records(view)?;
    let index = view.reservation_index();
    rebind_rows(
        inventory, extra, &index.consumed,
        index.outstanding.iter().map(|key| {
            (key, view.open_reserves().contains_key(key).then(|| &view.liquidity_reservations()[key]))
        }),
        |key| view.liquidity_reservations().contains_key(key),
        view.resting_orders(),
    )
}

fn check_records(view: &View) -> Result<(), ReservationBindingError> {
    if let Some(key) = view.liquidity_reservation_conflicts().iter().next() {
        return Err(ReservationBindingError {
            reservation: key.clone(),
            use_index: None,
            reason: ReservationBindingReason::ConflictingRecord,
        });
    }
    for (key, reserve) in view.open_reserves() {
        // A reservation records the displayed depth an order the desk sends will take. An order
        // custody holds because the venue states it open rests: it takes none of that depth,
        // and no dispatch recorded a use for it.
        if view.missing_reservation(key, reserve) {
            return Err(ReservationBindingError {
                reservation: key.clone(),
                use_index: None,
                reason: ReservationBindingReason::MissingRecord,
            });
        }
    }
    Ok(())
}

type Consumed = BTreeMap<NativeRouteKey, BTreeSet<(u64, ReserveKey)>>;

fn rebind_rows<'a>(
    inventory: &impl InventoryRead,
    extra: &[(ReserveKey, &RecordedLiquidityReservation)],
    consumed: &Consumed,
    outstanding: impl Iterator<Item = (&'a ReserveKey, Option<&'a RecordedLiquidityReservation>)>,
    recorded: impl Fn(&ReserveKey) -> bool,
    resting: impl IntoIterator<Item = crate::state::Resting>,
) -> Result<Vec<RouteUse>, ReservationBindingError> {
    let mut uses = Vec::new();
    let mut route_rem = BTreeMap::new();
    let mut resource_rem = BTreeMap::new();
    // Keep the original refusal ordering. A receipt at the release cut
    // itself still describes the consumed depth.
    let stale = |route: &RouteBinding| {
        let holds = consumed.get(&route.key)?;
        let cut = route.authoritative.cut;
        if holds.last()?.0 < cut {
            return None;
        }
        holds.iter().rev().take_while(|(at, _)| *at >= cut).map(|(_, key)| key).min()
    };
    let blocked = match inventory.local_routes() {
        Some(routes) if routes.len() < consumed.len() => routes.iter().filter_map(stale).min(),
        Some(_) | None => consumed.keys()
            .filter_map(|native| inventory.lookup(native))
            .filter_map(|(_, route)| stale(route))
            .min(),
    };
    for (key, reservation) in outstanding {
        if blocked.is_some_and(|first| first < key) {
            break;
        }
        let Some(reservation) = reservation else {
            return Err(ReservationBindingError {
                reservation: key.clone(),
                use_index: None,
                reason: ReservationBindingReason::ClosureEvidenceMissing,
            });
        };
        bind_reservation_uses_into(
            key,
            reservation,
            inventory,
            &mut route_rem,
            &mut resource_rem,
            &mut uses,
        )?;
    }
    if let Some(key) = blocked {
        return Err(ReservationBindingError {
            reservation: key.clone(),
            use_index: None,
            reason: ReservationBindingReason::ClosureEvidenceMissing,
        });
    }
    for (key, reservation) in extra {
        if !recorded(key) {
            bind_reservation_uses_into(
                key,
                reservation,
                inventory,
                &mut route_rem,
                &mut resource_rem,
                &mut uses,
            )?;
        }
    }
    // The desk's own resting size is in the depth its book displays. An open order of the
    // desk's occupies the level it rests at by what remains of it, so that much of the level is
    // not depth to take: it is a use of the route that displays it, cumulatively bounded by the
    // level's displayed route and shared-resource capacity. A level the inventory does not hold
    // displays nothing to exclude.
    for resting in resting {
        let native = NativeRouteKey {
            origin: resting.key.0.clone(),
            listing: resting.listing,
            side: flip(resting.side),
            price: resting.price,
        };
        let Some((id, _)) = inventory.lookup(&native) else {
            continue;
        };
        if let Some(capped) = cap_use(
            inventory,
            &mut route_rem,
            &mut resource_rem,
            id,
            &resting.quantity,
        ) {
            uses.push(capped);
        }
    }
    Ok(uses)
}

/// Checked totals for the inventory actually named by reserved and proposed native uses.
#[derive(Clone, PartialEq, Eq)]
pub struct InventoryAdmission {
    pub resource_used: Vec<(u64, Q)>,
    pub route_used: Vec<(u64, Q)>,
}

/// Project inventory with identically zero use before the general exact identity checker.
/// Every reserved/proposed use, every matching native route (including conflicting duplicate
/// IDs), and each whole authoritative resource capacity remains. Both custody and portfolio
/// selection consume this operation; no detached caller capacity replaces the source inventory.
pub fn check_inventory_uses(
    resources: &[ResourceCapacity],
    routes: &[RouteCapacity],
    reserved: &[RouteUse],
    proposed: &[RouteUse],
) -> exact::certificate::Verdict<InventoryAdmission> {
    use exact::certificate::Verdict;
    let route_ids: BTreeSet<u64> = reserved
        .iter()
        .chain(proposed)
        .map(|u| u.route_id)
        .collect();
    let routes: Vec<RouteCapacity> = routes
        .iter()
        .filter(|r| route_ids.contains(&r.id))
        .cloned()
        .collect();
    let resource_ids: BTreeSet<u64> = routes.iter().map(|r| r.resource_id).collect();
    let resources: Vec<ResourceCapacity> = resources
        .iter()
        .filter(|r| resource_ids.contains(&r.id))
        .cloned()
        .collect();
    match exact::liquidity::check_shared_liquidity(&resources, &routes, reserved, proposed) {
        Verdict::Established { checked } => Verdict::Established {
            checked: InventoryAdmission {
                resource_used: resources
                    .iter()
                    .zip(checked.resource_used)
                    .map(|(r, q)| (r.id, q))
                    .collect(),
                route_used: routes
                    .iter()
                    .zip(checked.route_used)
                    .map(|(r, q)| (r.id, q))
                    .collect(),
            },
        },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => Verdict::Refuted {
            kind,
            loc,
            violation,
        },
        Verdict::Rejected { reason } => Verdict::Rejected { reason },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Event, LevelOp, LevelUpdate, SharedBookMirrorRule, Stamp, TermCitation, TermCondition,
        TermScope,
    };
    use exact::certificate::{Verdict, WitnessKind};
    use exact::liquidity::check_shared_liquidity;
    use exact::name::{Asset, Quantity, Scoped, Source};
    use exact::schema::{BookExtent, BookLevel, Digest, Param};

    fn q(value: &str) -> Q {
        exact::decimal::read(value.as_bytes(), exact::decimal::Exponents::None)
            .expect("exact fixture quantity")
    }
    fn agreement(code: &str) -> Agreement {
        Agreement::of(Scoped::of(b"contract", code.as_bytes()))
    }
    fn stamp(cut: u64) -> Stamp {
        Stamp {
            wall_ns: 1_796_880_000_000_000_000 + cut,
            monotonic_ns: cut,
        }
    }
    fn declare(view: &mut crate::Folded, code: &str, cut: u64) {
        view.apply(
            cut,
            stamp(cut),
            &Event::ListingDeclared {
                listing: agreement(code),
                constituting_source: Source::of(Scoped::of(b"publisher", b"contracts")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"exchange")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"exchange", b"FORECASTX")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"full_payout")),
                        value: ParamValue::Scalar { value: Q::one() },
                    },
                ],
                legs: vec![],
            },
        );
    }
    fn mirror() -> VenueTermRecord {
        VenueTermRecord {
            id: "inverse-pricing".to_owned(),
            origin: "venue".to_owned(),
            effective_from: None,
            effective_until: None,
            provenance: vec![TermCitation {
                cells: None,
                version: exact::schema::SourceVersion {
                    source: Source::of(Scoped::of(b"governing-document", b"forecastex_rulebook_pdf")),
                    digest: Digest::from_lower_hex(
                        b"0e75e196d592706afed916e99ec78846c6660d53836c25de38c94c89866f0a0a",
                    )
                    .expect("source digest"),
                },
                file:
                    "sources/0e75e196d592706afed916e99ec78846c6660d53836c25de38c94c89866f0a0a.pdf"
                        .to_owned(),
                from: "(d) Inverse Pricing.".to_owned(),
                through: "Market Participants Bid prices between $0.01 and $0.99.".to_owned(),
            }],
            why: "Source-declared inverse matching capacity".to_owned(),
            scope: TermScope {
                role: None,
                when: vec![TermCondition {
                    term: "exchange".to_owned(),
                    values: vec!["FORECASTX".to_owned()],
                }],
            },
            rule: VenueTermRule::SharedBookMirror(SharedBookMirrorRule {
                canonical_suffix: "_YES".to_owned(),
                mirror_suffix: "_NO".to_owned(),
                full_payout: Q::one(),
            }),
        }
    }
    fn book(view: &mut crate::Folded, code: &str, cut: u64, bid: (&str, &str), ask: (&str, &str)) {
        view.apply(
            cut,
            stamp(cut),
            &Event::BookSnapshot {
                origin: "venue".to_owned(),
                stream_id: 7,
                listing: agreement(code),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: q(bid.0),
                    qty: q(bid.1),
                }],
                asks: vec![BookLevel {
                    price: q(ask.0),
                    qty: q(ask.1),
                }],
                sequence: Some(cut),
            },
        );
    }
    fn retain_mirror_source(view: &mut crate::Folded) {
        let document = crate::source::RetainedSourceDocument::from_bytes(
            Source::of(Scoped::of(b"governing-document", b"forecastex_rulebook_pdf")),
            include_bytes!("../../../rows/evidence/sources/0e75e196d592706afed916e99ec78846c6660d53836c25de38c94c89866f0a0a.pdf").to_vec(),
        );
        assert!(document.version() == &mirror().provenance[0].version);
        view.apply(0, stamp(0), &document.into_event());
    }

    fn setup(with_mirror: bool) -> crate::Folded {
        let mut view = crate::Folded::default();
        retain_mirror_source(&mut view);
        declare(&mut view, "X_YES", 1);
        declare(&mut view, "X_NO", 2);
        if with_mirror {
            view.apply(3, stamp(3), &Event::VenueTermDeclared(mirror()));
        }
        book(&mut view, "X_YES", 10, ("0.6", "3"), ("0.7", "8"));
        book(&mut view, "X_NO", 20, ("0.3", "99"), ("0.4", "99"));
        view
    }
    fn inventory(view: &crate::Folded) -> LiquidityInventory {
        view.liquidity_inventory(&crate::terms::utc_from_wall_ns(stamp(100).wall_ns))
    }
    fn key(code: &str, side: Side, price: &str) -> NativeRouteKey {
        NativeRouteKey {
            origin: "venue".to_owned(),
            listing: agreement(code),
            side,
            price: q(price),
        }
    }

    #[test]
    fn reachable_depth_keeps_the_boundary_and_rebinds_exhausted_and_mirrored_levels() {
        let mut folded = setup(false);
        let at = crate::terms::utc_from_wall_ns(stamp(100).wall_ns);
        let prefix = |f: &crate::Folded, code: &str, buys: &[&str]| {
            LiquidityInventory::for_order_prefixes(
                &f.view, &f.market, &at,
                buys.iter().map(|qty| ("venue".into(), agreement(code), Some(OrderReach {
                    buy: q(qty), sell: Q::zero(),
                }))),
            )
        };
        folded.apply(21, stamp(21), &Event::BookSnapshot {
            origin: "venue".into(),
            stream_id: 7,
            listing: agreement("X_YES"),
            extent: BookExtent::Full,
            bids: vec![BookLevel { price: q("0.6"), qty: q("3") }],
            asks: ["0.7", "0.8", "0.9"].into_iter()
                .map(|p| BookLevel { price: q(p), qty: q("2") }).collect(),
            sequence: Some(21),
        });
        let full = inventory(&folded);
        let first = prefix(&folded, "X_YES", &["2"]);
        assert_eq!(first.routes.len(), 1);
        let both = prefix(&folded, "X_YES", &["2", "1"]);
        assert_eq!(both.routes.len(), 2);
        for r in &both.route_bindings {
            let expected = full.route(&r.key).unwrap();
            assert!(r.resource_key == expected.resource_key && r.authoritative == expected.authoritative);
            assert!(both.route_capacity(r.id).unwrap().capacity == q("2"));
        }
        rest(&mut folded, "mine", crate::OrderIntent::BuyLong, "0.6", 25);
        let own = prefix(&folded, "X_YES", &["1"]);
        assert!(own.route(&key("X_YES", Side::Sell, "0.6")).is_some());
        let mut mirrored = setup(true);
        let original = inventory(&mirrored);
        reserve(&mut mirrored, &original);
        let bound = prefix(&mirrored, "X_YES", &["0"]);
        assert_eq!(bound.routes.len(), 4);
        let uses = reserved_uses(&mirrored, &bound).unwrap();
        assert_eq!(uses.len(), 1);
        assert!(uses[0].quantity == q("2"));
    }

    #[test]
    fn asynchronous_alias_uses_one_authoritative_asymmetric_book_and_keeps_native_buy() {
        let view = setup(true);
        let inventory = inventory(&view);
        assert!(inventory.obligations.is_empty());
        assert_eq!(inventory.resources.len(), 2);
        assert_eq!(inventory.routes.len(), 4);
        let buy_no = inventory
            .route(&key("X_NO", Side::Buy, "0.4"))
            .expect("native BUY NO alternative");
        let sell_yes = inventory
            .route(&key("X_YES", Side::Sell, "0.6"))
            .expect("native SELL YES alternative");
        assert!(buy_no.resource_key == sell_yes.resource_key);
        assert_eq!(buy_no.authoritative.cut, 10);
        assert_eq!(
            buy_no
                .native_observation
                .as_ref()
                .expect("alias callback")
                .cut,
            20
        );
        assert!(inventory.route_capacity(buy_no.id).expect("route").capacity == q("3"));
        assert!(
            view.market.book("venue", &agreement("X_NO"))
                .expect("native history remains")
                .asks
                .first()
                .expect("a level")
                .qty
                == q("99")
        );
        assert!(matches!(
            check_shared_liquidity(
                &inventory.resources,
                &inventory.routes,
                &[RouteUse {
                    route_id: sell_yes.id,
                    quantity: q("2")
                }],
                &[RouteUse {
                    route_id: buy_no.id,
                    quantity: q("2")
                }]
            ),
            Verdict::Refuted {
                kind: WitnessKind::LiquidityResourceCapacity,
                ..
            }
        ));
        let buy_yes = inventory
            .route(&key("X_YES", Side::Buy, "0.7"))
            .expect("opposite native side");
        assert!(matches!(
            check_shared_liquidity(
                &inventory.resources,
                &inventory.routes,
                &[],
                &[
                    RouteUse {
                        route_id: buy_no.id,
                        quantity: q("3")
                    },
                    RouteUse {
                        route_id: buy_yes.id,
                        quantity: q("8")
                    }
                ]
            ),
            Verdict::Established { .. }
        ));
    }

    #[test]
    fn derived_native_buy_does_not_require_alias_callback_and_payoffs_do_not_merge_books() {
        let mut view = crate::Folded::default();
        retain_mirror_source(&mut view);
        declare(&mut view, "X_YES", 1);
        declare(&mut view, "X_NO", 2);
        view.apply(3, stamp(3), &Event::VenueTermDeclared(mirror()));
        book(&mut view, "X_YES", 10, ("0.6", "3"), ("0.7", "8"));
        let derived = inventory(&view);
        let buy = derived
            .route(&key("X_NO", Side::Buy, "0.4"))
            .expect("derived BUY NO");
        assert!(buy.native_observation.is_none());
        assert!(buy.mirror.is_some());
        let independent = inventory(&setup(false));
        assert_eq!(independent.resources.len(), 4);
        assert!(
            independent
                .route(&key("X_NO", Side::Buy, "0.4"))
                .expect("independent no")
                .resource_key
                != independent
                    .route(&key("X_YES", Side::Sell, "0.6"))
                    .expect("independent yes")
                    .resource_key
        );
    }

    #[test]
    fn uncited_and_competing_mirror_laws_are_obligations_not_independent_alias_capacity() {
        let mut view = setup(false);
        let mut uncited = mirror();
        uncited.provenance.clear();
        view.apply(21, stamp(21), &Event::VenueTermDeclared(uncited));
        let invalid = inventory(&view);
        assert!(invalid
            .routes_for("venue", &agreement("X_NO"))
            .next()
            .is_none());
        assert!(invalid.obligations.iter().any(|obligation| matches!(
            &obligation.kind,
            LiquidityObligationKind::GoverningRule {
                error: MirrorResolutionError::MissingProvenance { .. }
            }
        )));
        let mut view = setup(true);
        let mut competing = mirror();
        competing.id = "competing-inverse".to_owned();
        view.apply(21, stamp(21), &Event::VenueTermDeclared(competing));
        let conflict = inventory(&view);
        assert!(conflict
            .routes_for("venue", &agreement("X_NO"))
            .next()
            .is_none());
        assert!(conflict.obligations.iter().any(|obligation| matches!(
            &obligation.kind,
            LiquidityObligationKind::GoverningRule {
                error: MirrorResolutionError::ConflictingRules { .. }
            }
        )));
    }

    #[test]
    fn query_boundary_retires_late_snapshots_and_canonical_retirement_retires_aliases() {
        let mut view = setup(true);
        view.apply(
            21,
            stamp(21),
            &Event::LifecycleSignal {
                origin: "venue".to_owned(),
                target: agreement("X_NO"),
                kind: LifecycleKind::Halted,
                detail: "halt".to_owned(),
                effective_at: None,
            },
        );
        book(&mut view, "X_NO", 22, ("0.3", "99"), ("0.4", "99"));
        assert!(view.market.book("venue", &agreement("X_NO")).is_some());
        assert!(inventory(&view)
            .routes_for("venue", &agreement("X_NO"))
            .next()
            .is_none());
        view.apply(
            23,
            stamp(23),
            &Event::LifecycleSignal {
                origin: "venue".to_owned(),
                target: agreement("X_YES"),
                kind: LifecycleKind::Closed,
                detail: "closed".to_owned(),
                effective_at: None,
            },
        );
        book(&mut view, "X_YES", 24, ("0.6", "3"), ("0.7", "8"));
        assert!(inventory(&view).routes.is_empty());
    }

    #[test]
    fn full_book_lineage_keeps_every_delta_and_a_real_snapshot_replaces_the_base() {
        let mut view = setup(true);
        for cut in [21, 22] {
            view.apply(
                cut,
                stamp(cut),
                &Event::BookUpdates {
                    origin: "venue".to_owned(),
                    stream_id: 7,
                    listing: agreement("X_YES"),
                    updates: vec![LevelUpdate {
                        side: Side::Buy,
                        price: q("0.6"),
                        qty: q("4"),
                        op: LevelOp::SetLevel,
                    }],
                    sequence: Some(cut),
                },
            );
        }
        // The book is evidence by its observation: its last change, at cut 22.
        assert_eq!(view.market.book("venue", &agreement("X_YES")).expect("book").cut, 22);
        let before = inventory(&view);
        assert!(Arc::ptr_eq(
            &before.resource_bindings[0].records,
            &before.resource_bindings[1].records
        ));
        let native = before
            .route(&key("X_YES", Side::Sell, "0.6"))
            .expect("canonical route");
        assert!(Arc::ptr_eq(
            &native.records,
            &before.resource_bindings[0].records
        ));
        let mirror = before.route(&key("X_NO", Side::Buy, "0.4")).expect("alias");
        let other_alias = before
            .route(&key("X_NO", Side::Sell, "0.3"))
            .expect("other alias side");
        assert!(Arc::ptr_eq(&mirror.records, &other_alias.records));
        assert!(Arc::ptr_eq(
            mirror.mirror.as_ref().expect("rule"),
            other_alias.mirror.as_ref().expect("rule")
        ));
        // The alias cites the mirror law's record and the authoritative book's observation.
        assert!(mirror.records.contains(&Mag::from_u64(3)));
        assert_eq!(mirror.authoritative.cut, 22);
        book(&mut view, "X_YES", 23, ("0.6", "5"), ("0.7", "8"));
        assert_eq!(view.market.book("venue", &agreement("X_YES")).expect("new base").cut, 23);
    }

    fn reserve(view: &mut crate::Folded, inventory: &LiquidityInventory) -> ReserveKey {
        let native = key("X_NO", Side::Buy, "0.4");
        let route = inventory.route(&native).expect("route");
        let key = ("venue".to_owned(), "account".to_owned(), "order".to_owned());
        view.apply(
            30,
            stamp(30),
            &Event::OrderSubmitted {
                client_order_id: key.2.clone(),
                origin: key.0.clone(),
                account: key.1.clone(),
                asset: Asset::of(Scoped::of(b"asset", b"USD")),
                worst_debit: q("1"),
                worst_loss: q("1"),
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        view.record_liquidity_reservation(
            key.clone(),
            RecordedLiquidityReservation {
                solicitation: None,
                cut: 30,
                uses: vec![RecordedRouteUse {
                    native,
                    resource: route.resource_key.clone(),
                    observation: (*route.authoritative).clone(),
                    quantity: q("2"),
                    mirror_term: route.mirror.as_ref().map(|m| m.term.clone()),
                }],
            },
        )
        .expect("record immutable use");
        key
    }

    #[test]
    fn menu_changes_span_skipped_cuts_and_restart_requires_a_full_read() {
        use crate::encoding::{decode_all, Encoded};
        let mut f = setup(false);
        let first = f.cut_u64();
        declare(&mut f, "A", first);
        f.apply(first + 1, stamp(first + 1), &Event::LifecycleSignal {
            origin: "venue".into(), target: agreement("X_NO"), kind: LifecycleKind::Halted,
            detail: "halt".into(), effective_at: None,
        });
        f.apply(first + 2, stamp(first + 2), &Event::WordStated { acting: vec!["venue".into()] });
        let changes = f.menu_changes_since(first).unwrap();
        assert_eq!(changes.listings, BTreeSet::from([scoped_key(agreement("A").id())]));
        assert_eq!(changes.lifecycle, BTreeSet::from([scoped_key(agreement("X_NO").id())]));
        assert!(changes.all_funding);
        assert_eq!(f.menu_changes_since(first).unwrap(), changes);
        assert!(f.menu_changes_since(first + 1).unwrap().listings.is_empty());
        let mut bytes = Vec::new();
        f.view.encode(&mut bytes);
        let restored: View = decode_all(&bytes).unwrap();
        assert!(restored.menu_changes_since(first).is_none());
        assert_eq!(restored.menu_changes_since(f.cut_u64()).unwrap(), MenuChanges::default());
    }

    #[test]
    fn unchanged_agreement_and_source_restatements_emit_no_menu_changes() {
        use exact::name::{Quantity, Source};
        use exact::schema::{Param, ParamValue};
        let mut f = setup(false);
        let ag = agreement("SERIES_SHARED");
        let ag_key = scoped_key(ag.id());
        let p1 = Param {
            quantity: Quantity::of(Scoped::of(b"term", b"fee_type")),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"value", b"quadratic")),
            },
        };
        let p2 = Param {
            quantity: Quantity::of(Scoped::of(b"term", b"fee_type")),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"value", b"quadratic_with_maker_fees")),
            },
        };
        let src = Source::of(Scoped::of(b"kalshi source", b"kalshi_rulebook"));
        let src_key = scoped_key(src.id());
        let doc1 = crate::RetainedSourceDocument::from_bytes(src.clone(), b"rulebook-v1".to_vec());
        let doc2 = crate::RetainedSourceDocument::from_bytes(src.clone(), b"rulebook-v2".to_vec());

        // First publication records both agreement and source changes.
        let c0 = f.cut_u64();
        f.apply(c0, stamp(c0), &Event::AgreementTerms { agreement: ag.clone(), params: vec![p1.clone()] });
        f.apply(c0 + 1, stamp(c0 + 1), &doc1.clone().into_event());
        let initial = f.menu_changes_since(c0).unwrap();
        assert!(initial.agreements.contains(&ag_key));
        assert!(initial.sources.contains(&src_key));

        // Unchanged restatements + redundant SourceUnavailable after already served emit ZERO menu changes.
        let c1 = f.cut_u64();
        f.apply(c1, stamp(c1), &Event::AgreementTerms { agreement: ag.clone(), params: vec![p1] });
        f.apply(c1 + 1, stamp(c1 + 1), &doc1.into_event());
        f.apply(c1 + 2, stamp(c1 + 2), &Event::SourceUnavailable {
            source: src,
            status_code: 503,
            detail: "transient".into(),
            observed_utc: None,
        });
        let quiet = f.menu_changes_since(c1).unwrap();
        assert!(quiet.agreements.is_empty(), "unchanged AgreementTerms must not dirty readers");
        assert!(quiet.sources.is_empty(), "unchanged SourceServed/SourceUnavailable must not dirty readers");

        // Genuine revisions DO emit changes immediately.
        let c2 = f.cut_u64();
        f.apply(c2, stamp(c2), &Event::AgreementTerms { agreement: ag, params: vec![p2] });
        f.apply(c2 + 1, stamp(c2 + 1), &doc2.into_event());
        let revised = f.menu_changes_since(c2).unwrap();
        assert!(revised.agreements.contains(&ag_key));
        assert!(revised.sources.contains(&src_key));
    }

    #[test]
    fn open_set_and_lifecycle_restatements_emit_menu_changes_only_on_transitions() {
        let mut f = setup(false);
        let a = agreement("OPEN_A");
        let b = agreement("OPEN_B");
        let a_key = scoped_key(a.id());
        let b_key = scoped_key(b.id());

        // 1. First open-set walk records both new members.
        let c0 = f.cut_u64();
        f.view.state_open_set("kalshi", "rest/markets", "/markets", &[a.clone(), b.clone()], Some(c0), c0);
        f.apply(c0, stamp(c0), &Event::LifecycleSignal {
            origin: "kalshi".into(), target: a.clone(), kind: LifecycleKind::Activated,
            detail: "active".into(), effective_at: None,
        });
        let init = f.menu_changes_since(c0).unwrap();
        assert!(init.listings.contains(&a_key) && init.listings.contains(&b_key));
        assert!(init.lifecycle.contains(&a_key));

        // 2. Routine open-set restatement + identical lifecycle restatement emit ZERO menu changes.
        let c1 = f.cut_u64();
        f.view.state_open_set("kalshi", "rest/markets", "/markets", &[a.clone(), b.clone()], Some(c1), c1);
        f.apply(c1, stamp(c1), &Event::LifecycleSignal {
            origin: "kalshi".into(), target: a.clone(), kind: LifecycleKind::Activated,
            detail: "active".into(), effective_at: None,
        });
        let quiet = f.menu_changes_since(c1).unwrap();
        assert!(quiet.listings.is_empty(), "restated open-set members must not dirty listings");
        assert!(quiet.lifecycle.is_empty(), "restated identical lifecycle must not dirty lifecycle");

        // 3. Adversarial controls: a member leaving the walk, a closed member re-entering, and a
        // lifecycle transition ALL emit menu changes immediately.
        let c2 = f.cut_u64();
        f.view.state_open_set("kalshi", "rest/markets", "/markets", std::slice::from_ref(&a), Some(c2), c2);
        f.apply(c2, stamp(c2), &Event::LifecycleSignal {
            origin: "kalshi".into(), target: a.clone(), kind: LifecycleKind::Halted,
            detail: "halted".into(), effective_at: None,
        });
        let left = f.menu_changes_since(c2).unwrap();
        assert!(!left.listings.contains(&a_key));
        assert!(left.listings.contains(&b_key), "omitted member leaving open set must dirty listing");
        assert!(left.lifecycle.contains(&a_key), "lifecycle transition must dirty lifecycle");

        let c3 = f.cut_u64();
        f.view.state_open_set("kalshi", "rest/markets", "/markets", &[a, b], Some(c3), c3);
        let reopened = f.menu_changes_since(c3).unwrap();
        assert!(!reopened.listings.contains(&a_key));
        assert!(reopened.listings.contains(&b_key), "re-opened member must dirty listing");
    }

    #[test]
    fn a_quiet_canonical_book_invalidates_its_alias_at_the_effective_halt() {
        let mut f = setup(true);
        let mut index = DepthIndex::default();
        let at = |cut| crate::terms::utc_from_wall_ns(stamp(cut).wall_ns);
        let slots = f.market.take_changed_slots();
        let orders = [("venue".into(), agreement("X_NO"), vec![None])];
        let first = index.snapshot(&f.view, &f.market, &at(20), &slots, orders);
        let alias = key("X_NO", Side::Buy, "0.4");
        assert!(first.route_id(&alias).is_some());
        f.apply(21, stamp(21), &Event::LifecycleSignal {
            origin: "venue".into(), target: agreement("X_YES"),
            kind: LifecycleKind::Halted, detail: "halt".into(), effective_at: Some(at(30)),
        });
        let empty = BTreeSet::new();
        let before = index.snapshot(&f.view, &f.market, &at(29), &empty, []);
        assert!(before.route_id(&alias).is_some());
        let during = index.snapshot(&f.view, &f.market, &at(30), &empty, []);
        assert!(during.route_id(&alias).is_none());
        let earlier = index.snapshot(&f.view, &f.market, &at(29), &empty, []);
        assert!(earlier.route_id(&alias).is_some());
        let unchanged = index.snapshot(&f.view, &f.market, &at(29), &empty, []);
        assert!(Arc::ptr_eq(&earlier, &unchanged));
        assert!(index.changed_books().is_empty());
    }

    #[test]
    fn freeze_drains_each_changed_slot_once_and_bootstraps_after_restart() {
        use crate::encoding::{decode_all, Encoded};
        let mut f = setup(false);
        let yes = f.market.slot("venue", &agreement("X_YES")).unwrap();
        let no = f.market.slot("venue", &agreement("X_NO")).unwrap();
        let both = BTreeSet::from([yes, no]);
        assert_eq!(f.market.take_changed_slots(), both);
        assert!(f.market.take_changed_slots().is_empty());
        book(&mut f, "X_YES", 21, ("0.6", "4"), ("0.7", "8"));
        book(&mut f, "X_YES", 22, ("0.6", "5"), ("0.7", "8"));
        assert_eq!(f.market.take_changed_slots(), BTreeSet::from([yes]));
        let mut bytes = Vec::new();
        f.market.encode(&mut bytes);
        let mut restored: Market = decode_all(&bytes).unwrap();
        assert_eq!(restored.take_changed_slots(), both);
        restored.retire_subscription("venue", 7, &agreement("X_NO"), BookExtent::Full, 0);
        assert_eq!(restored.take_changed_slots(), BTreeSet::from([no]));
        f.market.retire_stream_books("venue", 7, 0);
        assert_eq!(f.market.take_changed_slots(), both);
        assert!(f.market.take_changed_slots().is_empty());
    }

    #[test]
    fn restated_book_renews_observation_but_reuses_only_equal_capacity() {
        for mirror in [false, true] {
            let mut f = setup(mirror);
            let at = crate::terms::utc_from_wall_ns(stamp(100).wall_ns);
            let mut index = DepthIndex::default();
            let mut freeze = |f: &mut crate::Folded| {
                let orders = ["X_YES", "X_NO"].map(|n| ("venue".to_owned(), agreement(n), None));
                let slots = f.market.take_changed_slots();
                let current = index.snapshot(&f.view, &f.market, &at, &slots,
                    orders.clone().map(|(o, l, r)| (o, l, vec![r])));
                let cold = LiquidityInventory::for_order_prefixes(&f.view, &f.market, &at, orders);
                for row in &cold.route_bindings {
                    let (id, live) = current.lookup(&row.key).unwrap();
                    assert!(live.authoritative == row.authoritative && live.native_observation == row.native_observation);
                    assert!(live.resource_key == row.resource_key && live.records == row.records);
                    assert!(current.route_capacity(id).unwrap().capacity == cold.route_capacity(row.id).unwrap().capacity);
                }
                current
            };
            let bid = key("X_YES", Side::Sell, "0.6");
            let before = freeze(&mut f);
            let id = before.route_id(&bid).unwrap();
            assert!(Arc::ptr_eq(&before, &freeze(&mut f)));
            book(&mut f, "X_YES", 33, ("0.6", "3"), ("0.7", "8"));
            let renewed = freeze(&mut f);
            assert!(before.shares_route(&renewed, id));
            assert_eq!(before.lookup(&bid).unwrap().1.authoritative.cut, 10);
            assert_eq!(renewed.lookup(&bid).unwrap().1.authoritative.cut, 33);
            book(&mut f, "X_YES", 34, ("0.6", "1"), ("0.7", "8"));
            let changed = freeze(&mut f);
            assert!(!renewed.shares_route(&changed, id));
            assert!(changed.route_capacity(id).is_none());
        }
    }

    #[test]
    fn burst_depth_matches_cold_inventory_across_worker_boundaries() {
        let mut f = setup(false);
        let mut orders = Vec::new();
        for i in 0..257 {
            let code = format!("burst-{i}");
            declare(&mut f, &code, 40 + i * 2);
            book(&mut f, &code, 41 + i * 2, ("0.1", "7"), ("0.2", "11"));
            orders.push(("venue".to_owned(), agreement(&code), None));
        }
        let mut index = DepthIndex::default();
        let at = crate::terms::utc_from_wall_ns(stamp(600).wall_ns);
        let slots = f.market.take_changed_slots();
        let changes = orders.iter().cloned().map(|(o, l, r)| (o, l, vec![r]));
        let snapshot = index.snapshot(&f.view, &f.market, &at, &slots, changes);
        let dense = LiquidityInventory::for_order_prefixes(&f.view, &f.market, &at, orders);
        assert_eq!(dense.route_bindings.len(), 514);
        for route in &dense.route_bindings {
            let (id, binding) = snapshot.lookup(&route.key).unwrap();
            assert!(binding.authoritative == route.authoritative);
            assert!(binding.resource_key == route.resource_key);
            let capacity = snapshot.route_capacity(id).unwrap();
            assert!(capacity.capacity == dense.route_capacity(route.id).unwrap().capacity);
        }
    }

    #[test]
    fn compiled_depth_shares_unchanged_books_and_rebinds_reserved_aliases() {
        let mut f = setup(true);
        let before = inventory(&f);
        reserve(&mut f, &before);
        declare(&mut f, "A", 31);
        book(&mut f, "A", 32, ("0.1", "10"), ("0.2", "10"));
        let mut index = DepthIndex::default();
        let mut freeze = |f: &mut Folded, initial: bool| {
            let at = crate::terms::utc_from_wall_ns(stamp(100).wall_ns);
            let orders = ["A", "X_YES"].map(|code| ("venue".into(), agreement(code), None));
            let slots = f.market.take_changed_slots();
            let delta = orders.clone().into_iter().filter(|_| initial).map(|(o, l, r)| (o, l, vec![r]));
            let snapshot = index.snapshot(&f.view, &f.market, &at, &slots, delta);
            let dense = LiquidityInventory::for_order_prefixes(&f.view, &f.market, &at, orders);
            for route in &dense.route_bindings {
                let (id, binding) = snapshot.lookup(&route.key).unwrap();
                assert!(binding.authoritative == route.authoritative);
                assert!(binding.resource_key == route.resource_key);
                let actual = snapshot.route_capacity(id).unwrap();
                assert!(actual.capacity == dense.route_capacity(route.id).unwrap().capacity);
                let resource = snapshot.resource_capacity(actual.resource_id).unwrap();
                assert_eq!(actual.source, resource.source);
                assert_eq!(actual.observation, resource.observation);
            }
            snapshot
        };
        let a = key("A", Side::Buy, "0.2");
        let yes = key("X_YES", Side::Sell, "0.6");
        let no = key("X_NO", Side::Buy, "0.4");
        let first = freeze(&mut f, true);
        let same = freeze(&mut f, false);
        assert!(first.shares_book(&same, &a) && first.shares_book(&same, &yes));
        book(&mut f, "X_YES", 33, ("0.6", "1"), ("0.7", "8"));
        let next = freeze(&mut f, false);
        assert!(first.shares_book(&next, &a));
        let segment = |key| first.route_segment(first.route_id(key).unwrap()).unwrap();
        assert_eq!(segment(&yes), segment(&no));
        assert_ne!(segment(&a), segment(&yes));
        assert_eq!(first.route_segment(0), None);
        assert!(first.shares_route(&next, first.route_id(&a).unwrap()));
        assert!(first.shares_route(&same, first.route_id(&no).unwrap()));
        assert!(!first.shares_route(&next, first.route_id(&no).unwrap()));
        assert!(!first.shares_book(&next, &no));
        let route = |s: &PortfolioInventory, k| s.route_capacity(s.route_id(k).unwrap()).unwrap();
        assert!(route(&first, &no).capacity == q("3"));
        assert!(route(&next, &no).capacity == q("1"));
        assert_eq!(route(&next, &no).resource_id, route(&next, &yes).resource_id);
        let held = next.reserved_uses(&f.view).unwrap();
        assert_eq!(held.len(), 1);
        assert!(held[0].quantity == q("1") && held[0].route_id == route(&next, &no).id);
        f.market.retire_subscription("venue", 7, &agreement("X_YES"), BookExtent::Full, 0);
        let retired = freeze(&mut f, false);
        assert!(retired.route_id(&no).is_none() && retired.route_id(&yes).is_none());
        assert!(retired.route_id(&a).is_some());
        assert!(!next.shares_route(&retired, next.route_id(&yes).unwrap()));
        assert_eq!(retired.route_segment(next.route_id(&yes).unwrap()), None);
    }

    #[test]
    fn one_cell_keeps_reserved_aliases_and_matches_full_reservation_projection() {
        for mirrored in [false, true] {
            let mut view = setup(mirrored);
            let full = inventory(&view);
            let held = reserve(&mut view, &full);
            let row = view.liquidity_reservations()[&held].clone();
            for name in ["A", "B"] {
                let mut old = row.clone();
                old.uses[0].native.listing = agreement(name);
                view.record_liquidity_reservation(
                    ("venue".into(), "account".into(), name.into()), old,
                ).unwrap();
                view.apply(32, stamp(32), &Event::OrderDispatched {
                    origin: "venue".into(), account: "account".into(),
                    client_order_id: name.into(), outcome: DispatchOutcome::PreSendRefused,
                });
            }
            let mut local = crate::Folded::default();
            book(&mut local, "X_YES", 33, ("0.6", "3"), ("0.7", "8"));
            let at = crate::terms::utc_from_wall_ns(stamp(100).wall_ns);
            let projected = LiquidityInventory::for_orders_with_market(
                &view, &local.market, &at, [("venue".into(), agreement("X_YES"))],
            );
            let reference = LiquidityInventory::for_order_prefixes(
                &view, &local.market, &at, [("venue".into(), agreement("X_YES"), None)],
            );
            let frozen = PreparedBook::bind(&view, "venue", &agreement("X_YES"), &at).unwrap();
            let (prepared, held) = frozen.exercise(&local.market, &at, &[]).unwrap();
            assert!(prepared.route_bindings == projected.route_bindings);
            assert!(prepared.resource_bindings == projected.resource_bindings);
            assert!(held == reserved_uses(&view, &projected).unwrap());
            assert!(projected.route_bindings == reference.route_bindings);
            assert!(projected.resource_bindings == reference.resource_bindings);
            assert!(reserved_uses(&view, &projected) == reserved_uses(&view, &reference));
            assert_eq!(projected.route(&key_for_reserve()).is_some(), mirrored);
        }
    }

    #[test]
    fn prepared_book_receives_unfolded_aliases_and_rejects_revised_depth() {
        let mut folded = setup(true);
        let full = inventory(&folded);
        let at = crate::terms::utc_from_wall_ns(stamp(100).wall_ns);
        let mut local = crate::Folded::default();
        book(&mut local, "X_YES", 31, ("0.6", "3"), ("0.7", "8"));
        let bind = |f: &crate::Folded| PreparedBook::bind(f, "venue", &agreement("X_YES"), &at).unwrap();
        let frozen = bind(&folded);
        use std::sync::atomic::{AtomicBool, Ordering};
        let dirty = Arc::new(AtomicBool::new(false));
        frozen.on_invalidate(&dirty);
        let mut wal = folded.clone();
        let key = reserve(&mut wal, &full);
        let mut pending = wal.liquidity_reservations()[&key].clone();
        let extra = [(key.clone(), &pending)];
        let live = LiquidityInventory::for_orders_with_market(
            &folded, &local.market, &at, ["X_YES", "X_NO"].map(|id| ("venue".into(), agreement(id))),
        );
        let (prepared, held) = frozen.exercise(&local.market, &at, &extra).unwrap();
        assert!(prepared.route_bindings == live.route_bindings);
        assert!(prepared.resource_bindings == live.resource_bindings);
        assert!(held == reserved_uses_with_extra(&folded, &live, &extra).unwrap());
        assert!(held.len() == 1 && held[0].quantity == q("2"));
        pending.uses[0].native.listing = agreement("A");
        assert!(frozen.exercise(&local.market, &at, &[(key.clone(), &pending)]).is_err());
        assert!(frozen.current() && !dirty.load(Ordering::Acquire));
        reserve(&mut folded, &full);
        assert!(!frozen.current() && dirty.swap(false, Ordering::AcqRel));
        frozen.on_invalidate(&dirty);
        assert!(dirty.load(Ordering::Acquire));
        let outstanding = bind(&folded);
        folded.view.classify_reservation(&key, Some((31, true)));
        assert!(!outstanding.current());
        let consumed = bind(&folded);
        assert!(consumed.exercise(&local.market, &at, &[]).is_err());
        book(&mut local, "X_YES", 32, ("0.6", "3"), ("0.7", "8"));
        assert!(consumed.exercise(&local.market, &at, &[]).unwrap().1.is_empty());
        folded.view.classify_reservation(&key, None);
        assert!(!consumed.current());
    }

    #[test]
    fn incomplete_depth_blocks_all_books_but_withdraws_only_affected_aliases() {
        use std::sync::atomic::{AtomicBool, Ordering};
        let mut folded = setup(true);
        declare(&mut folded, "A", 21);
        book(&mut folded, "A", 22, ("0.2", "4"), ("0.3", "8"));
        let at = crate::terms::utc_from_wall_ns(stamp(100).wall_ns);
        let bind = |f: &crate::Folded, name| PreparedBook::bind(f, "venue", &agreement(name), &at);
        let independent = bind(&folded, "A").unwrap();
        let related = bind(&folded, "X_YES").unwrap();
        let dirty = Arc::new(AtomicBool::new(false));
        independent.on_invalidate(&dirty);
        let mut wal = folded.clone();
        let key = reserve(&mut wal, &inventory(&folded));
        let row = wal.liquidity_reservations()[&key].clone();
        let submit = |f: &mut crate::Folded, k: &ReserveKey, cut| {
            f.apply(cut, stamp(cut), &Event::OrderSubmitted {
                client_order_id: k.2.clone(), origin: k.0.clone(), account: k.1.clone(),
                asset: Asset::of(Scoped::of(b"asset", b"USD")),
                worst_debit: q("1"), worst_loss: q("1"), order_intent: None, listing: None,
                body_sha256: None, body_bytes: 0, governing_term_sources: Vec::new(),
            });
        };
        let other = ("venue".to_owned(), "second".to_owned(), "order".to_owned());
        submit(&mut folded, &key, 30);
        submit(&mut folded, &other, 31);
        assert!(independent.exercise(&folded.market, &at, &[]).is_err());
        assert!(bind(&folded, "A").is_err());
        folded.record_submission_rights(key.clone(), row.clone(), vec![]).unwrap();
        assert!(!independent.current() && !dirty.load(Ordering::Acquire));
        folded.apply(32, stamp(32), &Event::OrderDispatched {
            origin: other.0.clone(), account: other.1.clone(), client_order_id: other.2.clone(),
            outcome: DispatchOutcome::PreSendRefused,
        });
        assert!(dirty.swap(false, Ordering::AcqRel));
        assert!(independent.current() && !related.current());
        let (_, held) = independent.exercise(&folded.market, &at, &[]).unwrap();
        assert!(held.is_empty());

        // If no reader saw the gap, a complete unrelated WAL receipt requires
        // neither reauthorization nor a retry. A conflicting replay never reopens.
        let next = ("venue".to_owned(), "third".to_owned(), "order".to_owned());
        submit(&mut folded, &next, 33);
        folded.record_submission_rights(next, row.clone(), vec![]).unwrap();
        assert!(independent.current() && !dirty.load(Ordering::Acquire));
        // A recorded use without an open reserve blocks the ledger until
        // closure evidence arrives, even when its book is unrelated.
        let closed = ("venue".to_owned(), "fourth".to_owned(), "order".to_owned());
        folded.record_liquidity_reservation(closed.clone(), row.clone()).unwrap();
        assert!(bind(&folded, "A").is_err());
        assert!(!independent.current());
        folded.view.classify_reservation(&closed, Some((34, true)));
        assert!(independent.current() && dirty.swap(false, Ordering::AcqRel));
        let mut changed = row;
        changed.uses[0].quantity = q("3");
        assert!(folded.record_liquidity_reservation(key, changed).is_err());
        assert!(!independent.current() && dirty.load(Ordering::Acquire));
        assert!(bind(&folded, "A").is_err());
    }

    #[test]
    fn malformed_rights_cannot_restore_an_unrelated_prepared_book() {
        let mut folded = setup(true);
        declare(&mut folded, "A", 21);
        let at = crate::terms::utc_from_wall_ns(stamp(100).wall_ns);
        let independent = PreparedBook::bind(&folded, "venue", &agreement("A"), &at).unwrap();
        let mut wal = folded.clone();
        let key = reserve(&mut wal, &inventory(&folded));
        let mut row = wal.liquidity_reservations()[&key].clone();
        row.uses[0].quantity = q("-1");
        folded.apply(30, stamp(30), &Event::OrderSubmitted {
            client_order_id: key.2.clone(), origin: key.0.clone(), account: key.1.clone(),
            asset: Asset::of(Scoped::of(b"asset", b"USD")),
            worst_debit: q("1"), worst_loss: q("1"), order_intent: None, listing: None,
            body_sha256: None, body_bytes: 0, governing_term_sources: Vec::new(),
        });
        folded.record_liquidity_reservation(key, row).unwrap();
        assert!(!independent.current());
        assert!(PreparedBook::bind(&folded, "venue", &agreement("A"), &at).is_err());
        assert!(PreparedBook::bind(&folded, "venue", &agreement("X_YES"), &at).is_err());
    }

    #[test]
    fn resting_alias_without_taker_uses_consumes_the_same_cell() {
        let mut folded = setup(true);
        let at = crate::terms::utc_from_wall_ns(stamp(100).wall_ns);
        rest_on(&mut folded, "X_NO", "inverse", crate::OrderIntent::BuyLong, "0.3", 35);
        let mut local = crate::Folded::default();
        book(&mut local, "X_YES", 36, ("0.6", "3"), ("0.7", "8"));
        let frozen = PreparedBook::bind(&folded, "venue", &agreement("X_YES"), &at).unwrap();
        let (inventory, held) = frozen.exercise(&local.market, &at, &[]).unwrap();
        let live = LiquidityInventory::for_orders_with_market(
            &folded, &local.market, &at, [("venue".into(), agreement("X_YES"))],
        );
        assert!(inventory.route_bindings == live.route_bindings);
        assert!(held == reserved_uses(&folded, &live).unwrap());
        assert!(held.len() == 1 && held[0].quantity == q("2"));
        let alias = live.route(&key("X_NO", Side::Sell, "0.3")).unwrap();
        let canonical = live.route(&key("X_YES", Side::Buy, "0.7")).unwrap();
        assert!(held[0].route_id == alias.id && alias.resource_key == canonical.resource_key);
    }

    #[test]
    fn prepared_resting_depth_expires_on_lifecycle_or_a_fill() {
        let mut folded = setup(true);
        let at = crate::terms::utc_from_wall_ns(stamp(100).wall_ns);
        let until = crate::terms::utc_from_wall_ns(stamp(200).wall_ns);
        rest(&mut folded, "bid", crate::OrderIntent::BuyLong, "0.6", 35);
        folded.apply(36, stamp(36), &Event::LifecycleSignal {
            origin: "venue".into(), target: agreement("X_NO"), kind: LifecycleKind::Halted,
            detail: "halt".into(), effective_at: Some(until.clone()),
        });
        let frozen = PreparedBook::bind(&folded, "venue", &agreement("X_YES"), &at).unwrap();
        declare(&mut folded, "other", 37);
        book(&mut folded, "X_YES", 38, ("0.6", "3"), ("0.7", "8"));
        let (_, held) = frozen.exercise(&folded.market, &at, &[]).unwrap();
        assert!(held.len() == 1 && held[0].quantity == q("2"));
        assert!(!frozen.valid_at(&until));
        assert!(frozen.exercise(&folded.market, &until, &[]).is_err());
        stated(&mut folded, "bid", "1", false, 39);
        assert!(!frozen.current());
        let fresh = PreparedBook::bind(&folded, "venue", &agreement("X_YES"), &at).unwrap();
        let (_, held) = fresh.exercise(&folded.market, &at, &[]).unwrap();
        assert!(held.len() == 1 && held[0].quantity == q("1"));
    }

    #[test]
    fn release_blocks_the_consumed_alias_through_its_cut_and_retraction_restores_quantity() {
        let mut view = setup(true);
        let before = inventory(&view);
        assert!(reserved_uses(&view, &before).unwrap().is_empty());
        let key = reserve(&mut view, &before);
        let cut = before.route(&key_for_reserve()).unwrap().authoritative.cut;
        assert_eq!(reserved_uses(&view, &before).unwrap().len(), 1);
        // Exercise the projection at the same transition the keeper emits.
        view.view.classify_reservation(&key, Some((cut, true)));
        assert!(matches!(reserved_uses(&view, &before), Err(ReservationBindingError {
            reason: ReservationBindingReason::ClosureEvidenceMissing, ..
        })));
        book(&mut view, "X_YES", 31, ("0.6", "3"), ("0.7", "8"));
        let after = inventory(&view);
        assert!(reserved_uses(&view, &after).unwrap().is_empty());
        view.view.classify_reservation(&key, None);
        let restored = reserved_uses(&view, &after).unwrap();
        assert_eq!(restored.len(), 1);
        assert!(restored[0].quantity == q("2"));
        view.view.classify_reservation(&key, Some((cut, false)));
        assert!(reserved_uses(&view, &before).unwrap().is_empty());
    }

    #[test]
    fn reservations_survive_reindexing_and_generation_changes_and_only_safe_refusals_release() {
        let mut view = setup(true);
        let before = inventory(&view);
        let key = reserve(&mut view, &before);
        declare(&mut view, "A", 31);
        book(&mut view, "A", 32, ("0.1", "10"), ("0.2", "10"));
        book(&mut view, "X_YES", 33, ("0.6", "3"), ("0.7", "8"));
        let after = inventory(&view);
        let uses = reserved_uses(&view, &after).expect("rebound full native identity");
        assert_eq!(uses.len(), 1);
        assert!(uses[0].quantity == q("2"));
        assert_ne!(
            uses[0].route_id,
            before.route(&key_for_reserve()).expect("original").id
        );
        view.apply(
            34,
            stamp(34),
            &Event::OrderDispatched {
                client_order_id: key.2.clone(),
                origin: key.0.clone(),
                account: key.1.clone(),
                outcome: DispatchOutcome::PreSendRefused,
            },
        );
        assert!(reserved_uses(&view, &after).expect("not sent").is_empty());
        view.apply(35, stamp(35), &Event::OrderDispatched {
            client_order_id: key.2, origin: key.0, account: key.1,
            outcome: DispatchOutcome::WireUncertain,
        });
        let held = reserved_uses(&view, &after).unwrap();
        assert_eq!(held.len(), 1);
        assert!(held[0].quantity == q("2"));
    }

    /// Enter a resting order of the desk's on X_YES as its write-ahead record states it: the
    /// submission with its intent and listing, its quantity and limit, and a reservation that
    /// takes no displayed depth.
    fn rest(view: &mut crate::Folded, client: &str, intent: crate::OrderIntent, limit: &str, cut: u64) -> ReserveKey {
        rest_on(view, "X_YES", client, intent, limit, cut)
    }

    fn rest_on(
        view: &mut crate::Folded, listing: &str, client: &str,
        intent: crate::OrderIntent, limit: &str, cut: u64,
    ) -> ReserveKey {
        let key = ("venue".to_owned(), "account".to_owned(), client.to_owned());
        view.apply(
            cut,
            stamp(cut),
            &Event::OrderSubmitted {
                client_order_id: key.2.clone(),
                origin: key.0.clone(),
                account: key.1.clone(),
                asset: Asset::of(Scoped::of(b"asset", b"USD")),
                worst_debit: q("2"),
                worst_loss: q("2"),
                order_intent: Some(intent),
                listing: Some(agreement(listing)),
                body_sha256: Some(crate::source::sha256_digest(client.as_bytes())),
                body_bytes: 1,
                governing_term_sources: Vec::new(),
            },
        );
        view.record_order_limit(key.clone(), cut, q("2"), q(limit))
            .expect("the order's quantity and limit");
        view.record_liquidity_reservation(
            key.clone(),
            RecordedLiquidityReservation {
                solicitation: None,
                cut,
                uses: Vec::new(),
            },
        )
        .expect("a resting order takes no displayed depth");
        key
    }

    /// The venue's record of the resting buy of 2 at 0.6 entered as `client`.
    fn stated(view: &mut crate::Folded, client: &str, filled: &str, terminal: bool, cut: u64) {
        view.apply(
            cut,
            stamp(cut),
            &Event::OrderState {
                origin: "venue".to_owned(),
                account: "account".to_owned(),
                asset: Asset::of(Scoped::of(b"asset", b"USD")),
                listing: agreement("X_YES"),
                order_id: format!("venue-{client}"),
                client_order_id: client.to_owned(),
                side: Side::Buy,
                intent: crate::OrderIntent::BuyLong,
                limit: q("0.6"),
                qty: q("2"),
                filled: Some(q(filled)),
                terminal,
                status: "stated".to_owned(),
            },
        );
    }

    #[test]
    fn the_desks_own_resting_size_is_a_use_of_the_level_that_displays_it() {
        use crate::OrderIntent;
        // X_YES shows 3 bid at 0.6 and 8 offered at 0.7.
        let mut view = setup(false);
        let bid = key("X_YES", Side::Sell, "0.6");
        let offer = key("X_YES", Side::Buy, "0.7");
        // A buy of 2 resting at 0.6 is 2 of the 3 a seller would hit there.
        rest(&mut view, "bid", OrderIntent::BuyLong, "0.6", 30);
        let inventory = inventory(&view);
        let uses = reserved_uses(&view, &inventory).expect("uses");
        let bid_route = inventory.route(&bid).expect("the bid level").id;
        assert!(uses == vec![RouteUse { route_id: bid_route, quantity: q("2") }]);
        // Buying NO (`BuyShort`) at YES price 0.7 rests as a YES ask (Side::Sell) at 0.7;
        // selling NO (`SellShort`) at YES price 0.6 rests as a YES bid (Side::Buy) at 0.6.
        rest(&mut view, "offer", OrderIntent::BuyShort, "0.7", 31);
        let uses = reserved_uses(&view, &inventory).expect("uses");
        let offer_route = inventory.route(&offer).expect("the ask level").id;
        assert!(uses.contains(&RouteUse { route_id: offer_route, quantity: q("2") }));
        assert_eq!(uses.len(), 2);
        // What the venue has filled no longer rests: 1 of the bid's 2.
        stated(&mut view, "bid", "1", false, 32);
        let uses = reserved_uses(&view, &inventory).expect("uses");
        assert!(uses.contains(&RouteUse { route_id: bid_route, quantity: q("1") }));
        // An order the venue states ended rests nowhere.
        stated(&mut view, "bid", "1", true, 33);
        let uses = reserved_uses(&view, &inventory).expect("uses");
        assert!(uses == vec![RouteUse { route_id: offer_route, quantity: q("2") }]);
        // A held sell order (custody-adopted from the venue's open-order state) also excludes its
        // resting ask size from displayed depth.
        let mut held_view = setup(false);
        let usd = Asset::of(Scoped::of(b"asset", b"USD"));
        held_view.apply(
            30,
            stamp(30),
            &Event::OrderState {
                origin: "venue".to_owned(),
                account: "account".to_owned(),
                asset: usd.clone(),
                listing: agreement("X_YES"),
                order_id: "venue-held-ask".to_owned(),
                client_order_id: "held-ask".to_owned(),
                side: Side::Sell,
                intent: OrderIntent::SellLong,
                limit: q("0.7"),
                qty: q("3"),
                filled: Some(q("1")),
                terminal: false,
                status: "resting".to_owned(),
            },
        );
        held_view.apply(
            31,
            stamp(31),
            &Event::AccountEvidence {
                origin: "venue".to_owned(),
                account: "account".to_owned(),
                asset: usd,
                fact: crate::AccountFact::HeldOrder {
                    client_order_id: "held-ask".to_owned(),
                    order_id: "venue-held-ask".to_owned(),
                    order_intent: OrderIntent::SellLong,
                    listing: agreement("X_YES"),
                    qty: q("3"),
                    adopted_filled: Q::zero(),
                    limit: q("0.7"),
                    worst_debit: q("0.9"),
                    worst_loss: q("0.9"),
                },
            },
        );
        let held_uses = reserved_uses(&held_view, &inventory).expect("held sell uses");
        assert!(held_uses == vec![RouteUse { route_id: offer_route, quantity: q("2") }]);
        // Selling NO (`SellShort`) rests on the YES bid side at its limit.
        let mut short_close = setup(false);
        rest(&mut short_close, "close-no", OrderIntent::SellShort, "0.6", 30);
        let short_uses = reserved_uses(&short_close, &inventory).expect("sell-short uses");
        assert!(short_uses == vec![RouteUse { route_id: bid_route, quantity: q("2") }]);
        // An order resting where the book displays no level excludes nothing.
        let mut elsewhere = setup(false);
        rest(&mut elsewhere, "deep", OrderIntent::BuyLong, "0.55", 30);
        assert!(reserved_uses(&elsewhere, &inventory).expect("uses").is_empty());
    }

    fn key_for_reserve() -> NativeRouteKey {
        key("X_NO", Side::Buy, "0.4")
    }

    #[test]
    fn reservation_conflicts_and_missing_records_do_not_disappear_after_new_market_data() {
        let mut view = setup(true);
        let inventory = inventory(&view);
        let key = reserve(&mut view, &inventory);
        let mut conflicting = view.liquidity_reservations()[&key].clone();
        conflicting.uses[0].quantity = q("1");
        assert!(view
            .record_liquidity_reservation(key.clone(), conflicting)
            .is_err());
        assert!(matches!(
            reserved_uses(&view, &inventory),
            Err(ReservationBindingError {
                reason: ReservationBindingReason::ConflictingRecord,
                ..
            })
        ));
        let mut missing = setup(true);
        missing.apply(
            30,
            stamp(30),
            &Event::OrderSubmitted {
                client_order_id: "unrecorded".to_owned(),
                origin: "venue".to_owned(),
                account: "account".to_owned(),
                asset: Asset::of(Scoped::of(b"asset", b"USD")),
                worst_debit: q("1"),
                worst_loss: q("1"),
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        assert!(matches!(
            reserved_uses(&missing, &inventory),
            Err(ReservationBindingError {
                reason: ReservationBindingReason::MissingRecord,
                ..
            })
        ));
    }

    #[test]
    fn zero_cash_reserve_disappearance_does_not_release_accepted_liquidity() {
        let mut view = setup(true);
        let inventory = inventory(&view);
        let native = key_for_reserve();
        let route = inventory.route(&native).expect("route");
        let key = (
            "venue".to_owned(),
            "account".to_owned(),
            "zero-cash-order".to_owned(),
        );
        view.apply(
            30,
            stamp(30),
            &Event::OrderSubmitted {
                client_order_id: key.2.clone(),
                origin: key.0.clone(),
                account: key.1.clone(),
                asset: Asset::of(Scoped::of(b"asset", b"USD")),
                worst_debit: Q::zero(),
                worst_loss: Q::zero(),
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        view.record_liquidity_reservation(
            key.clone(),
            RecordedLiquidityReservation {
                solicitation: None,
                cut: 30,
                uses: vec![RecordedRouteUse {
                    native,
                    resource: route.resource_key.clone(),
                    observation: (*route.authoritative).clone(),
                    quantity: q("2"),
                    mirror_term: route.mirror.as_ref().map(|m| m.term.clone()),
                }],
            },
        )
        .expect("source-bound order");
        view.apply(
            31,
            stamp(31),
            &Event::OrderDispatched {
                client_order_id: key.2.clone(),
                origin: key.0.clone(),
                account: key.1.clone(),
                outcome: DispatchOutcome::Accepted,
            },
        );
        assert!(!view.open_reserves().contains_key(&key));
        assert!(matches!(
            reserved_uses(&view, &inventory),
            Err(ReservationBindingError {
                reason: ReservationBindingReason::ClosureEvidenceMissing,
                ..
            })
        ));
        // A late refusal cannot erase an earlier accepted order's source obligation.
        view.apply(
            32,
            stamp(32),
            &Event::OrderDispatched {
                client_order_id: key.2,
                origin: key.0,
                account: key.1,
                outcome: DispatchOutcome::PreSendRefused,
            },
        );
        assert!(matches!(
            reserved_uses(&view, &inventory),
            Err(ReservationBindingError {
                reason: ReservationBindingReason::ClosureEvidenceMissing,
                ..
            })
        ));
    }

    #[test]
    fn active_empty_book_is_distinct_from_missing_or_retired_book() {
        let mut view = setup(true);
        view.apply(
            21,
            stamp(21),
            &Event::BookSnapshot {
                origin: "venue".to_owned(),
                stream_id: 7,
                listing: agreement("X_YES"),
                extent: BookExtent::Full,
                bids: vec![],
                asks: vec![],
                sequence: Some(21),
            },
        );
        let empty = inventory(&view);
        assert!(empty.routes.is_empty());
        assert!(empty.has_native_book("venue", &agreement("X_YES")));
        assert!(empty.has_native_book("venue", &agreement("X_NO")));
        assert!(!empty.has_native_book("venue", &agreement("undeclared")));
        view.apply(
            22,
            stamp(22),
            &Event::Maintenance {
                origin: "venue".to_owned(),
                active: true,
            },
        );
        assert!(!inventory(&view).has_native_book("venue", &agreement("X_YES")));
    }

    #[test]
    fn vanished_reserved_level_does_not_block_other_markets_and_rebinds_when_level_returns() {
        let mut view = setup(true);
        declare(&mut view, "A", 25);
        book(&mut view, "A", 26, ("0.1", "10"), ("0.2", "10"));
        let before = inventory(&view);
        let _key = reserve(&mut view, &before);

        // The 0.60 bid on X_YES (which backed X_NO Buy @ 0.40) disappears from the book (swept
        // or moved down to 0.50). Neither X_NO @ 0.40 nor X_YES @ 0.60 exists in the inventory.
        book(&mut view, "X_YES", 31, ("0.5", "4"), ("0.7", "8"));
        let swept = inventory(&view);
        let held = reserved_uses(&view, &swept)
            .expect("swept level displays zero depth and must not deadlock other markets");
        assert!(held.is_empty());
        let a_route = swept.route(&key("A", Side::Buy, "0.2")).expect("A ask").id;
        assert!(matches!(
            check_inventory_uses(
                &swept.resources,
                &swept.routes,
                &held,
                &[RouteUse {
                    route_id: a_route,
                    quantity: q("4"),
                }]
            ),
            exact::certificate::Verdict::Established { .. }
        ));

        // If 0.60 liquidity later reappears while the reservation is still open, it rebinds
        // immediately so those 2 contracts remain excluded from displayed depth.
        book(&mut view, "X_YES", 32, ("0.6", "5"), ("0.7", "8"));
        let returned = inventory(&view);
        let rebound = reserved_uses(&view, &returned).expect("rebinds when level returns");
        assert_eq!(rebound.len(), 1);
        assert!(rebound[0].quantity == q("2"));
        let no_route = returned.route(&key_for_reserve()).expect("X_NO 0.40").id;
        assert!(matches!(
            check_inventory_uses(
                &returned.resources,
                &returned.routes,
                &rebound,
                &[RouteUse {
                    route_id: no_route,
                    quantity: q("3"),
                }]
            ),
            exact::certificate::Verdict::Established { .. }
        ));
        assert!(matches!(
            check_inventory_uses(
                &returned.resources,
                &returned.routes,
                &rebound,
                &[RouteUse {
                    route_id: no_route,
                    quantity: q("4"),
                }]
            ),
            exact::certificate::Verdict::Refuted { .. }
        ));
    }

    #[test]
    fn shrunk_level_and_multiple_resting_orders_saturate_without_blocking_other_markets() {
        let mut view = setup(true);
        declare(&mut view, "A", 25);
        book(&mut view, "A", 26, ("0.1", "10"), ("0.2", "10"));
        let before = inventory(&view);
        let _key = reserve(&mut view, &before); // reserves 2 on X_NO @ 0.40 (resource X_YES bid 0.60)

        // X_YES bid at 0.60 shrinks from 3 to 1 while the reservation for 2 is still open.
        book(&mut view, "X_YES", 31, ("0.6", "1"), ("0.7", "8"));
        let shrunk = inventory(&view);
        let held = reserved_uses(&view, &shrunk).expect("shrunk level saturates cleanly");
        assert_eq!(held.len(), 1);
        assert!(held[0].quantity == q("1"));
        let a_route = shrunk.route(&key("A", Side::Buy, "0.2")).expect("A ask").id;
        let no_route = shrunk.route(&key_for_reserve()).expect("X_NO 0.40").id;
        let yes_route = shrunk.route(&key("X_YES", Side::Sell, "0.6")).expect("X_YES 0.60").id;
        // Unrelated market A stays admissible.
        assert!(matches!(
            check_inventory_uses(
                &shrunk.resources,
                &shrunk.routes,
                &held,
                &[RouteUse {
                    route_id: a_route,
                    quantity: q("2"),
                }]
            ),
            exact::certificate::Verdict::Established { .. }
        ));
        // Taking any positive qty on the saturated native route OR its canonical mirror is refused.
        assert!(matches!(
            check_inventory_uses(
                &shrunk.resources,
                &shrunk.routes,
                &held,
                &[RouteUse {
                    route_id: no_route,
                    quantity: q("1"),
                }]
            ),
            exact::certificate::Verdict::Refuted { .. }
        ));
        assert!(matches!(
            check_inventory_uses(
                &shrunk.resources,
                &shrunk.routes,
                &held,
                &[RouteUse {
                    route_id: yes_route,
                    quantity: q("1"),
                }]
            ),
            exact::certificate::Verdict::Refuted { .. }
        ));

        // Two resting bids of 2 each (total 4) at X_YES 0.60 when the book displays 3 must
        // saturate to 3 rather than emitting 4 > 3 and blocking unrelated orders on A.
        let mut resting_view = setup(false);
        declare(&mut resting_view, "A", 25);
        book(&mut resting_view, "A", 26, ("0.1", "10"), ("0.2", "10"));
        rest(&mut resting_view, "bid-1", crate::OrderIntent::BuyLong, "0.6", 30);
        rest(&mut resting_view, "bid-2", crate::OrderIntent::BuyLong, "0.6", 31);
        let inv = inventory(&resting_view);
        let uses = reserved_uses(&resting_view, &inv).expect("cumulative resting cap");
        let bid_route = inv.route(&key("X_YES", Side::Sell, "0.6")).expect("bid").id;
        let a_route = inv.route(&key("A", Side::Buy, "0.2")).expect("A ask").id;
        assert!(matches!(
            check_inventory_uses(
                &inv.resources,
                &inv.routes,
                &uses,
                &[RouteUse {
                    route_id: a_route,
                    quantity: q("5"),
                }]
            ),
            exact::certificate::Verdict::Established { .. }
        ));
        assert!(matches!(
            check_inventory_uses(
                &inv.resources,
                &inv.routes,
                &uses,
                &[RouteUse {
                    route_id: bid_route,
                    quantity: q("1"),
                }]
            ),
            exact::certificate::Verdict::Refuted { .. }
        ));
    }

    #[test]
    fn missing_native_route_fails_closed_when_underlying_shared_resource_stays_displayed() {
        let mut view = setup(true);
        let before = inventory(&view);
        let _key = reserve(&mut view, &before);

        // X_NO is halted (retired from the inventory), while X_YES stays active and still displays
        // the underlying 0.60 bid resource that X_NO's open reservation consumes.
        view.apply(
            31,
            stamp(31),
            &Event::LifecycleSignal {
                origin: "venue".to_owned(),
                target: agreement("X_NO"),
                kind: LifecycleKind::Halted,
                detail: "halted".to_owned(),
                effective_at: None,
            },
        );
        let after = inventory(&view);
        assert!(after.route(&key_for_reserve()).is_none());
        assert!(after
            .resource(&SharedResourceKey {
                origin: "venue".to_owned(),
                canonical_listing: agreement("X_YES"),
                canonical_side: Side::Sell,
                canonical_price: q("0.6"),
            })
            .is_some());
        assert!(matches!(
            reserved_uses(&view, &after),
            Err(ReservationBindingError {
                reason: ReservationBindingReason::MissingNativeRoute,
                ..
            })
        ));
    }

    #[test]
    fn depth_index_reuses_native_meta_on_book_ticks_shares_observation_arc_and_invalidates_on_parent_or_effective_halt() {
        let utc = |ns: u64| crate::terms::utc_from_wall_ns(ns);
        let mut f = Folded::default();
        let parent = Agreement::of(Scoped::of(b"pub event", b"EV-1"));
        let listing = agreement("M-CACHE");
        f.apply(
            1,
            stamp(10),
            &Event::AgreementTerms {
                agreement: parent.clone(),
                params: vec![],
            },
        );
        f.apply(
            2,
            stamp(20),
            &Event::ListingDeclared {
                listing: listing.clone(),
                constituting_source: Source::of(Scoped::of(b"source", b"pub")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"parent")),
                    value: ParamValue::Agreement { agreement: parent.clone() },
                }],
                legs: vec![],
            },
        );
        let snap_book = |f: &mut Folded, cut: u64, bid_px: &str, ask_px: &str| {
            f.apply(
                cut,
                stamp(cut * 10),
                &Event::BookSnapshot {
                    origin: "venue".to_owned(),
                    stream_id: 1,
                    listing: listing.clone(),
                    extent: BookExtent::Full,
                    bids: vec![
                        BookLevel { price: q(bid_px), qty: q("5") },
                        BookLevel { price: q("0.30"), qty: q("7") },
                    ],
                    asks: vec![
                        BookLevel { price: q(ask_px), qty: q("4") },
                        BookLevel { price: q("0.80"), qty: q("6") },
                    ],
                    sequence: Some(cut),
                },
            );
        };
        snap_book(&mut f, 3, "0.40", "0.60");

        let mut index = DepthIndex::default();
        let changed = f.market.take_changed_slots();
        let inv1 = index.snapshot(
            &f.view,
            &f.market,
            &utc(30),
            &changed,
            [("venue".to_owned(), listing.clone(), vec![None])],
        );
        let cold1 = LiquidityInventory::at(&f, &utc(30));
        let k_bid1 = NativeRouteKey { origin: "venue".into(), listing: listing.clone(), side: Side::Sell, price: q("0.40") };
        let k_bid2 = NativeRouteKey { origin: "venue".into(), listing: listing.clone(), side: Side::Sell, price: q("0.30") };
        let r1 = inv1.lookup(&k_bid1).expect("bid1").1;
        let r2 = inv1.lookup(&k_bid2).expect("bid2").1;
        assert!(Arc::ptr_eq(&r1.authoritative, &r2.authoritative), "levels on one book must share Arc<BookObservation>");
        assert!(r1.authoritative == cold1.route(&k_bid1).expect("cold bid1").authoritative);

        // Steady-state price/qty tick hits cached NativeMeta and still matches cold compile bit-for-bit.
        snap_book(&mut f, 4, "0.45", "0.55");
        let changed = f.market.take_changed_slots();
        let inv2 = index.snapshot(&f.view, &f.market, &utc(40), &changed, []);
        let cold2 = LiquidityInventory::at(&f, &utc(40));
        let k_new = NativeRouteKey { origin: "venue".into(), listing: listing.clone(), side: Side::Sell, price: q("0.45") };
        assert!(
            inv2.lookup(&k_new).expect("new bid").1.authoritative
                == cold2.route(&k_new).expect("cold new bid").authoritative,
        );

        // Future-dated parent halt arriving without any listing change MUST register effective_at
        // boundary and retire the book once query time reaches effective_at = 100.
        f.apply(
            5,
            stamp(50),
            &Event::LifecycleSignal {
                origin: "venue".to_owned(),
                target: parent.clone(),
                kind: LifecycleKind::Halted,
                detail: "scheduled_halt".to_owned(),
                effective_at: Some(utc(100)),
            },
        );
        let changed = f.market.take_changed_slots();
        let inv_before = index.snapshot(&f.view, &f.market, &utc(99), &changed, []);
        assert!(inv_before.lookup(&k_new).is_some(), "halt not yet effective at 99");
        let inv_after = index.snapshot(&f.view, &f.market, &utc(100), &BTreeSet::new(), []);
        assert!(inv_after.lookup(&k_new).is_none(), "effective_at boundary must retire cached book at 100");
        assert!(LiquidityInventory::at(&f, &utc(100)).route(&k_new).is_none());

        // Parent agreement update must invalidate NativeMeta records.
        f.apply(
            6,
            stamp(60),
            &Event::LifecycleSignal {
                origin: "venue".to_owned(),
                target: parent.clone(),
                kind: LifecycleKind::Activated,
                detail: "resumed".to_owned(),
                effective_at: None,
            },
        );
        f.apply(
            7,
            stamp(70),
            &Event::AgreementTerms {
                agreement: parent,
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"tick")),
                    value: ParamValue::Scalar { value: q("0.01") },
                }],
            },
        );
        let changed = f.market.take_changed_slots();
        let inv_resumed = index.snapshot(&f.view, &f.market, &utc(110), &changed, []);
        let cold_resumed = LiquidityInventory::at(&f, &utc(110));
        assert!(
            inv_resumed.lookup(&k_new).expect("resumed").1.records
                == cold_resumed.route(&k_new).expect("cold resumed").records,
        );
    }
}
