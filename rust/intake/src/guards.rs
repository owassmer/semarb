//! Guards on resting orders, checked on the market lane.
//!
//! A resting order may name the book cells and published streams it must stay inside
//! ([`view::QuoteGuard`]). The boundary that admits it registers each guard here, and the market
//! lane, as it applies each step's market half, checks the guards on every cell and stream that
//! step touched. A breached guard sends its order to the boundary as a [`GuardBreach`] at once,
//! with no read of the fold: the breach names the order and the receipt that moved past the
//! band, and the boundary holds what the cancel's wire needs. A breached order's guards are
//! released with the breach, so it is sent once; a fill, a cancel or a close releases them too.

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Mutex, MutexGuard, OnceLock};

use exact::name::{Party, Quantity, Scoped};
use exact::num::{Cmp, Q};
use view::{Event, GuardSource, Market, Op, QuoteGuard, Transition};

/// A guard on a resting order, as the boundary that admitted the order registers it.
#[derive(Clone)]
pub struct Guarded {
    pub client_order_id: String,
    pub origin: String,
    pub account: String,
    pub guard: QuoteGuard,
}

/// A breached guard: the order it guards is to be cancelled. `cut` is the receipt whose step
/// moved the cell or stream past the guard's band, or retired or halted its book.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuardBreach {
    pub client_order_id: String,
    pub origin: String,
    pub account: String,
    pub cut: u64,
}

/// An order, by its venue and its client order id.
type Order = (String, String);

/// A name's registry and code bytes: what a listing, a party or a quantity is found by.
type NameKey = (Vec<u8>, Vec<u8>);

/// The orders a book guards, by its listing's registry and then its code.
type ListingOrders = HashMap<Vec<u8>, HashMap<Vec<u8>, Vec<Order>>>;

fn name_key(id: &Scoped) -> NameKey {
    (id.registry().to_vec(), id.code().to_vec())
}

#[derive(Default)]
struct Index {
    /// Each guarded order's account and guards.
    orders: HashMap<Order, (String, Vec<QuoteGuard>)>,
    /// The orders each book guards: by origin, then the listing's registry, then its code.
    books: HashMap<String, ListingOrders>,
    /// The orders each stream guards, by the stream's party and quantity.
    streams: HashMap<(NameKey, NameKey), Vec<Order>>,
}

impl Index {
    fn add(&mut self, order: &Order, guard: &QuoteGuard) {
        match &guard.source {
            GuardSource::Book { origin, listing } => {
                let (registry, code) = name_key(listing.id());
                let orders = self
                    .books
                    .entry(origin.clone())
                    .or_default()
                    .entry(registry)
                    .or_default()
                    .entry(code)
                    .or_default();
                if !orders.contains(order) {
                    orders.push(order.clone());
                }
            }
            GuardSource::Stream { party, quantity } => {
                let orders = self.streams.entry((name_key(party.id()), name_key(quantity.id()))).or_default();
                if !orders.contains(order) {
                    orders.push(order.clone());
                }
            }
        }
    }

    /// Take `order` out of every key it is guarded under: its account and guards.
    fn remove(&mut self, order: &Order) -> Option<(String, Vec<QuoteGuard>)> {
        let (account, guards) = self.orders.remove(order)?;
        for guard in &guards {
            match &guard.source {
                GuardSource::Book { origin, listing } => {
                    let id = listing.id();
                    if let Some(registries) = self.books.get_mut(origin.as_str()) {
                        if let Some(codes) = registries.get_mut(id.registry()) {
                            if let Some(orders) = codes.get_mut(id.code()) {
                                orders.retain(|o| o != order);
                                if orders.is_empty() {
                                    codes.remove(id.code());
                                }
                            }
                            if codes.is_empty() {
                                registries.remove(id.registry());
                            }
                        }
                        if registries.is_empty() {
                            self.books.remove(origin.as_str());
                        }
                    }
                }
                GuardSource::Stream { party, quantity } => {
                    let key = (name_key(party.id()), name_key(quantity.id()));
                    if let Some(orders) = self.streams.get_mut(&key) {
                        orders.retain(|o| o != order);
                        if orders.is_empty() {
                            self.streams.remove(&key);
                        }
                    }
                }
            }
        }
        Some((account, guards))
    }

    /// The orders guarded by the book of `listing` on `origin`.
    fn book_orders(&self, origin: &str, listing: &Scoped) -> &[Order] {
        match self
            .books
            .get(origin)
            .and_then(|registries| registries.get(listing.registry()))
            .and_then(|codes| codes.get(listing.code()))
        {
            Some(orders) => orders,
            None => &[],
        }
    }

    /// Every order guarded by a book of `origin`, or by any book when `origin` is `None`.
    fn origin_orders(&self, origin: Option<&str>) -> Vec<Order> {
        let mut found = Vec::new();
        for (book_origin, registries) in &self.books {
            if origin.is_some_and(|wanted| wanted != book_origin.as_str()) {
                continue;
            }
            for codes in registries.values() {
                for orders in codes.values() {
                    found.extend(orders.iter().cloned());
                }
            }
        }
        found
    }
}

/// Whether a book whose best bid and best ask are `bid` and `ask` is outside `guard`'s band. A
/// side the book does not state is outside it: with no bid there is no price the order's bid
/// stands behind, so the guard fails closed and the order is cancelled.
pub fn book_breached(guard: &QuoteGuard, bid: Option<&Q>, ask: Option<&Q>) -> bool {
    let below = guard
        .low
        .as_ref()
        .is_some_and(|low| bid.is_none_or(|bid| matches!(bid.compare(low), Cmp::Less)));
    let above = guard
        .high
        .as_ref()
        .is_some_and(|high| ask.is_none_or(|ask| matches!(ask.compare(high), Cmp::Greater)));
    below || above
}

/// Whether a stream value is outside `guard`'s band.
pub fn stream_breached(guard: &QuoteGuard, value: &Q) -> bool {
    guard.low.as_ref().is_some_and(|low| matches!(value.compare(low), Cmp::Less))
        || guard.high.as_ref().is_some_and(|high| matches!(value.compare(high), Cmp::Greater))
}

/// The guards of a capture's resting orders, shared by the boundary that registers them and the
/// market lane that checks them.
pub struct GuardBook {
    index: Mutex<Index>,
    /// How many orders are guarded. A step is checked only while one is.
    guarded: AtomicUsize,
    breaches: mpsc::Sender<GuardBreach>,
    /// Called after a step's breaches are sent, so the boundary takes them at once.
    wake: OnceLock<Box<dyn Fn() + Send + Sync>>,
}

impl GuardBook {
    /// An empty guard book, and the breaches it sends, for the boundary.
    pub fn new() -> (Arc<GuardBook>, mpsc::Receiver<GuardBreach>) {
        let (breaches, received) = mpsc::channel();
        let book = GuardBook {
            index: Mutex::new(Index::default()),
            guarded: AtomicUsize::new(0),
            breaches,
            wake: OnceLock::new(),
        };
        (Arc::new(book), received)
    }

    fn lock(&self) -> MutexGuard<'_, Index> {
        self.index.lock().expect("guard book poisoned")
    }

    /// What the boundary calls after the lane sends a breach: its poll's wake. Set once.
    pub fn set_wake(&self, wake: Box<dyn Fn() + Send + Sync>) {
        // A second wake is refused; the first stands, and the boundary sets it once.
        let _ = self.wake.set(wake);
    }

    /// Guard a resting order: from the next step that touches the guard's cell or stream, a
    /// move outside its band cancels the order.
    pub fn register(&self, guarded: Guarded) {
        let Guarded { client_order_id, origin, account, guard } = guarded;
        let order = (origin, client_order_id);
        let mut index = self.lock();
        index.add(&order, &guard);
        index.orders.entry(order).or_insert_with(|| (account, Vec::new())).1.push(guard);
        self.guarded.store(index.orders.len(), Ordering::Release);
    }

    /// Release every guard of an order that is no longer resting: filled, cancelled or closed.
    pub fn release(&self, origin: &str, client_order_id: &str) {
        let mut index = self.lock();
        let _ = index.remove(&(origin.to_owned(), client_order_id.to_owned()));
        self.guarded.store(index.orders.len(), Ordering::Release);
    }

    /// How many orders are guarded.
    pub fn guarded(&self) -> usize {
        self.guarded.load(Ordering::Acquire)
    }

    /// Check the guards on the book of the listing `code` in `registry` of `origin`, whose best
    /// bid and ask are now `bid` and `ask`, or which its socket no longer holds (`held` false),
    /// and send each breached order once. The thread that writes the book's cell calls this right
    /// after it writes it, so a breach leaves at the receipt that moved the book (`cut`), with no
    /// fold between.
    #[allow(clippy::too_many_arguments)]
    pub fn check_book(&self, origin: &str, registry: &[u8], code: &[u8], bid: Option<&Q>, ask: Option<&Q>, held: bool, cut: u64) {
        if self.guarded.load(Ordering::Acquire) == 0 {
            return;
        }
        let mut index = self.lock();
        let orders: Vec<Order> = match index.books.get(origin).and_then(|registries| registries.get(registry)).and_then(|codes| codes.get(code)) {
            Some(orders) => orders.clone(),
            None => return,
        };
        let breached: Vec<Order> = orders
            .into_iter()
            .filter(|order| {
                index.orders.get(order).is_some_and(|(_, guards)| {
                    guards.iter().any(|guard| match &guard.source {
                        GuardSource::Book { origin: o, listing } => {
                            let id = listing.id();
                            o == origin && id.registry() == registry && id.code() == code && (!held || book_breached(guard, bid, ask))
                        }
                        GuardSource::Stream { .. } => false,
                    })
                })
            })
            .collect();
        if breached.is_empty() {
            return;
        }
        for order in breached {
            if let Some((account, _)) = index.remove(&order) {
                let (origin, client_order_id) = order;
                // A boundary that has gone takes no breach; there is no order left to cancel.
                let _ = self.breaches.send(GuardBreach { client_order_id, origin, account, cut });
            }
        }
        self.guarded.store(index.orders.len(), Ordering::Release);
        drop(index);
        if let Some(wake) = self.wake.get() {
            wake();
        }
    }

    /// Check the guards on the series `party` publishes of `quantity` against its value `value`,
    /// the quantity in the series' declared unit (as its cell holds it, and as decide states a
    /// band), and send each breached order once. The thread that reads the socket stating the value calls
    /// this after it writes the series' cell, so a breach leaves at the receipt that stated the
    /// value (`cut`), with no fold between.
    pub fn check_stream(&self, party: &Party, quantity: &Quantity, value: &Q, cut: u64) {
        if self.guarded.load(Ordering::Acquire) == 0 {
            return;
        }
        let mut index = self.lock();
        let key = (name_key(party.id()), name_key(quantity.id()));
        let orders: Vec<Order> = match index.streams.get(&key) {
            Some(orders) => orders.clone(),
            None => return,
        };
        let breached: Vec<Order> = orders
            .into_iter()
            .filter(|order| {
                index.orders.get(order).is_some_and(|(_, guards)| {
                    guards.iter().any(|guard| match &guard.source {
                        GuardSource::Stream { party: p, quantity: q } => p == party && q == quantity && stream_breached(guard, value),
                        GuardSource::Book { .. } => false,
                    })
                })
            })
            .collect();
        if breached.is_empty() {
            return;
        }
        for order in breached {
            if let Some((account, _)) = index.remove(&order) {
                let (origin, client_order_id) = order;
                // A boundary that has gone takes no breach; there is no order left to cancel.
                let _ = self.breaches.send(GuardBreach { client_order_id, origin, account, cut });
            }
        }
        self.guarded.store(index.orders.len(), Ordering::Release);
        drop(index);
        if let Some(wake) = self.wake.get() {
            wake();
        }
    }

    /// Check the guards on every cell and stream `transition` touched, against `market` as it
    /// stands after the transition's market halves are applied, and send each breached order
    /// once. The lane calls this with its market, for every step, in order.
    pub fn check(&self, market: &Market, transition: &Transition) {
        if self.guarded.load(Ordering::Acquire) == 0 {
            return;
        }
        let mut index = self.lock();
        let mut breached: Vec<Order> = Vec::new();
        for op in &transition.ops {
            match op {
                Op::Apply { event, .. } => {
                    if let Event::BookSnapshot { origin, listing, .. } | Event::BookUpdates { origin, listing, .. } = event {
                        let book = market.cell_of(origin, listing).and_then(|cell| cell.book.as_ref());
                        let bid = book.and_then(|book| book.bids.first()).map(|level| level.price);
                        let ask = book.and_then(|book| book.asks.first()).map(|level| level.price);
                        for order in index.book_orders(origin, listing.id()) {
                            let Some((_, guards)) = index.orders.get(order) else { continue };
                            let hit = guards.iter().any(|guard| match &guard.source {
                                GuardSource::Book { origin: o, listing: l } => {
                                    o == origin
                                        && l.id() == listing.id()
                                        && (book.is_none() || book_breached(guard, bid.as_ref(), ask.as_ref()))
                                }
                                GuardSource::Stream { .. } => false,
                            });
                            if hit {
                                breached.push(order.clone());
                            }
                        }
                    } else if let Event::StreamTick { party, quantity, value, unit, .. } = event {
                        // A stream's guards are stated in the series' declared unit (decide's
                        // bands come from the observation path, which notes unit.quantity(value)),
                        // so the figure checked is the quantity, never the venue's number.
                        let value = &unit.quantity(value);
                        let key = (name_key(party.id()), name_key(quantity.id()));
                        if let Some(orders) = index.streams.get(&key) {
                            for order in orders {
                                let Some((_, guards)) = index.orders.get(order) else { continue };
                                let hit = guards.iter().any(|guard| match &guard.source {
                                    GuardSource::Stream { party: p, quantity: q } => {
                                        p == party && q == quantity && stream_breached(guard, value)
                                    }
                                    GuardSource::Book { .. } => false,
                                });
                                if hit {
                                    breached.push(order.clone());
                                }
                            }
                        }
                    } else if let Event::Maintenance { origin, active: true } = event {
                        // The origin's books are halted: an order guarded by one has nothing
                        // to stand behind.
                        breached.extend(index.origin_orders(Some(origin.as_str())));
                    }
                }
                Op::RetireSubscription { origin, listing, .. } => {
                    breached.extend(index.book_orders(origin, listing.id()).iter().cloned());
                }
                Op::RetireStreamBooks { origin, .. } => {
                    // The stream's books are gone; an order guarded by a book of the origin
                    // that no longer has one is unguarded.
                    for order in index.origin_orders(Some(origin.as_str())) {
                        let Some((_, guards)) = index.orders.get(&order) else { continue };
                        let unbooked = guards.iter().any(|guard| match &guard.source {
                            GuardSource::Book { origin: o, listing } => {
                                o == origin && market.cell_of(o, listing).and_then(|cell| cell.book.as_ref()).is_none()
                            }
                            GuardSource::Stream { .. } => false,
                        });
                        if unbooked {
                            breached.push(order);
                        }
                    }
                }
                Op::RetireSessionBooks => breached.extend(index.origin_orders(None)),
                Op::Advance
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
                | Op::OpenSet { .. } => {}
            }
        }
        if breached.is_empty() {
            return;
        }
        let mut sent = false;
        for order in breached {
            if let Some((account, _)) = index.remove(&order) {
                let (origin, client_order_id) = order;
                // A boundary that has gone takes no breach; there is no order left to cancel.
                let _ = self.breaches.send(GuardBreach { client_order_id, origin, account, cut: transition.cut });
                sent = true;
            }
        }
        self.guarded.store(index.orders.len(), Ordering::Release);
        drop(index);
        if sent {
            if let Some(wake) = self.wake.get() {
                wake();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lane::MarketLane;
    use exact::name::{Agreement, Asset, Party, Quantity};
    use exact::num::{PosMag, PosQ, Sign};
    use exact::schema::{BookExtent, BookLevel};
    use exact::unit::{Denominator, Dimension, UnitSpec};
    use view::{Stamp, View};

    fn listing(code: &str) -> Agreement {
        Agreement::of(Scoped::of(b"kalshi market", code.as_bytes()))
    }

    fn cents(n: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(100).expect("a hundred is not zero"))
    }

    fn step(cut: u64, event: Event) -> Transition {
        Transition {
            cut,
            stamp: Stamp { wall_ns: cut, monotonic_ns: cut },
            ops: vec![Op::Apply { event, sequenced: false, sending_wall_ns: None }],
        }
    }

    fn book(listing: &Agreement, bid: u64, ask: u64) -> Event {
        Event::BookSnapshot {
            origin: "kalshi".to_owned(),
            stream_id: 1,
            listing: listing.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel { price: cents(bid), qty: Q::from_u64(10) }],
            asks: vec![BookLevel { price: cents(ask), qty: Q::from_u64(10) }],
            sequence: None,
        }
    }

    fn brti() -> (Party, Quantity) {
        (
            Party::of(Scoped::of(b"party", b"cf benchmarks")),
            Quantity::of(Scoped::of(b"quantity", b"BRTI")),
        )
    }

    fn tick(value: u64) -> Event {
        let (party, quantity) = brti();
        Event::StreamTick {
            party,
            quantity,
            stream_label: "BRTI".to_owned(),
            value: Q::from_u64(value),
            unit: UnitSpec::of(
                Dimension::Asset { asset: Asset::of(Scoped::of(b"asset", b"USD")) },
                Denominator::One,
                PosQ::one(),
            ),
            valid_at: None,
        }
    }

    fn guarded(id: &str, source: GuardSource, low: Option<Q>, high: Option<Q>) -> Guarded {
        Guarded {
            client_order_id: id.to_owned(),
            origin: "kalshi".to_owned(),
            account: "acct".to_owned(),
            guard: QuoteGuard { source, low, high },
        }
    }

    fn lane_with_guards() -> (MarketLane, Arc<GuardBook>, mpsc::Receiver<GuardBreach>) {
        let lane = MarketLane::new(Market::default(), &View::default(), 0);
        let (guards, breaches) = GuardBook::new();
        lane.guard_with(Arc::clone(&guards));
        (lane, guards, breaches)
    }

    #[test]
    fn a_book_that_moves_past_a_guard_cancels_its_order_once_and_others_do_not() {
        let (lane, guards, breaches) = lane_with_guards();
        let (guarded_listing, other) = (listing("GUARDED"), listing("OTHER"));
        lane.apply(&step(0, book(&guarded_listing, 40, 45)));
        lane.apply(&step(1, book(&other, 40, 45)));
        let source = GuardSource::Book { origin: "kalshi".to_owned(), listing: guarded_listing.clone() };
        guards.register(guarded("bid-1", source, Some(cents(39)), None));
        assert_eq!(guards.guarded(), 1);
        // Inside the band, and a move on another book: nothing.
        lane.apply(&step(2, book(&guarded_listing, 39, 44)));
        lane.apply(&step(3, book(&other, 10, 90)));
        assert!(breaches.try_recv().is_err());
        // The best bid falls below the band: the order is cancelled at that receipt, once.
        lane.apply(&step(4, book(&guarded_listing, 38, 44)));
        assert_eq!(
            breaches.try_recv().expect("a breach"),
            GuardBreach { client_order_id: "bid-1".to_owned(), origin: "kalshi".to_owned(), account: "acct".to_owned(), cut: 4 }
        );
        lane.apply(&step(5, book(&guarded_listing, 30, 44)));
        assert!(breaches.try_recv().is_err());
        assert_eq!(guards.guarded(), 0);
    }

    #[test]
    fn a_stream_outside_its_band_cancels_and_a_released_order_is_never_sent() {
        let (lane, guards, breaches) = lane_with_guards();
        let (party, quantity) = brti();
        let source = GuardSource::Stream { party, quantity };
        guards.register(guarded("ask-1", source.clone(), Some(Q::from_u64(100_000)), Some(Q::from_u64(101_000))));
        guards.register(guarded("ask-2", source, Some(Q::from_u64(90_000)), Some(Q::from_u64(110_000))));
        lane.apply(&step(0, tick(100_500)));
        assert!(breaches.try_recv().is_err());
        guards.release("kalshi", "ask-2");
        lane.apply(&step(1, tick(101_001)));
        assert_eq!(breaches.try_recv().expect("a breach").client_order_id, "ask-1");
        // ask-2 was released before the move that would have reached it.
        lane.apply(&step(2, tick(150_000)));
        assert!(breaches.try_recv().is_err());
    }

    #[test]
    fn a_halted_origin_or_a_retired_session_cancels_every_order_its_books_guard() {
        let (lane, guards, breaches) = lane_with_guards();
        let guarded_listing = listing("GUARDED");
        lane.apply(&step(0, book(&guarded_listing, 40, 45)));
        let source = GuardSource::Book { origin: "kalshi".to_owned(), listing: guarded_listing };
        guards.register(guarded("bid-1", source.clone(), Some(cents(39)), None));
        lane.apply(&step(1, Event::Maintenance { origin: "kalshi".to_owned(), active: true }));
        assert_eq!(breaches.try_recv().expect("a breach").cut, 1);
        guards.register(guarded("bid-2", source, None, Some(cents(50))));
        lane.apply(&Transition {
            cut: 2,
            stamp: Stamp { wall_ns: 2, monotonic_ns: 2 },
            ops: vec![Op::RetireSessionBooks],
        });
        assert_eq!(breaches.try_recv().expect("a breach").client_order_id, "bid-2");
    }

    #[test]
    fn a_band_is_inclusive_and_a_side_the_book_does_not_state_fails_closed() {
        let guard = |low: Option<Q>, high: Option<Q>| QuoteGuard {
            source: GuardSource::Book { origin: "kalshi".to_owned(), listing: listing("X") },
            low,
            high,
        };
        let (bid, ask) = (cents(40), cents(45));
        assert!(!book_breached(&guard(Some(cents(40)), Some(cents(45))), Some(&bid), Some(&ask)));
        assert!(book_breached(&guard(Some(cents(41)), None), Some(&bid), Some(&ask)));
        assert!(book_breached(&guard(None, Some(cents(44))), Some(&bid), Some(&ask)));
        assert!(book_breached(&guard(Some(cents(1)), None), None, Some(&ask)));
        assert!(!book_breached(&guard(None, None), None, None));
    }
}
