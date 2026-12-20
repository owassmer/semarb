//! Guards on resting orders, checked on the market lane.
//!
//! A resting order may name the book cells and published streams it must stay inside
//! ([`view::QuoteGuard`]). The boundary that admits it registers each guard here, and the market
//! lane, as it applies each step's market half, checks the guards on every cell and stream that
//! step touched. A breached guard sends its order to the boundary as a [`GuardBreach`] at once,
//! with no read of the fold: the breach names the order and the receipt that moved past the
//! band, and the boundary holds what the cancel's wire needs. A breached order's guards are
//! released with the breach, so it is sent once; a fill, a cancel or a close releases them too.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Mutex, MutexGuard, OnceLock};

use exact::name::{Party, Quantity, Scoped};
use exact::num::{Cmp, Q};
use view::{Event, GuardSource, LifecycleKind, Market, Op, QuoteGuard, SemanticGuard, Transition};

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
    /// Each guarded order's account and quote guards.
    orders: HashMap<Order, (String, Vec<QuoteGuard>)>,
    /// The orders each book guards: by origin, then the listing's registry, then its code.
    books: HashMap<String, ListingOrders>,
    /// The orders each stream guards, by the stream's party and quantity.
    streams: HashMap<(NameKey, NameKey), Vec<Order>>,
    /// Each order carrying a wire-speed [`SemanticGuard`].
    semantic_orders: HashMap<Order, (String, SemanticGuard)>,
    /// Reverse index: `declaration_key` -> guarded orders watching that listing/ancestor digest.
    by_decl: HashMap<Vec<u8>, Vec<Order>>,
    /// Reverse index: listing `(registry, code)` -> guarded orders requiring it open/undetermined.
    by_listing: HashMap<view::Key, Vec<Order>>,
    /// Reverse index: governing source `(registry, code)` -> guarded orders watching its digest.
    by_source: HashMap<view::Key, Vec<Order>>,
    /// Orders ordered by exclusive wall-clock validity ceiling (`valid_until_ns`).
    by_valid_until: BTreeMap<u64, Vec<Order>>,
    /// Reverse index: `SemGen` key hash -> guarded orders bound to that relational digest (Step 3).
    by_semgen: HashMap<u64, Vec<Order>>,
    /// Live catalog-lane mutations observed in this run for zero-lock-on-catalog pre-send checks.
    live_decl: HashMap<Vec<u8>, [u8; 32]>,
    /// Merged standing declaration state per entity (`b'L'`/`b'A'`), matching `View::apply_ledger`
    /// upsert semantics so partial-subset ticks (e.g. `ws/markets` `quote_currency` after
    /// `PinListing`) never overwrite merged digests or trigger spurious cancel breaches.
    live_standing: HashMap<Vec<u8>, view::StandingDeclaration>,
    /// Listings observed determined or finalized on the catalog lane (monotone: never cleared).
    determined: HashSet<view::Key>,
    /// Listings currently in a non-open lifecycle state (`Halted`/`Closed`/`Finalized`/`CorporateAction`).
    halted: HashSet<view::Key>,
    /// Live governing-source digest observed on the catalog lane (`None` = `SourceUnavailable`).
    live_sources: HashMap<view::Key, Option<[u8; 32]>>,
    /// In-memory `SemGen` table `(key_hash -> state_digest)` pushed directly from in-process
    /// `DirectSystemOne` via [`GuardBook::observe_semgens`].
    live_semgens: HashMap<u64, u64>,
    /// Latest cut at which `observe_semgens` published an authoritative relational table.
    semgen_cut: u64,
    /// Latest catalog/lane transition cut and wall clock observed.
    last_cut: u64,
    last_wall_ns: u64,
}

fn push_unique_order(slot: &mut Vec<Order>, order: &Order) {
    if !slot.contains(order) {
        slot.push(order.clone());
    }
}

fn remove_order_from<K: Eq + std::hash::Hash>(map: &mut HashMap<K, Vec<Order>>, key: &K, order: &Order) {
    if let Some(orders) = map.get_mut(key) {
        orders.retain(|o| o != order);
        if orders.is_empty() {
            map.remove(key);
        }
    }
}

fn non_open_lifecycle(kind: LifecycleKind) -> bool {
    matches!(
        kind,
        LifecycleKind::Halted
            | LifecycleKind::Closed
            | LifecycleKind::Finalized
            | LifecycleKind::CorporateAction
    )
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
                push_unique_order(orders, order);
            }
            GuardSource::Stream { party, quantity } => {
                let orders = self.streams.entry((name_key(party.id()), name_key(quantity.id()))).or_default();
                push_unique_order(orders, order);
            }
        }
    }

    fn add_semantic(&mut self, order: &Order, account: String, guard: SemanticGuard) {
        // Remove any prior semantic guard for the same order before indexing the new one.
        let _ = self.remove_semantic(order);
        for (decl_key, _) in &guard.declarations {
            push_unique_order(self.by_decl.entry(decl_key.clone()).or_default(), order);
        }
        for listing_key in &guard.open_listings {
            push_unique_order(self.by_listing.entry(listing_key.clone()).or_default(), order);
        }
        for (source_key, _) in &guard.sources {
            push_unique_order(self.by_source.entry(source_key.clone()).or_default(), order);
        }
        if let Some(until) = guard.valid_until_ns {
            push_unique_order(self.by_valid_until.entry(until).or_default(), order);
        }
        for &(key_hash, _) in &guard.sem_gens {
            push_unique_order(self.by_semgen.entry(key_hash).or_default(), order);
        }
        self.semantic_orders.insert(order.clone(), (account, guard));
    }

    fn remove_semantic(&mut self, order: &Order) -> Option<String> {
        let (account, guard) = self.semantic_orders.remove(order)?;
        for (decl_key, _) in &guard.declarations {
            remove_order_from(&mut self.by_decl, decl_key, order);
        }
        for listing_key in &guard.open_listings {
            remove_order_from(&mut self.by_listing, listing_key, order);
        }
        for (source_key, _) in &guard.sources {
            remove_order_from(&mut self.by_source, source_key, order);
        }
        if let Some(until) = guard.valid_until_ns {
            if let Some(orders) = self.by_valid_until.get_mut(&until) {
                orders.retain(|o| o != order);
                if orders.is_empty() {
                    self.by_valid_until.remove(&until);
                }
            }
        }
        for &(key_hash, _) in &guard.sem_gens {
            remove_order_from(&mut self.by_semgen, &key_hash, order);
        }
        Some(account)
    }

    /// Take `order` out of every quote AND semantic guard key it is registered under, returning
    /// its account if either was present.
    fn remove_any(&mut self, order: &Order) -> Option<String> {
        let quote_account = self.remove_quotes(order).map(|(account, _)| account);
        let sem_account = self.remove_semantic(order);
        match quote_account {
            Some(account) => Some(account),
            None => sem_account,
        }
    }

    /// Take `order` out of every quote guard key it is guarded under: its account and guards.
    fn remove_quotes(&mut self, order: &Order) -> Option<(String, Vec<QuoteGuard>)> {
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
                    remove_order_from(&mut self.streams, &key, order);
                }
            }
        }
        Some((account, guards))
    }

    fn check_semantic_against_live(&self, guard: &SemanticGuard, wall_ns: u64) -> Result<(), &'static str> {
        if guard.valid_until_ns.is_some_and(|until| wall_ns >= until) {
            return Err("semantic_guard_expired");
        }
        for (decl_key, expected) in &guard.declarations {
            if self.live_decl.get(decl_key).is_some_and(|actual| actual != expected) {
                return Err("semantic_guard_declaration_changed");
            }
        }
        for listing_key in &guard.open_listings {
            if self.determined.contains(listing_key) || self.halted.contains(listing_key) {
                return Err("semantic_guard_listing_not_open");
            }
        }
        for (source_key, expected) in &guard.sources {
            if let Some(actual) = self.live_sources.get(source_key) {
                if actual.as_ref() != Some(expected) {
                    return Err("semantic_guard_source_changed");
                }
            }
        }
        // Fail closed on relational `SemGen` guards: if the in-memory table has not yet published
        // the key, or its digest differs from what the decision cited, refuse immediately.
        for &(key_hash, expected) in &guard.sem_gens {
            if self.live_semgens.get(&key_hash) != Some(&expected) {
                return Err("semantic_guard_semgen_changed");
            }
        }
        Ok(())
    }

    fn active_count(&self) -> usize {
        self.orders.len() + self.semantic_orders.len()
    }

    fn next_valid_until(&self) -> u64 {
        match self.by_valid_until.keys().next() {
            Some(&ts) => ts,
            None => u64::MAX,
        }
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
/// ONE canonical `View` + `Market` fold that checks them.
pub struct GuardBook {
    index: Mutex<Index>,
    /// How many order guards are active (quote + semantic). A market-only step is skipped when 0.
    guarded: AtomicUsize,
    /// How many resting semantic guards carry relational `SemGen` expectations.
    semgen_guarded: AtomicUsize,
    /// Earliest `valid_until_ns` among active semantic guards (`u64::MAX` when none) for O(1)
    /// lock-free wall-clock checks in `capture::orders`.
    min_valid_until: AtomicU64,
    /// When `true`, authoritative merged standing-declaration digests are pushed directly from
    /// `View::semantic_declared` via [`Self::observe_declarations`] instead of reconstructing
    /// partial standing state on the market lane from post-restart events alone.
    authoritative_decl: AtomicBool,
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
            semgen_guarded: AtomicUsize::new(0),
            min_valid_until: AtomicU64::new(u64::MAX),
            authoritative_decl: AtomicBool::new(false),
            breaches,
            wake: OnceLock::new(),
        };
        (Arc::new(book), received)
    }

    /// Replace the authoritative in-memory `SemGen` table (`key_hash -> state_digest`) directly
    /// from in-process `DirectSystemOne` at `cut`, immediately breaching any resting order whose
    /// `SemanticGuard.sem_gens` cites a missing or mutated digest (zero SHM, zero polling).
    pub fn observe_semgens(&self, cut: u64, table: BTreeMap<u64, u64>) {
        let mut index = self.lock();
        index.last_cut = index.last_cut.max(cut);
        index.semgen_cut = index.semgen_cut.max(cut);
        index.live_semgens.clear();
        index.live_semgens.reserve(table.len());
        for (k, v) in table {
            index.live_semgens.insert(k, v);
        }
        if index.by_semgen.is_empty() {
            return;
        }
        let breached: Vec<Order> = index
            .semantic_orders
            .iter()
            .filter(|(_, (_, guard))| {
                guard
                    .sem_gens
                    .iter()
                    .any(|&(key_hash, expected)| index.live_semgens.get(&key_hash) != Some(&expected))
            })
            .map(|(order, _)| order.clone())
            .collect();
        if breached.is_empty() {
            return;
        }
        let breach_cut = cut.max(index.semgen_cut);
        let sent = self.emit_breaches(&mut index, breached, breach_cut);
        drop(index);
        if sent {
            if let Some(wake) = self.wake.get() {
                wake();
            }
        }
    }

    /// Incrementally apply `O(|Δ|)` `SemGen` upserts and removals pushed from `DirectSystemOne`
    /// at `cut`, updating only touched keys in `live_semgens` and checking only resting orders
    /// indexed under those changed keys in `by_semgen` (zero full-table clones on quiet ticks).
    pub fn observe_semgen_delta(&self, cut: u64, upserts: &[(u64, u64)], removals: &[u64]) {
        if upserts.is_empty() && removals.is_empty() {
            return;
        }
        let mut index = self.lock();
        index.last_cut = index.last_cut.max(cut);
        index.semgen_cut = index.semgen_cut.max(cut);
        let mut touched: Vec<u64> = Vec::new();
        for &(k, v) in upserts {
            let changed = index.live_semgens.insert(k, v) != Some(v);
            if changed {
                touched.push(k);
            }
        }
        for &k in removals {
            if index.live_semgens.remove(&k).is_some() {
                touched.push(k);
            }
        }
        if touched.is_empty() || index.by_semgen.is_empty() {
            return;
        }
        let mut breached: Vec<Order> = Vec::new();
        for key_hash in touched {
            if let Some(orders) = index.by_semgen.get(&key_hash) {
                for order in orders {
                    let Some((_, guard)) = index.semantic_orders.get(order) else { continue };
                    let mismatch = guard.sem_gens.iter().any(|&(kh, expected)| {
                        index.live_semgens.get(&kh) != Some(&expected)
                    });
                    if mismatch {
                        breached.push(order.clone());
                    }
                }
            }
        }
        if breached.is_empty() {
            return;
        }
        let breach_cut = cut.max(index.semgen_cut);
        let sent = self.emit_breaches(&mut index, breached, breach_cut);
        drop(index);
        if sent {
            if let Some(wake) = self.wake.get() {
                wake();
            }
        }
    }

    /// Route `ListingDeclared` / `AgreementTerms` digest updates exclusively through
    /// [`Self::observe_declarations`] from the authoritative `View` fold (which holds checkpointed
    /// standing state across restarts) instead of reconstructing partial events on `MarketLane`.
    pub fn use_authoritative_declarations(&self) {
        self.authoritative_decl.store(true, Ordering::Release);
    }

    /// Record authoritative merged standing-declaration digests directly from `View::semantic_declared`
    /// at `cut`, updating `live_decl` in a single lock acquisition and immediately breaching any
    /// resting order whose `SemanticGuard` expected a different digest.
    pub fn observe_declarations(&self, updates: &[(Vec<u8>, [u8; 32])], cut: u64) {
        if updates.is_empty() {
            return;
        }
        let mut index = self.lock();
        index.last_cut = index.last_cut.max(cut);
        let mut breached: Vec<Order> = Vec::new();
        for (decl_key, digest) in updates {
            index.live_decl.insert(decl_key.clone(), *digest);
            if let Some(orders) = index.by_decl.get(decl_key) {
                for order in orders {
                    let Some((_, guard)) = index.semantic_orders.get(order) else { continue };
                    let changed = guard
                        .declarations
                        .iter()
                        .any(|(k, expected)| k == decl_key && expected != digest);
                    if changed {
                        breached.push(order.clone());
                    }
                }
            }
        }
        if breached.is_empty() {
            return;
        }
        let sent = self.emit_breaches(&mut index, breached, cut);
        drop(index);
        if sent {
            if let Some(wake) = self.wake.get() {
                wake();
            }
        }
    }

    fn lock(&self) -> MutexGuard<'_, Index> {
        self.index.lock().expect("guard book poisoned")
    }

    fn sync_atomics(&self, index: &Index) {
        self.guarded.store(index.active_count(), Ordering::Release);
        self.semgen_guarded.store(index.by_semgen.len(), Ordering::Release);
        self.min_valid_until.store(index.next_valid_until(), Ordering::Release);
    }

    /// Whether any resting order currently holds a relational `SemGen` guard (~1 ns atomic load).
    pub fn has_semgen_guards(&self) -> bool {
        self.semgen_guarded.load(Ordering::Acquire) > 0
    }

    fn emit_breaches(&self, index: &mut Index, breached: Vec<Order>, cut: u64) -> bool {
        let mut sent = false;
        for order in breached {
            if let Some(account) = index.remove_any(&order) {
                let (origin, client_order_id) = order;
                // A boundary that has gone takes no breach; there is no order left to cancel.
                let _ = self.breaches.send(GuardBreach { client_order_id, origin, account, cut });
                sent = true;
            }
        }
        if sent {
            self.sync_atomics(index);
        }
        sent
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
        self.sync_atomics(&index);
    }

    /// Register a wire-speed [`SemanticGuard`] for a resting order. Atomically checks against
    /// live catalog-lane state and the in-memory `SemGen` table so any mutation arriving between
    /// pre-send and registration fires an immediate [`GuardBreach`] with zero TOCTOU gap.
    pub fn register_semantic(
        &self,
        client_order_id: String,
        origin: String,
        account: String,
        guard: SemanticGuard,
    ) {
        if guard.is_empty() {
            return;
        }
        let order = (origin, client_order_id);
        let mut index = self.lock();
        let wall_ns = index.last_wall_ns;
        if index.check_semantic_against_live(&guard, wall_ns).is_err() {
            let cut = index.last_cut;
            let _ = index.remove_any(&order);
            self.sync_atomics(&index);
            let (origin, client_order_id) = order;
            let _ = self.breaches.send(GuardBreach { client_order_id, origin, account, cut });
            drop(index);
            if let Some(wake) = self.wake.get() {
                wake();
            }
            return;
        }
        index.add_semantic(&order, account, guard);
        self.sync_atomics(&index);
    }

    /// Check a [`SemanticGuard`] pre-send against live semantic state, the in-memory `SemGen`
    /// table, and `wall_ns`. Fails closed on any missing or mismatched `sem_gens` digest.
    pub fn check_semantic_pre_send(
        &self,
        guard: &SemanticGuard,
        wall_ns: u64,
    ) -> Result<(), &'static str> {
        if guard.valid_until_ns.is_some_and(|until| wall_ns >= until) {
            return Err("semantic_guard_expired");
        }
        if !guard.declarations.is_empty()
            || !guard.open_listings.is_empty()
            || !guard.sources.is_empty()
            || !guard.sem_gens.is_empty()
        {
            let index = self.lock();
            index.check_semantic_against_live(guard, wall_ns)?;
        }
        Ok(())
    }

    /// Check whether any active resting semantic guard's `valid_until_ns` has elapsed at `wall_ns`.
    /// Costs one atomic load (~2 ns, zero lock) when no semantic deadline is due.
    pub fn check_wall_clock(&self, wall_ns: u64, cut: u64) {
        if wall_ns < self.min_valid_until.load(Ordering::Acquire) {
            return;
        }
        let mut index = self.lock();
        let mut breached = Vec::new();
        for (&until, orders) in &index.by_valid_until {
            if until > wall_ns {
                break;
            }
            breached.extend(orders.iter().cloned());
        }
        let sent = self.emit_breaches(&mut index, breached, cut);
        drop(index);
        if sent {
            if let Some(wake) = self.wake.get() {
                wake();
            }
        }
    }

    /// Release every quote and semantic guard of an order that is no longer resting: filled,
    /// cancelled, or closed.
    pub fn release(&self, origin: &str, client_order_id: &str) {
        let mut index = self.lock();
        let _ = index.remove_any(&(origin.to_owned(), client_order_id.to_owned()));
        self.sync_atomics(&index);
    }

    /// How many orders have active quote or semantic guards.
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
        let sent = self.emit_breaches(&mut index, breached, cut);
        drop(index);
        if sent {
            if let Some(wake) = self.wake.get() {
                wake();
            }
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
        let sent = self.emit_breaches(&mut index, breached, cut);
        drop(index);
        if sent {
            if let Some(wake) = self.wake.get() {
                wake();
            }
        }
    }

    /// Check the guards on every cell, stream, and semantic event `transition` touched, against
    /// `market` as it stands after the transition's market halves are applied, and send each
    /// breached order once. The lane calls this with its market, for every step, in order.
    pub fn check(&self, market: &Market, transition: &Transition) {
        let authoritative_decl = self.authoritative_decl.load(Ordering::Acquire);
        let has_semantic_event = transition.ops.iter().any(|op| {
            matches!(
                op,
                Op::Apply {
                    event: Event::Determination { .. }
                        | Event::SettlementFinalized { .. }
                        | Event::LifecycleSignal { .. }
                        | Event::SourceServed { .. }
                        | Event::SourceUnavailable { .. },
                    ..
                }
            ) || (!authoritative_decl
                && matches!(
                    op,
                    Op::Apply {
                        event: Event::ListingDeclared { .. } | Event::AgreementTerms { .. },
                        ..
                    }
                ))
        });
        if !has_semantic_event && self.guarded.load(Ordering::Acquire) == 0 {
            return;
        }
        let mut index = self.lock();
        index.last_cut = index.last_cut.max(transition.cut);
        index.last_wall_ns = index.last_wall_ns.max(transition.stamp.wall_ns);
        let mut breached: Vec<Order> = Vec::new();
        for (&until, orders) in &index.by_valid_until {
            if until > transition.stamp.wall_ns {
                break;
            }
            breached.extend(orders.iter().cloned());
        }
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
                    } else if !authoritative_decl
                        && matches!(event, Event::ListingDeclared { .. } | Event::AgreementTerms { .. })
                    {
                        if let Some((decl_key, incoming)) = view::StandingDeclaration::from_event(event) {
                            let digest = match index.live_standing.get_mut(&decl_key) {
                                Some(existing) => {
                                    let _ = existing.merge_event(event);
                                    existing.digest()
                                }
                                None => {
                                    let d = incoming.digest();
                                    index.live_standing.insert(decl_key.clone(), incoming);
                                    d
                                }
                            };
                            index.live_decl.insert(decl_key.clone(), digest);
                            if let Some(orders) = index.by_decl.get(&decl_key) {
                                for order in orders {
                                    let Some((_, guard)) = index.semantic_orders.get(order) else { continue };
                                    let changed = guard
                                        .declarations
                                        .iter()
                                        .any(|(k, expected)| *k == decl_key && *expected != digest);
                                    if changed {
                                        breached.push(order.clone());
                                    }
                                }
                            }
                        }
                    } else if let Event::Determination { listing, .. } | Event::SettlementFinalized { listing } = event {
                        let key = name_key(listing.id());
                        index.determined.insert(key.clone());
                        if let Some(orders) = index.by_listing.get(&key) {
                            breached.extend(orders.iter().cloned());
                        }
                    } else if let Event::LifecycleSignal { target, kind, .. } = event {
                        let key = name_key(target.id());
                        if non_open_lifecycle(*kind) {
                            index.halted.insert(key.clone());
                            if let Some(orders) = index.by_listing.get(&key) {
                                breached.extend(orders.iter().cloned());
                            }
                        } else {
                            index.halted.remove(&key);
                        }
                    } else if let Event::SourceServed { source, digest, .. } = event {
                        let key = name_key(source.id());
                        let Ok(sha) = <[u8; 32]>::try_from(digest.bytes()) else {
                            continue;
                        };
                        index.live_sources.insert(key.clone(), Some(sha));
                        if let Some(orders) = index.by_source.get(&key) {
                            for order in orders {
                                let Some((_, guard)) = index.semantic_orders.get(order) else { continue };
                                let changed = guard
                                    .sources
                                    .iter()
                                    .any(|(k, expected)| *k == key && *expected != sha);
                                if changed {
                                    breached.push(order.clone());
                                }
                            }
                        }
                    } else if let Event::SourceUnavailable { source, .. } = event {
                        let key = name_key(source.id());
                        index.live_sources.insert(key.clone(), None);
                        if let Some(orders) = index.by_source.get(&key) {
                            breached.extend(orders.iter().cloned());
                        }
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
        let sent = self.emit_breaches(&mut index, breached, transition.cut);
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
    use exact::name::{Agreement, Asset, Party, Quantity};
    use exact::num::{PosMag, PosQ, Sign};
    use exact::schema::{BookExtent, BookLevel};
    use exact::unit::{Denominator, Dimension, UnitSpec};
    use view::{Folded, Stamp};

    struct TestMarket {
        folded: std::cell::RefCell<Folded>,
        guards: Arc<GuardBook>,
    }

    impl TestMarket {
        fn apply(&self, transition: &Transition) {
            let mut folded = self.folded.borrow_mut();
            folded.apply_transition(transition);
            self.guards.check(&folded.market, transition);
        }
    }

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

    fn lane_with_guards() -> (TestMarket, Arc<GuardBook>, mpsc::Receiver<GuardBreach>) {
        let (guards, breaches) = GuardBook::new();
        let lane = TestMarket {
            folded: std::cell::RefCell::new(Folded::default()),
            guards: Arc::clone(&guards),
        };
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

    #[test]
    fn semantic_guards_breach_on_rule_edit_source_change_determination_halt_and_expiry_without_false_breaches(
    ) {
        use exact::name::Source;
        use exact::schema::{Digest, Param, ParamValue};

        let (lane, guards, breaches) = lane_with_guards();
        let lx = listing("KXSEM-1");
        let lx_key = name_key(lx.id());
        let src_const = Source::of(Scoped::of(b"kalshi", b"api"));
        let doc_src = Source::of(Scoped::of(b"issuer", b"rulebook-pdf"));
        let doc_key = name_key(doc_src.id());
        let title_param = Param {
            quantity: Quantity::of(Scoped::of(b"term", b"title")),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"kalshi/text", b"rule-v1")),
            },
        };
        let membership_param = Param {
            quantity: Quantity::of(Scoped::of(b"term", b"membership")),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"kalshi/event", b"ev-1")),
            },
        };
        let decl_v1 = Event::ListingDeclared {
            listing: lx.clone(),
            constituting_source: src_const.clone(),
            params: vec![title_param.clone(), membership_param.clone()],
            legs: Vec::new(),
        };
        let (decl_key, digest_v1) = decl_v1.semantic_guard_digest().expect("semantic declaration digest");
        // Positive control (W6.1): reordered and duplicate params produce the exact same
        // canonical `semantic_guard_digest` without triggering a spurious cancel.
        let decl_v1_reordered = Event::ListingDeclared {
            listing: lx.clone(),
            constituting_source: src_const.clone(),
            params: vec![
                membership_param,
                Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"title")),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(b"kalshi/text", b"overridden-dup")),
                    },
                },
                title_param.clone(),
            ],
            legs: Vec::new(),
        };
        assert_eq!(
            decl_v1_reordered.semantic_guard_digest().expect("reordered digest").1,
            digest_v1,
            "reordered/duplicate params must preserve semantic_guard_digest"
        );
        // Partial-subset restatement (e.g. `rest/markets` omitting `rest/events` membership).
        let decl_v1_subset = Event::ListingDeclared {
            listing: lx.clone(),
            constituting_source: src_const.clone(),
            params: vec![title_param],
            legs: Vec::new(),
        };
        let sha_v1 = [0x11; 32];
        let sha_v2 = [0x22; 32];

        let base_guard = SemanticGuard {
            declarations: vec![(decl_key.clone(), digest_v1)],
            open_listings: vec![lx_key.clone()],
            sources: vec![(doc_key.clone(), sha_v1)],
            valid_until_ns: Some(1_000_000),
            sem_gens: Vec::new(),
        };

        // 1. Seed identical declaration + partial subset restatement + identical source + Activated lifecycle: 0 breaches!
        lane.apply(&Transition {
            cut: 1,
            stamp: Stamp { wall_ns: 100, monotonic_ns: 100 },
            ops: vec![
                Op::Apply { event: decl_v1.clone(), sequenced: true, sending_wall_ns: None },
                Op::Apply { event: decl_v1_subset, sequenced: true, sending_wall_ns: None },
                Op::Apply {
                    event: Event::SourceServed {
                        source: doc_src.clone(),
                        digest: Digest::from_bytes(&sha_v1).expect("32-byte digest"),
                        version_tag: None,
                        published_at: None,
                        effective_at: None,
                        supersedes: None,
                        content_type: None,
                        body: None,
                        body_len: Some(12),
                        body_stored: false,
                    },
                    sequenced: true,
                    sending_wall_ns: None,
                },
                Op::Apply {
                    event: Event::LifecycleSignal {
                        origin: "kalshi".to_owned(),
                        target: lx.clone(),
                        kind: LifecycleKind::Activated,
                        detail: String::new(),
                        effective_at: None,
                    },
                    sequenced: true,
                    sending_wall_ns: None,
                },
            ],
        });
        assert!(guards.check_semantic_pre_send(&base_guard, 500).is_ok());
        assert_eq!(
            guards.check_semantic_pre_send(&base_guard, 1_000_000),
            Err("semantic_guard_expired")
        );

        // Register order with BOTH a QuoteGuard and a SemanticGuard.
        let quote_source = GuardSource::Book { origin: "kalshi".to_owned(), listing: lx.clone() };
        guards.register(guarded("ord-decl", quote_source.clone(), Some(cents(30)), None));
        guards.register_semantic("ord-decl".to_owned(), "kalshi".to_owned(), "acct-1".to_owned(), base_guard.clone());
        assert!(breaches.try_recv().is_err());

        // Identical declaration restatement + identical source digest must NOT breach.
        lane.apply(&Transition {
            cut: 2,
            stamp: Stamp { wall_ns: 200, monotonic_ns: 200 },
            ops: vec![Op::Apply { event: decl_v1.clone(), sequenced: true, sending_wall_ns: None }],
        });
        assert!(breaches.try_recv().is_err());

        // 2. Rule edit (changed ListingDeclared) breaches ONCE and removes BOTH quote & semantic guards.
        let decl_v2 = Event::ListingDeclared {
            listing: lx.clone(),
            constituting_source: src_const,
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"title")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"kalshi/text", b"rule-v2-amended")),
                },
            }],
            legs: Vec::new(),
        };
        let mut expected_standing = view::StandingDeclaration::from_event(&decl_v1)
            .expect("standing v1")
            .1;
        assert!(expected_standing.merge_event(&decl_v2));
        let digest_v2 = expected_standing.digest();
        assert_ne!(digest_v1, digest_v2);
        lane.apply(&Transition {
            cut: 3,
            stamp: Stamp { wall_ns: 300, monotonic_ns: 300 },
            ops: vec![Op::Apply { event: decl_v2, sequenced: true, sending_wall_ns: None }],
        });
        let b = breaches.try_recv().expect("rule edit must breach");
        assert_eq!((b.client_order_id.as_str(), b.cut), ("ord-decl", 3));
        assert!(breaches.try_recv().is_err(), "combined quote+semantic guard must breach once");
        assert_eq!(guards.guarded(), 0);
        // Pre-send with stale v1 digest now fails closed.
        assert_eq!(
            guards.check_semantic_pre_send(&base_guard, 350),
            Err("semantic_guard_declaration_changed")
        );
        // Zero TOCTOU gap: registering stale v1 semantic guard immediately fires breach!
        guards.register_semantic("ord-toctou".to_owned(), "kalshi".to_owned(), "acct-1".to_owned(), base_guard.clone());
        assert_eq!(breaches.try_recv().expect("TOCTOU immediate breach").client_order_id, "ord-toctou");

        // 3. Governing PDF amendment (`SourceServed` with sha_v2) breaches resting order.
        let guard_v2 = SemanticGuard {
            declarations: vec![(decl_key.clone(), digest_v2)],
            open_listings: vec![lx_key.clone()],
            sources: vec![(doc_key.clone(), sha_v1)],
            valid_until_ns: Some(1_000_000),
            sem_gens: Vec::new(),
        };
        guards.register_semantic("ord-pdf".to_owned(), "kalshi".to_owned(), "acct-1".to_owned(), guard_v2);
        lane.apply(&Transition {
            cut: 4,
            stamp: Stamp { wall_ns: 400, monotonic_ns: 400 },
            ops: vec![Op::Apply {
                event: Event::SourceServed {
                    source: doc_src.clone(),
                    digest: Digest::from_bytes(&sha_v2).expect("32-byte digest"),
                    version_tag: None,
                    published_at: None,
                    effective_at: None,
                    supersedes: None,
                    content_type: None,
                    body: None,
                    body_len: Some(16),
                    body_stored: false,
                },
                sequenced: true,
                sending_wall_ns: None,
            }],
        });
        assert_eq!(breaches.try_recv().expect("PDF revision breach").client_order_id, "ord-pdf");

        // 4. Wall-clock expiry via `check_wall_clock` breaches resting order with zero frames.
        let guard_exp = SemanticGuard {
            declarations: vec![(decl_key.clone(), digest_v2)],
            open_listings: vec![lx_key.clone()],
            sources: vec![(doc_key.clone(), sha_v2)],
            valid_until_ns: Some(5_000),
            sem_gens: Vec::new(),
        };
        guards.register_semantic("ord-exp".to_owned(), "kalshi".to_owned(), "acct-1".to_owned(), guard_exp.clone());
        guards.check_wall_clock(4_999, 4);
        assert!(breaches.try_recv().is_err());
        guards.check_wall_clock(5_000, 4);
        assert_eq!(breaches.try_recv().expect("wall-clock expiry breach").client_order_id, "ord-exp");

        // 5. Lifecycle Halted breaches; Resumed clears halt; Determination is monotone (never cleared by Resumed).
        let guard_life = SemanticGuard {
            declarations: vec![(decl_key, digest_v2)],
            open_listings: vec![lx_key],
            sources: vec![(doc_key, sha_v2)],
            valid_until_ns: None,
            sem_gens: Vec::new(),
        };
        guards.register_semantic("ord-halt".to_owned(), "kalshi".to_owned(), "acct-1".to_owned(), guard_life.clone());
        lane.apply(&Transition {
            cut: 5,
            stamp: Stamp { wall_ns: 600, monotonic_ns: 600 },
            ops: vec![Op::Apply {
                event: Event::LifecycleSignal {
                    origin: "kalshi".to_owned(),
                    target: lx.clone(),
                    kind: LifecycleKind::Halted,
                    detail: "halt".to_owned(),
                    effective_at: None,
                },
                sequenced: true,
                sending_wall_ns: None,
            }],
        });
        assert_eq!(breaches.try_recv().expect("halt breach").client_order_id, "ord-halt");
        assert_eq!(guards.check_semantic_pre_send(&guard_life, 650), Err("semantic_guard_listing_not_open"));
        lane.apply(&Transition {
            cut: 6,
            stamp: Stamp { wall_ns: 700, monotonic_ns: 700 },
            ops: vec![Op::Apply {
                event: Event::LifecycleSignal {
                    origin: "kalshi".to_owned(),
                    target: lx.clone(),
                    kind: LifecycleKind::Resumed,
                    detail: String::new(),
                    effective_at: None,
                },
                sequenced: true,
                sending_wall_ns: None,
            }],
        });
        assert!(guards.check_semantic_pre_send(&guard_life, 750).is_ok());

        // Determination breaches and stays breached even if a late Resumed signal arrives.
        guards.register_semantic("ord-det".to_owned(), "kalshi".to_owned(), "acct-1".to_owned(), guard_life.clone());
        lane.apply(&Transition {
            cut: 7,
            stamp: Stamp { wall_ns: 800, monotonic_ns: 800 },
            ops: vec![Op::Apply {
                event: Event::Determination {
                    listing: lx.clone(),
                    value: Q::one(),
                    unit: UnitSpec::of(
                        Dimension::Asset { asset: Asset::of(Scoped::of(b"asset", b"USD")) },
                        Denominator::One,
                        PosQ::one(),
                    ),
                    basis: None,
                    label: "yes".to_owned(),
                    preliminary: false,
                    stated_underlying: None,
                },
                sequenced: true,
                sending_wall_ns: None,
            }],
        });
        assert_eq!(breaches.try_recv().expect("determination breach").client_order_id, "ord-det");
        lane.apply(&Transition {
            cut: 8,
            stamp: Stamp { wall_ns: 900, monotonic_ns: 900 },
            ops: vec![Op::Apply {
                event: Event::LifecycleSignal {
                    origin: "kalshi".to_owned(),
                    target: lx,
                    kind: LifecycleKind::Resumed,
                    detail: String::new(),
                    effective_at: None,
                },
                sequenced: true,
                sending_wall_ns: None,
            }],
        });
        assert_eq!(
            guards.check_semantic_pre_send(&guard_life, 950),
            Err("semantic_guard_listing_not_open"),
            "determination must remain monotone after Resumed"
        );
    }

    #[test]
    fn authoritative_declarations_ignore_cold_partial_market_lane_polls_and_breach_on_edit() {
        use exact::name::Source;
        use exact::schema::{Param, ParamValue};

        let (lane, guards, breaches) = lane_with_guards();
        guards.use_authoritative_declarations();
        let lx = listing("KXAUTH");
        let decl_key = view::declaration_key(b'L', lx.id());
        let src_const = Source::of(Scoped::of(b"source", b"kalshi_rest"));

        let full_event = Event::ListingDeclared {
            listing: lx.clone(),
            constituting_source: src_const.clone(),
            params: vec![
                Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"title")),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(b"kalshi/text", b"rule-v1")),
                    },
                },
                Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"membership")),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(b"kalshi/group", b"ev-1")),
                    },
                },
            ],
            legs: Vec::new(),
        };
        let (_, full_digest) = full_event.semantic_guard_digest().expect("full digest");
        let partial_event = Event::ListingDeclared {
            listing: lx.clone(),
            constituting_source: src_const,
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"title")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"kalshi/text", b"rule-v1")),
                },
            }],
            legs: Vec::new(),
        };
        let (_, partial_digest) = partial_event.semantic_guard_digest().expect("partial digest");
        assert_ne!(full_digest, partial_digest);

        let guard = SemanticGuard {
            declarations: vec![(decl_key.clone(), full_digest)],
            open_listings: vec![name_key(lx.id())],
            sources: Vec::new(),
            valid_until_ns: None,
            sem_gens: Vec::new(),
        };
        guards.register_semantic(
            "ord-auth".to_owned(),
            "kalshi".to_owned(),
            "acct-1".to_owned(),
            guard.clone(),
        );

        // Cold MarketLane seeing a partial-subset poll must NOT overwrite live_decl or breach.
        lane.apply(&Transition {
            cut: 1,
            stamp: Stamp { wall_ns: 100, monotonic_ns: 100 },
            ops: vec![Op::Apply { event: partial_event, sequenced: true, sending_wall_ns: None }],
        });
        assert!(breaches.try_recv().is_err());
        assert_eq!(guards.check_semantic_pre_send(&guard, 150), Ok(()));

        // Authoritative push of the same merged digest keeps resting order live and pre-send ok.
        guards.observe_declarations(&[(decl_key.clone(), full_digest)], 1);
        assert!(breaches.try_recv().is_err());
        assert_eq!(guards.check_semantic_pre_send(&guard, 160), Ok(()));

        // Adversarial: authoritative push of a genuinely mutated digest immediately breaches and
        // fails pre-send closed.
        let mutated_digest = [0x99u8; 32];
        guards.observe_declarations(&[(decl_key, mutated_digest)], 2);
        let b = breaches.try_recv().expect("mutated authoritative digest must breach");
        assert_eq!((b.client_order_id.as_str(), b.cut), ("ord-auth", 2));
        assert_eq!(
            guards.check_semantic_pre_send(&guard, 200),
            Err("semantic_guard_declaration_changed")
        );
    }

    #[test]
    fn in_memory_semgens_fail_closed_when_unset_missing_or_mutated_and_breach_immediately() {
        let (guards, breaches) = GuardBook::new();
        let woken = Arc::new(AtomicUsize::new(0));
        let woken_cb = Arc::clone(&woken);
        guards.set_wake(Box::new(move || {
            woken_cb.fetch_add(1, Ordering::SeqCst);
        }));

        let k1 = 0x1111_2222_3333_4444u64;
        let k2 = 0x5555_6666_7777_8888u64;
        let d1 = 0xaaaa_bbbb_cccc_ddddu64;
        let d1_new = 0x9999_8888_7777_6666u64;
        let d2 = 0x1234_5678_9abc_def0u64;

        let guard_k1 = SemanticGuard {
            declarations: Vec::new(),
            open_listings: Vec::new(),
            sources: Vec::new(),
            valid_until_ns: None,
            sem_gens: vec![(k1, d1)],
        };

        // Adversarial 1: before `observe_semgens` has ever been called, pre-send MUST fail closed
        // (zero silent `Ok(())` bypass!) and `register_semantic` MUST immediately fire a breach.
        assert_eq!(
            guards.check_semantic_pre_send(&guard_k1, 100),
            Err("semantic_guard_semgen_changed")
        );
        guards.register_semantic(
            "ord-unset".to_owned(),
            "kalshi".to_owned(),
            "acct-1".to_owned(),
            guard_k1.clone(),
        );
        let b = breaches.try_recv().expect("unset semgen must breach immediately");
        assert_eq!(b.client_order_id, "ord-unset");
        assert_eq!(woken.load(Ordering::SeqCst), 1);

        // Positive: publishing matching `SemGen` table admits pre-send and registers cleanly.
        guards.observe_semgens(10, BTreeMap::from([(k1, d1)]));
        assert_eq!(guards.check_semantic_pre_send(&guard_k1, 100), Ok(()));
        guards.register_semantic(
            "ord-live".to_owned(),
            "kalshi".to_owned(),
            "acct-1".to_owned(),
            guard_k1.clone(),
        );
        assert!(breaches.try_recv().is_err());
        assert!(guards.has_semgen_guards());

        // Adversarial 2: unknown key fails closed while live key stays unaffected.
        let guard_missing = SemanticGuard {
            declarations: Vec::new(),
            open_listings: Vec::new(),
            sources: Vec::new(),
            valid_until_ns: None,
            sem_gens: vec![(k2, d2)],
        };
        assert_eq!(
            guards.check_semantic_pre_send(&guard_missing, 100),
            Err("semantic_guard_semgen_changed")
        );

        // Positive: adding an unrelated key `k2` while preserving `(k1, d1)` causes zero breach.
        guards.observe_semgens(11, BTreeMap::from([(k1, d1), (k2, d2)]));
        assert!(breaches.try_recv().is_err());
        assert_eq!(guards.check_semantic_pre_send(&guard_missing, 100), Ok(()));
        guards.register_semantic(
            "ord-k2".to_owned(),
            "kalshi".to_owned(),
            "acct-1".to_owned(),
            guard_missing.clone(),
        );
        assert!(breaches.try_recv().is_err());

        // Adversarial 3: mutating `k1` immediately breaches `ord-live` at cut 12 without breaching `ord-k2`.
        guards.observe_semgens(12, BTreeMap::from([(k1, d1_new), (k2, d2)]));
        let b = breaches.try_recv().expect("mutated semgen must breach");
        assert_eq!((b.client_order_id.as_str(), b.cut), ("ord-live", 12));
        assert!(breaches.try_recv().is_err(), "unrelated resting order ord-k2 must stay alive");
        assert_eq!(
            guards.check_semantic_pre_send(&guard_k1, 100),
            Err("semantic_guard_semgen_changed")
        );
        assert_eq!(guards.check_semantic_pre_send(&guard_missing, 100), Ok(()));

        // Adversarial 4: evicting `k2` from the authoritative table immediately breaches `ord-k2`
        // and fails pre-send closed.
        guards.observe_semgens(13, BTreeMap::from([(k1, d1_new)]));
        let b = breaches.try_recv().expect("evicted semgen key must breach");
        assert_eq!((b.client_order_id.as_str(), b.cut), ("ord-k2", 13));
        assert!(!guards.has_semgen_guards());
        assert_eq!(
            guards.check_semantic_pre_send(&guard_missing, 100),
            Err("semantic_guard_semgen_changed")
        );

        // Incremental O(|Δ|) `observe_semgen_delta`: upsert `k2`, preserve `k1`, mutate `k1`, remove `k2`.
        let guard_k1_new = SemanticGuard {
            declarations: Vec::new(),
            open_listings: Vec::new(),
            sources: Vec::new(),
            valid_until_ns: None,
            sem_gens: vec![(k1, d1_new)],
        };
        guards.observe_semgen_delta(14, &[(k2, d2)], &[]);
        assert_eq!(guards.check_semantic_pre_send(&guard_k1_new, 100), Ok(()));
        assert_eq!(guards.check_semantic_pre_send(&guard_missing, 100), Ok(()));
        guards.register_semantic(
            "ord-delta-k1".to_owned(),
            "kalshi".to_owned(),
            "acct-1".to_owned(),
            guard_k1_new.clone(),
        );
        guards.register_semantic(
            "ord-delta-k2".to_owned(),
            "kalshi".to_owned(),
            "acct-1".to_owned(),
            guard_missing.clone(),
        );
        // No-op upsert (same value) causes zero breach.
        guards.observe_semgen_delta(15, &[(k1, d1_new)], &[]);
        assert!(breaches.try_recv().is_err());
        // Mutating `k1` via delta breaches ONLY `ord-delta-k1`, leaving `ord-delta-k2` alive.
        guards.observe_semgen_delta(16, &[(k1, d1)], &[]);
        let b = breaches.try_recv().expect("delta upsert mutation must breach");
        assert_eq!((b.client_order_id.as_str(), b.cut), ("ord-delta-k1", 16));
        assert!(breaches.try_recv().is_err());
        assert_eq!(
            guards.check_semantic_pre_send(&guard_k1_new, 100),
            Err("semantic_guard_semgen_changed")
        );
        assert_eq!(guards.check_semantic_pre_send(&guard_missing, 100), Ok(()));
        // Removing `k2` via delta immediately breaches `ord-delta-k2` and fails pre-send closed.
        guards.observe_semgen_delta(17, &[], &[k2]);
        let b = breaches.try_recv().expect("delta removal must breach");
        assert_eq!((b.client_order_id.as_str(), b.cut), ("ord-delta-k2", 17));
        assert!(!guards.has_semgen_guards());
        assert_eq!(
            guards.check_semantic_pre_send(&guard_missing, 100),
            Err("semantic_guard_semgen_changed")
        );
    }
}
