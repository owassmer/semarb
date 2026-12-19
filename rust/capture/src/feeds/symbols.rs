//! Stable subscription ownership. A symbol's slot never moves while it has
//! any owner. Only the range containing a change needs another snapshot.
use super::{shard_of_symbol, WakeHandle, WsSlotAssignment};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{mpsc, Arc, Mutex, RwLock};

#[derive(Default)]
struct Catalog {
    slots: Vec<Option<String>>,
    free: BTreeSet<usize>,
    by_symbol: BTreeMap<String, usize>,
    references: BTreeMap<String, usize>,
    live: BTreeMap<String, Option<u64>>,
    expiry: BTreeSet<(u64, String)>,
    // One counter per range for each declared socket capacity, shared by
    // receivers of the same layout. Registering late still takes a full first read.
    ranges: BTreeMap<usize, Vec<Arc<AtomicU64>>>,
}

impl Catalog {
    fn changed(&self, index: usize) {
        for (&capacity, revisions) in &self.ranges {
            if let Some(revision) = revisions.get(index / capacity) {
                revision.fetch_add(1, Ordering::Release);
            }
        }
    }

    fn activate(&mut self, symbol: &str) -> bool {
        if self.by_symbol.contains_key(symbol) {
            return false;
        }
        let i = match self.free.pop_first() {
            Some(i) => i,
            None => {
                self.slots.push(None);
                self.slots.len() - 1
            }
        };
        self.slots[i] = Some(symbol.to_owned());
        self.by_symbol.insert(symbol.to_owned(), i);
        self.changed(i);
        true
    }

    fn retire_unowned(&mut self, symbol: &str) -> bool {
        if self.live.contains_key(symbol) || self.references.contains_key(symbol) {
            return false;
        }
        let Some(i) = self.by_symbol.remove(symbol) else {
            return false;
        };
        self.slots[i] = None;
        self.free.insert(i);
        self.changed(i);
        true
    }

    fn clear_live(&mut self, symbol: &str) {
        if let Some(Some(expiry)) = self.live.remove(symbol) {
            self.expiry.remove(&(expiry, symbol.to_owned()));
        }
    }

    fn members(&self, assignment: WsSlotAssignment) -> impl Iterator<Item = &String> {
        let (slice, shard) = match assignment {
            WsSlotAssignment::HashShard {
                shard_idx,
                shard_count,
            } => (self.slots.as_slice(), Some((shard_idx, shard_count))),
            WsSlotAssignment::RangeSlot { slot_idx, capacity } => {
                let first = match slot_idx.checked_mul(capacity) {
                    Some(i) => i.min(self.slots.len()),
                    None => self.slots.len(),
                };
                let end = first + capacity.min(self.slots.len() - first);
                (&self.slots[first..end], None)
            }
        };
        slice
            .iter()
            .flatten()
            .filter(move |s| shard.is_none_or(|(i, n)| shard_of_symbol(s, n) == i))
    }
}

pub(super) struct LifecycleTarget {
    pub channel: String,
    pub key: String,
    // A symbol-only announcement needs the market reply to identify its parent.
    pub follow: Option<String>,
    pub need: Need,
}

/// What a reply must state to discharge a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Need {
    /// The listing's declaration.
    Declaration,
    /// The underlying value the listing's determination rests on, which the live determination
    /// did not state.
    StatedUnderlying,
}

/// Each walk and each invitation owns its own references to the shared
/// subscription slots. A withdrawal only releases the issuing source.
#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum Owner {
    Walk(String),
    Invitation(String),
}

pub(crate) struct Demand {
    key: (String, String),
    symbols: Vec<String>,
    missing_listing: Option<String>,
}

/// Where custody's fold sends what RFQs ask of the sockets, with what acquisition has recorded:
/// an RFQ asks for its listing if neither restoration nor a new page supplied it.
pub(crate) struct DemandFeed {
    pub(crate) tx: mpsc::Sender<Option<Demand>>,
    pub(crate) recorded: Arc<Mutex<crate::Recorded>>,
}

impl DemandFeed {
    /// [`Demand::publish`] against custody's view, judged declared by what acquisition recorded.
    pub(crate) fn publish(&self, view: &view::View, transition: &view::Transition) -> Result<(), &'static str> {
        // A poisoned record says nothing is declared: the RFQ asks for its listing's declaration.
        Demand::publish(&self.tx, view, transition, |listing| match self.recorded.lock() {
            Ok(recorded) => recorded.holds_listing(listing),
            Err(_) => false,
        })
    }
}

impl Demand {
    /// Read the state after the entire receipt, including inherited terms and
    /// deletions inferred from the completion of a venue's open invitation walk.
    /// What each RFQ the transition states asks of the sockets: its legs' books, and whether
    /// its own listing is one no endpoint has declared (`declared` says which are).
    fn publish(
        tx: &mpsc::Sender<Option<Self>>,
        view: &view::View,
        transition: &view::Transition,
        declared: impl Fn(&exact::name::Agreement) -> bool,
    ) -> Result<(), &'static str> {
        for event in transition.events() {
            let view::Event::RfqSignal { origin, rfq_id, .. } = event else { continue };
            let key = (origin.clone(), rfq_id.clone());
            let mut symbols = Vec::new();
            let mut missing_listing = None;
            if let Some(open) = view.open_rfqs().get(&key) {
                if open.cut != transition.cut {
                    // A restatement only updated the walk's membership stamp.
                    continue;
                }
                if !declared(&open.listing) {
                    if let Ok(code) = std::str::from_utf8(open.listing.id().code()) {
                        if !code.is_empty() && !code.as_bytes().contains(&b',') {
                            missing_listing = Some(code.to_owned());
                        }
                    }
                }
                if open.details.legs.is_empty() {
                    if let Ok(code) = std::str::from_utf8(open.listing.id().code()) {
                        symbols.push(code.to_owned());
                    }
                } else {
                    for leg in &open.details.legs {
                        if leg.yes_settlement_value.is_none() {
                            if let Some(child) = &leg.listing {
                                if let Ok(code) = std::str::from_utf8(child.id().code()) {
                                    symbols.push(code.to_owned());
                                }
                            }
                        }
                    }
                }
            }
            tx.send(Some(Self { key, symbols, missing_listing })).map_err(|_| "RFQ discovery stopped")?;
        }
        Ok(())
    }

    /// Each message replaces one invitation in full. Coalesce queued changes
    /// before taking any subscription locks or waking a socket.
    pub(crate) fn run(
        rx: mpsc::Receiver<Option<Self>>,
        buses: BTreeMap<String, Arc<SymbolBus>>,
        stop: crate::StopSignal,
    ) {
        while !stop.is_stopped() {
            let Ok(Some(first)) = rx.recv() else { return };
            let mut latest = BTreeMap::new();
            for message in std::iter::once(Some(first)).chain(rx.try_iter()) {
                let Some(demand) = message else { return };
                latest.insert(demand.key, (demand.symbols, demand.missing_listing));
            }
            for ((origin, id), (symbols, missing_listing)) in latest {
                if let Some(bus) = buses.get(&origin) {
                    bus.set_rfq_declaration(&id, missing_listing.as_deref());
                    bus.set_owner(Owner::Invitation(id), symbols.into_iter().filter(|s| !s.is_empty()).collect());
                }
            }
        }
    }
}

/// Shared per-origin startup barrier: holds child market lookups and WebSocket streams until
/// the origin's leading prerequisite endpoints (fee schedules, series definitions, account fee
/// tiers) finish their first pass on cycle 0, so incoming books never arrive before governing
/// venue/account terms exist on the tape.
#[derive(Default)]
pub(crate) struct BootstrapGate {
    waiting: Mutex<bool>,
    ready: std::sync::Condvar,
}

impl BootstrapGate {
    pub(crate) fn arm(&self) {
        *self.waiting.lock().expect("bootstrap gate") = true;
    }

    pub(crate) fn release(&self) {
        let mut waiting = self.waiting.lock().expect("bootstrap gate");
        if *waiting {
            *waiting = false;
            self.ready.notify_all();
        }
    }

    pub(crate) fn wake(&self) {
        drop(self.waiting.lock().expect("bootstrap gate"));
        self.ready.notify_all();
    }

    pub(crate) fn wait(&self, stop: &crate::StopSignal) {
        let mut waiting = self.waiting.lock().expect("bootstrap gate");
        while *waiting && !stop.is_stopped() {
            waiting = self.ready.wait(waiting).expect("bootstrap gate wait");
        }
    }

    #[cfg(test)]
    pub(crate) fn is_waiting(&self) -> bool {
        *self.waiting.lock().expect("bootstrap gate")
    }
}

/// RAII release handle held by the origin's `live` REST lane until its leading prerequisite
/// pass completes (or the thread stops), guaranteeing sibling lanes can never deadlock.
pub(crate) struct BootstrapGuard {
    gate: Arc<BootstrapGate>,
}

impl Drop for BootstrapGuard {
    fn drop(&mut self) {
        self.gate.release();
    }
}

type BalanceKey = (String, String, (Vec<u8>, Vec<u8>));
type BalanceSnapshot = (
    Option<exact::num::Q>,
    Option<exact::num::Q>,
    Option<exact::num::Q>,
    Option<exact::num::Q>,
);
type PositionKey = (String, String, (Vec<u8>, Vec<u8>));

#[derive(Default)]
struct KeeperState {
    generation: u64,
    last_balances: BTreeMap<BalanceKey, BalanceSnapshot>,
    last_positions: BTreeMap<PositionKey, exact::num::Q>,
}

/// Event-driven wakeup for an origin's ordered `keeper` REST lane (`rest/balances` ->
/// `rest/positions` -> `rest/activities`): fires immediately when any WS fill, cash posting,
/// balance change, or position change arrives so post-fill conservation reconciles in milliseconds
/// instead of waiting a full `poll_interval_secs` sleep.
#[derive(Default)]
struct KeeperWake {
    state: Mutex<KeeperState>,
    ready: std::sync::Condvar,
}

impl KeeperWake {
    fn wake(&self) {
        let mut st = self.state.lock().expect("keeper wake");
        st.generation = st.generation.checked_add(1).expect("keeper wake generation overflow");
        self.ready.notify_all();
    }

    fn notify_stop(&self) {
        drop(self.state.lock().expect("keeper wake"));
        self.ready.notify_all();
    }

    fn generation(&self) -> u64 {
        self.state.lock().expect("keeper wake").generation
    }

    fn observe_balance(
        &self,
        origin: &str,
        account: &str,
        asset: &exact::name::Asset,
        snapshot: BalanceSnapshot,
    ) {
        let key = (origin.to_owned(), account.to_owned(), view::scoped_key(asset.id()));
        let mut st = self.state.lock().expect("keeper wake");
        if st.last_balances.get(&key) != Some(&snapshot) {
            st.last_balances.insert(key, snapshot);
            st.generation = st.generation.checked_add(1).expect("keeper wake generation overflow");
            self.ready.notify_all();
        }
    }

    fn observe_position(
        &self,
        origin: &str,
        account: &str,
        listing: &exact::name::Agreement,
        qty: &exact::num::Q,
    ) {
        let key = (origin.to_owned(), account.to_owned(), view::scoped_key(listing.id()));
        let mut st = self.state.lock().expect("keeper wake");
        if st.last_positions.get(&key) != Some(qty) {
            st.last_positions.insert(key, qty.clone());
            st.generation = st.generation.checked_add(1).expect("keeper wake generation overflow");
            self.ready.notify_all();
        }
    }

    fn wait(&self, stop: &crate::StopSignal, observed: &mut u64, timeout: std::time::Duration) -> bool {
        let Some(deadline) = std::time::Instant::now().checked_add(timeout) else {
            return false;
        };
        let mut st = self.state.lock().expect("keeper wake");
        while st.generation == *observed && !stop.is_stopped() {
            let Some(left) = deadline.checked_duration_since(std::time::Instant::now()) else {
                break;
            };
            if left.is_zero() {
                break;
            }
            let (next, res) = self.ready.wait_timeout(st, left).expect("keeper wake wait");
            st = next;
            if res.timed_out() {
                break;
            }
        }
        let woken = st.generation != *observed && !stop.is_stopped();
        *observed = st.generation;
        woken
    }
}

#[derive(Default)]
pub struct SymbolBus {
    /// Streams that subscribe a different coordinate of the same REST pages
    /// own independent symbol sets, wakeups and slot assignments.
    projections: BTreeMap<usize, Arc<SymbolBus>>,
    bootstrap: Arc<BootstrapGate>,
    keeper: Arc<KeeperWake>,
    catalog: RwLock<Catalog>,
    lookups: BTreeMap<String, view::terms::LifecycleQuery>,
    linked: Vec<view::RestEndpointSpec>,
    pages: Mutex<super::PageKeys>,
    page_ready: std::sync::Condvar,
    nominations: Mutex<BTreeMap<String, LifecycleTarget>>,
    nominated: std::sync::Condvar,
    /// Open RFQs awaiting a missing parent listing declaration (`rfq_id -> symbol`)
    /// and reference counts (`symbol -> open rfq count`), feeding declared
    /// `LifecycleQuery::Symbol` endpoints without creating unused book subscriptions.
    rfq_declaration_owners: Mutex<BTreeMap<String, String>>,
    rfq_declaration_counts: RwLock<BTreeMap<String, usize>>,
    // REST walks compare only with their own source. Never hold the catalog
    // while building or comparing a whole page sequence.
    sources: Mutex<BTreeMap<Owner, BTreeSet<String>>>,
    version: AtomicU64,
    wakes: Mutex<Vec<WakeHandle>>,
    // When each symbol expires, in seconds since the Unix epoch, where its source states it.
    ends: Mutex<BTreeMap<String, u64>>,
}

impl SymbolBus {
    pub fn new() -> Self {
        Self::default()
    }
    pub(crate) fn for_manifest(manifest: &view::FeedManifestSpec) -> Self {
        let lookups = manifest
            .rest_endpoints
            .iter()
            .filter_map(|ep| {
                let lookup = ep.key_query.as_ref()?.lifecycle.as_ref()?;
                Some((ep.channel.clone(), lookup.clone()))
            })
            .collect();
        let bootstrap = Arc::new(BootstrapGate::default());
        let keeper = Arc::new(KeeperWake::default());
        let projections = manifest.ws_streams.iter().enumerate()
            .filter(|(_, stream)| stream.symbol_source.is_some())
            .map(|(index, _)| {
                (
                    index,
                    Arc::new(Self {
                        bootstrap: Arc::clone(&bootstrap),
                        keeper: Arc::clone(&keeper),
                        ..Self::default()
                    }),
                )
            })
            .collect();
        Self {
            projections,
            bootstrap,
            keeper,
            lookups,
            linked: manifest.rest_endpoints.iter().filter(|ep| super::linked(ep)).cloned().collect(),
            ..Self::default()
        }
    }

    pub(crate) fn arm_bootstrap(&self) {
        self.bootstrap.arm();
    }

    pub(crate) fn bootstrap_guard(&self) -> BootstrapGuard {
        BootstrapGuard {
            gate: Arc::clone(&self.bootstrap),
        }
    }

    pub(crate) fn wait_bootstrap(&self, stop: &crate::StopSignal) {
        self.bootstrap.wait(stop);
    }

    #[cfg(test)]
    pub(crate) fn bootstrap_waiting(&self) -> bool {
        self.bootstrap.is_waiting()
    }

    pub(crate) fn linked_endpoints(&self) -> &[view::RestEndpointSpec] {
        &self.linked
    }

    pub(super) fn wake_keeper(&self) {
        self.keeper.wake();
    }

    pub(super) fn keeper_generation(&self) -> u64 {
        self.keeper.generation()
    }

    pub(super) fn observe_ws_balance(
        &self,
        origin: &str,
        account: &str,
        asset: &exact::name::Asset,
        snapshot: BalanceSnapshot,
    ) {
        self.keeper.observe_balance(origin, account, asset, snapshot);
    }

    pub(super) fn observe_ws_position(
        &self,
        origin: &str,
        account: &str,
        listing: &exact::name::Agreement,
        qty: &exact::num::Q,
    ) {
        self.keeper.observe_position(origin, account, listing, qty);
    }

    pub(super) fn wait_keeper(
        &self,
        stop: &crate::StopSignal,
        observed: &mut u64,
        timeout: std::time::Duration,
    ) -> bool {
        self.keeper.wait(stop, observed, timeout)
    }

    /// Synchronize notification with the empty check before each wait. A stop
    /// between the check and the condvar wait must not leave a worker behind.
    pub(crate) fn wake_on_stop(self: &Arc<Self>, stop: &crate::StopSignal) {
        let weak = Arc::downgrade(self);
        stop.on_stop(move || {
            if let Some(bus) = weak.upgrade() {
                drop(bus.pages.lock().expect("linked requests"));
                bus.page_ready.notify_all();
                drop(bus.nominations.lock().expect("lifecycle requests"));
                bus.nominated.notify_all();
                bus.bootstrap.wake();
                bus.keeper.notify_stop();
            }
        });
    }

    /// A parent page can arrive on any REST lane. Extract its keys outside
    /// the lock and union them with requests received during the last fetch.
    pub(super) fn observe_page(&self, channel: &str, page: &serde_json::Value, cycle: u64) {
        let mut batch = super::PageKeys::default();
        batch.observe(&self.linked, channel, page, cycle);
        if batch.0.is_empty() {
            return;
        }
        let mut pending = self.pages.lock().expect("linked requests");
        for (index, mut keys) in batch.0 {
            pending.0.entry(index).or_default().append(&mut keys);
        }
        self.page_ready.notify_one();
    }

    pub(super) fn take_pages(&self, stop: &crate::StopSignal) -> super::PageKeys {
        let mut pending = self.pages.lock().expect("linked requests");
        while pending.0.is_empty() && !stop.is_stopped() {
            pending = self.page_ready.wait(pending).expect("linked request wait");
        }
        std::mem::take(&mut *pending)
    }

    pub(crate) fn for_stream(self: &Arc<Self>, index: usize) -> Arc<Self> {
        match self.projections.get(&index) {
            Some(bus) => Arc::clone(bus),
            None => Arc::clone(self),
        }
    }

    pub(super) fn walks<'a>(
        &'a self, manifest: &'a view::FeedManifestSpec, endpoint: &'a view::RestEndpointSpec,
    ) -> Vec<SymbolWalk<'a>> {
        let primary = endpoint.extract_symbols.iter().map(|spec| (self, spec));
        let projected = self.projections.iter().filter_map(|(index, bus)| {
            let (channels, spec) = manifest.ws_streams[*index].symbol_source.as_ref()?;
            channels.contains(&endpoint.channel).then_some((bus.as_ref(), spec))
        });
        primary.chain(projected).map(|(bus, spec)| SymbolWalk {
            bus, spec, seen: BTreeSet::new(),
        }).collect()
    }

    pub(super) fn parent_target(
        &self,
        channel: &str,
        params: &[exact::schema::Param],
    ) -> Option<LifecycleTarget> {
        let view::terms::LifecycleQuery::Parent { field, .. } = self.lookups.get(channel)? else {
            return None;
        };
        let key = params.iter().find_map(|param| {
            if param.quantity.id().code() != field.as_bytes() {
                return None;
            }
            let exact::schema::ParamValue::Agreement { agreement } = &param.value else {
                return None;
            };
            let Ok(key) = std::str::from_utf8(agreement.id().code()) else {
                return None;
            };
            (!key.is_empty() && !key.as_bytes().contains(&b',')).then_some(key)
        })?;
        Some(LifecycleTarget {
            channel: channel.to_owned(),
            key: key.to_owned(),
            follow: None,
            need: Need::Declaration,
        })
    }

    pub(super) fn matches_target(
        &self,
        target: &LifecycleTarget,
        child: &str,
        params: &[exact::schema::Param],
    ) -> bool {
        match self.lookups.get(&target.channel) {
            Some(view::terms::LifecycleQuery::Symbol { .. }) => target.key == child,
            Some(view::terms::LifecycleQuery::Parent { .. }) => self
                .parent_target(&target.channel, params)
                .is_some_and(|parent| parent.key == target.key),
            None => false,
        }
    }

    pub(super) fn nominate(&self, payload: &[u8], symbol: &str, params: &[exact::schema::Param]) {
        if self.lookups.is_empty() || symbol.is_empty() || symbol.as_bytes().contains(&b',') {
            return;
        }
        use view::terms::LifecycleQuery;
        let frame = if self
            .lookups
            .values()
            .any(|q| matches!(q, LifecycleQuery::Parent { .. }))
        {
            let Ok(frame) = serde_json::from_slice::<serde_json::Value>(payload) else {
                return;
            };
            frame
        } else {
            serde_json::Value::Null
        };
        let parent = self.lookups.iter().find_map(|(channel, query)| {
            matches!(query, LifecycleQuery::Parent { message, .. }
                if frame["type"].as_str() == Some(message.as_str()))
            .then_some(channel)
        });
        let target = parent
            .and_then(|channel| self.parent_target(channel, params))
            .or_else(|| {
                self.lookups.iter().find_map(|(channel, query)| {
                    matches!(query, LifecycleQuery::Symbol { .. }).then(|| LifecycleTarget {
                        channel: channel.clone(),
                        key: symbol.to_owned(),
                        follow: parent.cloned(),
                        need: Need::Declaration,
                    })
                })
            });
        if let Some(target) = target {
            self.nominations
                .lock()
                .expect("lifecycle requests")
                .insert(symbol.to_owned(), target);
            self.nominated.notify_one();
        }
    }

    /// A live determination that states no underlying value: ask the venue's declared symbol
    /// lookup for the listing, whose reply states the value the determination rests on. It is
    /// asked whether or not the listing is still live, since a determination ends its book.
    pub(super) fn nominate_stated(&self, symbol: &str) {
        if symbol.is_empty() || symbol.as_bytes().contains(&b',') {
            return;
        }
        let target = self.lookups.iter().find_map(|(channel, query)| {
            matches!(query, view::terms::LifecycleQuery::Symbol { .. }).then(|| LifecycleTarget {
                channel: channel.clone(),
                key: symbol.to_owned(),
                follow: None,
                need: Need::StatedUnderlying,
            })
        });
        if let Some(target) = target {
            self.nominations
                .lock()
                .expect("lifecycle requests")
                .insert(symbol.to_owned(), target);
            self.nominated.notify_one();
        }
    }

    /// Nominate a missing RFQ parent listing into the venue's declared symbol lookup
    /// endpoint (`LifecycleQuery::Symbol`) while open invitations reference it,
    /// without adding unnecessary orderbook subscriptions on the parent combo ticker.
    pub(super) fn set_rfq_declaration(&self, rfq_id: &str, missing_symbol: Option<&str>) {
        let mut owners = self.rfq_declaration_owners.lock().expect("rfq declaration owners");
        let previous = owners.get(rfq_id).cloned();
        if previous.as_deref() == missing_symbol {
            return;
        }
        let mut counts = self.rfq_declaration_counts.write().expect("rfq declaration counts");
        if let Some(old) = previous {
            owners.remove(rfq_id);
            if let Some(count) = counts.get_mut(&old) {
                if *count <= 1 {
                    counts.remove(&old);
                } else {
                    *count -= 1;
                }
            }
        }
        let Some(symbol) = missing_symbol.filter(|s| !s.is_empty() && !s.as_bytes().contains(&b',')) else {
            return;
        };
        owners.insert(rfq_id.to_owned(), symbol.to_owned());
        let entry = counts.entry(symbol.to_owned()).or_insert(0);
        *entry += 1;
        let first_holder = *entry == 1;
        drop(counts);
        drop(owners);
        if !first_holder {
            return;
        }
        let target = self.lookups.iter().find_map(|(channel, query)| {
            matches!(query, view::terms::LifecycleQuery::Symbol { .. }).then(|| LifecycleTarget {
                channel: channel.clone(),
                key: symbol.to_owned(),
                follow: None,
                need: Need::Declaration,
            })
        });
        if let Some(target) = target {
            self.nominations
                .lock()
                .expect("lifecycle requests")
                .insert(symbol.to_owned(), target);
            self.nominated.notify_one();
        }
    }

    pub(super) fn wait_for_nominations(
        &self,
        stop: &crate::StopSignal,
        retry: std::time::Duration,
    ) {
        let deadline = std::time::Instant::now() + retry;
        let mut queue = self.nominations.lock().expect("lifecycle requests");
        while queue.is_empty() && !stop.is_stopped() {
            let Some(left) = deadline.checked_duration_since(std::time::Instant::now()) else {
                break;
            };
            (queue, _) = self
                .nominated
                .wait_timeout(queue, left)
                .expect("lifecycle wait");
        }
    }

    // Move nominations to the poller. A correction received during a
    // request stays in the bus for the next pass, even on successful reply.
    pub(super) fn take_nominations(&self, pending: &mut BTreeMap<String, LifecycleTarget>) {
        pending.append(&mut self.nominations.lock().expect("lifecycle requests"));
        let catalog = self.catalog.read().expect("catalog");
        let rfq_counts = self.rfq_declaration_counts.read().expect("rfq declaration counts");
        pending.retain(|symbol, target| {
            if target.need == Need::StatedUnderlying || rfq_counts.contains_key(symbol) {
                return true;
            }
            let unlisted_only = matches!(
                self.lookups.get(&target.channel),
                Some(view::terms::LifecycleQuery::Symbol {
                    unlisted_only: true
                })
            );
            catalog.live.contains_key(symbol)
                && !(unlisted_only && catalog.references.contains_key(symbol))
        });
    }

    pub fn version(&self) -> u64 {
        self.version.load(Ordering::Acquire)
    }
    pub fn len(&self) -> usize {
        self.catalog.read().expect("catalog").by_symbol.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub(super) fn span(&self) -> usize {
        self.catalog.read().expect("catalog").slots.len()
    }
    pub fn register_wake(&self, wake: WakeHandle) {
        self.wakes.lock().expect("wakes").push(wake);
    }

    pub(super) fn revision(&self, capacity: usize, slot: usize) -> Arc<AtomicU64> {
        assert!(capacity > 0);
        let mut c = self.catalog.write().expect("catalog");
        let ranges = c.ranges.entry(capacity).or_default();
        if ranges.len() <= slot {
            ranges.resize_with(slot + 1, || Arc::new(AtomicU64::new(0)));
        }
        Arc::clone(&ranges[slot])
    }

    fn update(&self, apply: impl FnOnce(&mut Catalog) -> bool) {
        let mut c = self.catalog.write().expect("catalog");
        if apply(&mut c) {
            self.version.fetch_add(1, Ordering::Release);
            drop(c);
            for h in self.wakes.lock().expect("wakes").iter() {
                let _ = h.wake();
            }
        }
    }

    /// Even a partial walk supplies positive observations. It cannot withdraw
    /// another source's observations or establish absence before its own EOF.
    pub(super) fn publish_page(&self, source: &str, page: &[String]) {
        let mut sources = self.sources.lock().expect("source sets");
        let held = sources.entry(Owner::Walk(source.to_owned())).or_default();
        let added: Vec<_> = page
            .iter()
            .filter(|s| !s.is_empty() && held.insert((*s).clone()))
            .collect();
        if added.is_empty() {
            return;
        }
        self.update(|c| {
            let mut changed = false;
            for s in added {
                *c.references.entry(s.clone()).or_default() += 1;
                changed |= c.activate(s);
            }
            changed
        });
    }

    pub fn publish_merge(&self, partial: &[String]) {
        self.publish_page("default", partial);
    }
    pub fn publish_complete(&self, complete: &[String]) {
        self.publish_source_complete("default", complete);
    }

    pub fn publish_source_complete(&self, source: &str, complete: &[String]) {
        let next: BTreeSet<_> = complete.iter().filter(|s| !s.is_empty()).cloned().collect();
        self.replace(source, next);
    }

    pub(super) fn replace(&self, source: &str, next: BTreeSet<String>) {
        self.set_owner(Owner::Walk(source.to_owned()), next);
    }

    fn set_owner(&self, owner: Owner, next: BTreeSet<String>) {
        let mut sources = self.sources.lock().expect("source sets");
        if next.is_empty() {
            if let Some(held) = sources.remove(&owner) {
                self.update(|c| c.replace_symbols(&held, &next));
            }
            return;
        }
        let held = sources.entry(owner).or_default();
        if held != &next {
            self.update(|c| c.replace_symbols(held, &next));
            *held = next;
        }
    }
}

impl Catalog {
    fn replace_symbols(&mut self, held: &BTreeSet<String>, next: &BTreeSet<String>) -> bool {
        let mut changed = false;
        for symbol in held.difference(next) {
            let count = self.references.get_mut(symbol).expect("source owns symbol");
            *count -= 1;
            if *count == 0 {
                self.references.remove(symbol);
                changed |= self.retire_unowned(symbol);
            }
        }
        for symbol in next.difference(held) {
            *self.references.entry(symbol.clone()).or_default() += 1;
            changed |= self.activate(symbol);
        }
        changed
    }
}

impl SymbolBus {
    pub fn publish_live_declared_with_expiry(&self, symbol: &str, close: Option<u64>) {
        if symbol.is_empty() {
            return;
        }
        self.update(|c| {
            if let Some(old) = c.live.get(symbol) {
                if close.is_none() || close == *old {
                    return false;
                }
            }
            c.clear_live(symbol);
            c.live.insert(symbol.to_owned(), close);
            if let Some(end) = close {
                c.expiry.insert((end, symbol.to_owned()));
            }
            c.activate(symbol)
        });
    }
    pub fn publish_live_declared(&self, symbol: &str) {
        self.publish_live_declared_with_expiry(symbol, None);
    }
    pub fn retire_live_declared(&self, symbol: &str) {
        self.update(|c| {
            c.clear_live(symbol);
            c.retire_unowned(symbol)
        });
    }
    pub fn prune_expired_live_declared(&self, now_secs: u64) -> usize {
        let mut retired = 0;
        self.update(|c| {
            while c.expiry.first().is_some_and(|(at, _)| *at < now_secs) {
                let (_, s) = c.expiry.pop_first().expect("expired symbol");
                c.live.remove(&s);
                retired += usize::from(c.retire_unowned(&s));
            }
            retired != 0
        });
        retired
    }

    /// Record when symbols expire, as their source states it.
    pub fn note_ends(&self, stated: &[(String, u64)]) {
        if stated.is_empty() {
            return;
        }
        let mut ends = self.ends.lock().expect("symbol ends");
        for (symbol, end) in stated {
            ends.insert(symbol.clone(), *end);
        }
    }

    /// Of `symbols`, those whose stated expiry is no later than `horizon_secs`, and the earliest
    /// stated expiry among the others: the next one to come inside a horizon that moves with
    /// the clock. A symbol whose expiry no source states is left out.
    pub fn ending_by(&self, symbols: BTreeSet<String>, horizon_secs: u64) -> (BTreeSet<String>, Option<u64>) {
        let ends = self.ends.lock().expect("symbol ends");
        let mut inside = BTreeSet::new();
        let mut next: Option<u64> = None;
        for symbol in symbols {
            match ends.get(&symbol) {
                Some(end) if *end <= horizon_secs => {
                    inside.insert(symbol);
                }
                Some(end) => {
                    if next.is_none_or(|earliest| *end < earliest) {
                        next = Some(*end);
                    }
                }
                None => {}
            }
        }
        (inside, next)
    }

    pub(super) fn snapshot(
        &self,
        assignment: WsSlotAssignment,
        revision: &AtomicU64,
    ) -> (BTreeSet<String>, u64) {
        let c = self.catalog.read().expect("catalog");
        (
            c.members(assignment).cloned().collect(),
            revision.load(Ordering::Acquire),
        )
    }
    pub fn snapshot_for(&self, assignment: WsSlotAssignment) -> BTreeSet<String> {
        self.snapshot(assignment, &self.version).0
    }
    pub fn has_any_for(&self, assignment: WsSlotAssignment) -> bool {
        self.catalog
            .read()
            .expect("catalog")
            .members(assignment)
            .next()
            .is_some()
    }
    pub(super) fn global_snapshot(&self, assignment: WsSlotAssignment) -> (BTreeSet<String>, u64) {
        self.snapshot(assignment, &self.version)
    }
}

/// One walk owns exactly the observations of its own source. Pages add
/// symbols immediately. Only a complete walk can withdraw them.
pub(super) struct SymbolWalk<'a> {
    pub(super) bus: &'a SymbolBus,
    spec: &'a view::SymbolExtractSpec,
    seen: BTreeSet<String>,
}

impl SymbolWalk<'_> {
    pub(super) fn page(&mut self, source: &str, value: &serde_json::Value) {
        let mut added = Vec::new();
        super::extract_symbols_from_page(self.spec, value, &mut added, &mut self.seen);
        self.bus.note_ends(&super::extract_ends_from_page(self.spec, value));
        self.bus.publish_page(source, &added);
    }

    pub(super) fn complete(self, source: &str) {
        self.bus.replace(source, self.seen);
    }
}

#[cfg(test)]
mod tests {
    use super::{mpsc, Arc, BTreeMap, BTreeSet, Demand, SymbolBus, WsSlotAssignment};
    use view::{Event, Folded, Op, RfqAction, Stamp, Transition};

    fn deliver(bus: &Arc<SymbolBus>, state: &mut Folded, events: &[Event]) {
        let (send, receive) = mpsc::channel();
        for event in events {
            let cut = state.view.cut_u64();
            let transition = Transition {
                cut,
                stamp: Stamp { wall_ns: cut, monotonic_ns: cut },
                ops: vec![Op::Apply { event: event.clone(), sequenced: false, sending_wall_ns: None }],
            };
            state.apply_transition(&transition);
            Demand::publish(&send, &state.view, &transition, |listing| state.view.listing(listing).is_some()).expect("queue");
        }
        drop(send);
        let buses = BTreeMap::from([("kalshi".to_owned(), Arc::clone(bus))]);
        Demand::run(receive, buses, crate::StopSignal::new());
    }

    #[test]
    fn stop_wakes_every_idle_acquisition_queue_and_late_registrations() {
        let bus = Arc::new(SymbolBus::new());
        let stop = crate::StopSignal::new();
        bus.wake_on_stop(&stop);
        let (send, receive) = mpsc::channel();
        let finish = send.clone();
        stop.on_stop(move || { let _ = finish.send(None); });
        let started = std::sync::Barrier::new(6);
        let until = std::time::Duration::from_secs(3600);
        std::thread::scope(|scope| {
            let demand = stop.clone();
            let ready = &started;
            scope.spawn(move || {
                ready.wait();
                Demand::run(receive, BTreeMap::new(), demand);
            });
            scope.spawn(|| {
                started.wait();
                assert!(bus.take_pages(&stop).0.is_empty());
            });
            scope.spawn(|| {
                started.wait();
                bus.wait_for_nominations(&stop, until);
            });
            scope.spawn(|| {
                let mut gen = bus.keeper_generation();
                started.wait();
                assert!(!bus.wait_keeper(&stop, &mut gen, until));
            });
            scope.spawn(|| {
                started.wait();
                stop.sleep_interruptible(until);
            });
            started.wait();
            stop.trigger("archive revoked");
            stop.trigger("second stop");
        });
        assert!(send.send(None).is_err());
        let (observed, late) = mpsc::channel();
        stop.on_stop(move || observed.send(()).unwrap());
        late.try_recv().unwrap();
        assert_eq!(stop.reason().as_deref(), Some("archive revoked"));
    }

    #[test]
    fn rfq_books_follow_open_terms_and_release_only_their_own_symbols() {
        let fixture: serde_json::Value = serde_json::from_str(include_str!(
            "../../../../rows/evidence/fixtures/kalshi/comm_rfq_created.json"
        )).expect("recorded invitation");
        let wire = serde_json::to_vec(&fixture["payload"]).expect("payload");
        let events = codec::declared().expect("declarations")
            .decode("kalshi", "ws/v2", "", 1, &wire).expect("decode invitation");
        let created = events.into_iter().find(|ev| matches!(ev, Event::RfqSignal { .. })).expect("RFQ");
        let keys: BTreeSet<_> = fixture["payload"]["msg"]["mve_selected_legs"]
            .as_array().expect("legs").iter()
            .filter(|leg| leg.get("yes_settlement_value_dollars").is_none())
            .map(|leg| leg["market_ticker"].as_str().expect("ticker").to_owned())
            .collect();
        let bus = Arc::new(SymbolBus::new());
        let all = WsSlotAssignment::HashShard { shard_idx: 0, shard_count: 1 };
        let mut state = Folded::default();
        deliver(&bus, &mut state, std::slice::from_ref(&created));
        assert_eq!(bus.snapshot_for(all), keys);

        let mut changed = created.clone();
        let Event::RfqSignal { details: Some(details), .. } = &mut changed else { panic!("missing terms") };
        let settled = details.legs.first_mut().expect("recorded child");
        settled.yes_settlement_value = Some(exact::num::Q::one());
        let fixed = settled.market_id.clone();
        let mut another = created.clone();
        let Event::RfqSignal { rfq_id, .. } = &mut another else { panic!("invitation") };
        rfq_id.push('2');
        deliver(&bus, &mut state, &[another.clone(), changed]);
        assert_eq!(bus.snapshot_for(all), keys);
        let Event::RfqSignal { action, .. } = &mut another else { panic!("invitation") };
        *action = RfqAction::Deleted;
        deliver(&bus, &mut state, &[another]);
        let mut remaining = keys.clone();
        assert!(remaining.remove(&fixed));
        assert_eq!(bus.snapshot_for(all), remaining);

        let retained = remaining.first().expect("unsettled child").clone();
        bus.publish_complete(std::slice::from_ref(&retained));
        let mut withdrawn = created.clone();
        let Event::RfqSignal { action, .. } = &mut withdrawn else { panic!("invitation") };
        *action = RfqAction::Deleted;
        deliver(&bus, &mut state, &[created, withdrawn]);
        assert_eq!(bus.snapshot_for(all), BTreeSet::from([retained]));
        bus.publish_complete(&[]);
        assert!(bus.is_empty());
        assert!(bus.sources.lock().expect("sources").is_empty());
    }

    #[test]
    fn rfq_nominates_missing_parent_listing_and_withdraws_when_closed() {
        let fixture: serde_json::Value = serde_json::from_str(include_str!(
            "../../../../rows/evidence/fixtures/kalshi/comm_rfq_created.json"
        ))
        .expect("recorded invitation");
        let wire = serde_json::to_vec(&fixture["payload"]).expect("payload");
        let events = codec::declared()
            .expect("declarations")
            .decode("kalshi", "ws/v2", "", 1, &wire)
            .expect("decode invitation");
        let created = events
            .into_iter()
            .find(|ev| matches!(ev, Event::RfqSignal { .. }))
            .expect("RFQ");
        let parent_ticker = fixture["payload"]["msg"]["market_ticker"]
            .as_str()
            .expect("market_ticker")
            .to_owned();
        let terms = codec::terms::decode_venue_terms(include_bytes!(
            "../../../../rows/sources/kalshi.json"
        ))
        .expect("kalshi venue terms");
        let manifest = terms
            .iter()
            .find_map(|event| {
                let view::Event::VenueTermDeclared(term) = event else {
                    return None;
                };
                let view::VenueTermRule::FeedManifest(manifest) = &term.rule else {
                    return None;
                };
                Some(manifest)
            })
            .expect("kalshi manifest");
        let bus = Arc::new(SymbolBus::for_manifest(manifest));
        let mut state = Folded::default();
        deliver(&bus, &mut state, std::slice::from_ref(&created));
        let mut nominated = BTreeMap::new();
        bus.take_nominations(&mut nominated);
        let target = nominated
            .get(&parent_ticker)
            .expect("missing RFQ parent nominated");
        assert_eq!(target.channel, "rest/markets");
        assert_eq!(target.key, parent_ticker);
        // Nominating parent declaration must not subscribe the combo parent as a WS book.
        let all = WsSlotAssignment::HashShard {
            shard_idx: 0,
            shard_count: 1,
        };
        assert!(!bus.snapshot_for(all).contains(&parent_ticker));
        // Closing the RFQ withdraws the declaration hold cleanly.
        let mut closed = created;
        let Event::RfqSignal { action, .. } = &mut closed else {
            panic!("invitation")
        };
        *action = RfqAction::Deleted;
        deliver(&bus, &mut state, &[closed]);
        bus.take_nominations(&mut nominated);
        assert!(!nominated.contains_key(&parent_ticker));
    }

    #[test]
    fn bootstrap_gate_holds_sibling_streams_until_guard_drops_or_stop_fires() {
        let bus = Arc::new(SymbolBus::new());
        assert!(!bus.bootstrap_waiting());
        bus.arm_bootstrap();
        assert!(bus.bootstrap_waiting());
        let guard = bus.bootstrap_guard();

        let waiter_bus = Arc::clone(&bus);
        let stop = crate::StopSignal::new();
        let waiter_stop = stop.clone();
        let released = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let released_flag = Arc::clone(&released);
        let handle = std::thread::spawn(move || {
            waiter_bus.wait_bootstrap(&waiter_stop);
            released_flag.store(true, std::sync::atomic::Ordering::Release);
        });

        // Must stay blocked while the prerequisite guard is held.
        std::thread::sleep(std::time::Duration::from_millis(20));
        assert!(!released.load(std::sync::atomic::Ordering::Acquire));

        // Dropping the RAII guard releases all waiters cleanly.
        drop(guard);
        handle.join().expect("waiter exits on guard drop");
        assert!(released.load(std::sync::atomic::Ordering::Acquire));
        assert!(!bus.bootstrap_waiting());

        // Adversarial: stopping while prerequisites are still held must wake waiters without deadlock.
        let stop2 = crate::StopSignal::new();
        let bus2 = Arc::new(SymbolBus::new());
        bus2.wake_on_stop(&stop2);
        bus2.arm_bootstrap();
        let _held = bus2.bootstrap_guard();
        let b2 = Arc::clone(&bus2);
        let s2 = stop2.clone();
        let h2 = std::thread::spawn(move || b2.wait_bootstrap(&s2));
        std::thread::sleep(std::time::Duration::from_millis(15));
        stop2.trigger("shutdown_during_bootstrap");
        h2.join().expect("waiter wakes on stop signal");
    }

    #[test]
    fn keeper_wake_triggers_on_balance_change_and_deduplicates_unchanged_snapshots() {
        let bus = Arc::new(SymbolBus::new());
        let stop = crate::StopSignal::new();
        let usd = exact::name::Asset::of(exact::name::Scoped::of(b"asset", b"USD"));
        let mut gen = bus.keeper_generation();
        let bal_a = Some(exact::num::Q::from_u64(131));
        let bal_b = Some(exact::num::Q::from_u64(120));

        // First WS balance wakes once and advances generation.
        bus.observe_ws_balance("venue-a", "acct-1", &usd, (bal_a.clone(), bal_a.clone(), None, None));
        assert!(bus.wait_keeper(&stop, &mut gen, std::time::Duration::from_millis(50)));

        // Identical periodic WS balance snapshot must NOT spuriously wake the keeper.
        bus.observe_ws_balance("venue-a", "acct-1", &usd, (bal_a.clone(), bal_a, None, None));
        assert!(!bus.wait_keeper(&stop, &mut gen, std::time::Duration::from_millis(15)));

        // Changed balance wakes the sleeping keeper immediately.
        let waiter_bus = Arc::clone(&bus);
        let waiter_stop = stop.clone();
        let h = std::thread::spawn(move || {
            let mut g = gen;
            waiter_bus.wait_keeper(&waiter_stop, &mut g, std::time::Duration::from_secs(5))
        });
        std::thread::sleep(std::time::Duration::from_millis(10));
        bus.observe_ws_balance("venue-a", "acct-1", &usd, (bal_b.clone(), bal_b, None, None));
        assert!(h.join().expect("waiter wakes on changed balance"));

        // Explicit WS fill wake also wakes the keeper immediately.
        let mut gen2 = bus.keeper_generation();
        bus.wake_keeper();
        assert!(bus.wait_keeper(&stop, &mut gen2, std::time::Duration::from_millis(50)));
    }
}
