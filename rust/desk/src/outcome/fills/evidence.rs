//! What the fill laws read of the market at one cut, as an owned snapshot a pricing worker holds
//! without the fold's View, BookIndex or Fills (`FillEvidence`), and the one interface both read
//! through (`Reads`): the live fold prices from its own state, the worker from the snapshot the
//! fold sealed, and [`super::price`] is the same function for both.
//!
//! The fold writes in drain order, uncoalesced; the snapshot is taken at a seal, stamped with that
//! cut. Per-origin sharded maps (`SHARDS` buckets) and connection-shared socket clocks keep sealing
//! strictly `O(|dirty_books| + |sockets|)` instead of cloning 188k keys and re-evaluating every
//! book's clock per cut. No `Arc` of `PricingSnapshot.{books, index, claims, drivers, ticks}` is
//! retained, preserving `Projector::ready()`.
use super::{
    activity::{
        resolve_quiet_unbroken_socket, Activity, BookWindow, SeriesKey, SocketWindow,
        TriggerSnapshot,
    },
    depth, resting, BookIndex, Count, FillIndex, FillLaws, Fills, Key, Kind, RoundTrips,
    Statistics,
};
use crate::outcome::{
    menu::{PricingSnapshot, Scoped},
    Leg,
};
use exact::num::Q;
use exact::schema::{BookLevel, Side};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use view::state::QuoteExercise;

// classified(measured_machine): power-of-two bucket count (~180 entries per bucket at 188k books) for O(|dirty|) copy-on-write sharding
const SHARDS: usize = 1024;

/// An authenticated quote contact: its origin, the exercises it permits, and the side it filled
/// and how much, where it filled.
pub(super) type Quote = (String, Vec<QuoteExercise>, Option<(Side, Q)>);
type Touch = (Option<Q>, Option<Q>);
type Ladder = Arc<[BookLevel]>;
type Exposure = (u64, u64);
type ColdRead = (Option<Exposure>, Option<Exposure>, Option<u64>);
type Shard = HashMap<Key, BookEntry>;
type OriginShards = Vec<Arc<Shard>>;
type WindowShard = HashMap<Key, BookWindow>;
type WindowShards = Vec<Arc<WindowShard>>;
type PrintEntry = (Option<u64>, resting::ListingPrints);
type PrintShard = HashMap<Key, PrintEntry>;
type PrintShards = Vec<Arc<PrintShard>>;
type SocketTable<T> = HashMap<String, HashMap<(u64, u64), T>>;

/// Immutable CoW-sharded boundary snapshot of [`Fills`], captured in `O(|dirty|)` (`< 1 ms`)
/// inside `DecisionGuard` so the background empirical worker unpauses immediately before
/// `folding.freeze()` (`projector_advance`), and materialized into [`FillEvidence`] off-lock.
#[derive(Clone)]
pub struct FillsSnapshot {
    activity_tracking: (u32, u64),
    flow_tracking: (u32, u64),
    prev_activity_tracking: Option<(u32, u64)>,
    prev_flow_tracking: Option<(u32, u64)>,
    dirty_activity: Vec<(String, Key)>,
    dirty_flow: Vec<(String, Key)>,
    activity_windows: HashMap<String, WindowShards>,
    flow_prints: HashMap<String, PrintShards>,
    sockets: Arc<SocketTable<SocketWindow>>,
    run_has_skipped: bool,
    triggers: Arc<TriggerSnapshot>,
    flow_clock: resting::FlowClock,
    kinds: Arc<BTreeMap<Kind, Count>>,
    unmeasured: u64,
    statistics: Arc<Statistics>,
}

fn shard_of(key: &Key) -> usize {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    key.hash(&mut hasher);
    usize::try_from(hasher.finish() & u64::try_from(SHARDS - 1).expect("SHARDS fits u64"))
        .expect("shard mask fits usize")
}

/// What the fill laws read of the market, whichever state states it.
pub(super) trait Reads {
    /// Every authenticated quote contact.
    fn quotes(&self) -> Arc<Vec<Quote>>;
    /// Whether the print flow tracks prints on this book.
    fn tracks(&self, origin: &str, listing: &Key) -> bool;
    /// The book's best bid and ask, as displayed.
    fn touch(&self, origin: &str, listing: &Key) -> Option<Touch>;
    /// Borrowed touch comparison avoiding `Q` clones on unchanged segment reuse.
    fn touch_eq(&self, origin: &str, listing: &Key, expected: &Option<Touch>) -> bool;
    /// What a cold IOC reads of the book at `now`, conditioned on any active jump on `streams`.
    fn cold(&self, origin: &str, listing: &Key, streams: &[SeriesKey], now: u64) -> depth::Read;
    /// Borrowed cold-key comparison avoiding `Arc`/`String`/`Key` clones on unchanged segment reuse.
    fn cold_matches(
        &self,
        origin: &str,
        listing: &Key,
        streams: &[SeriesKey],
        now: u64,
        priced: bool,
        prior: &depth::ColdKey,
    ) -> bool;
    /// Borrowed cold-IOC structure check + freshly computed grid floors for clock-decoupled
    /// template reuse: returns `Some(floors)` iff displayed ladders match `prior`, `None` when
    /// ladders moved and the template must rebuild.
    fn cold_floors_if_same_levels(
        &self,
        origin: &str,
        listing: &Key,
        streams: &[SeriesKey],
        now: u64,
        priced: bool,
        prior: &depth::ColdKey,
    ) -> Option<Option<(u64, u64, u64)>>;
    /// Fast displayed-ladder match check used when `rtt_ns(origin)` is `None` (so `floors_of`
    /// is guaranteed `None` without resolving streams or depletion clocks).
    fn cold_levels_match(&self, origin: &str, listing: &Key, prior: &depth::ColdKey) -> bool;
    /// Measured median round-trip latency for `origin` (used for sequential parent delay).
    fn rtt_ns(&self, origin: &str) -> Option<u64>;
    /// The print flow's contact rate for a resting leg at `at`.
    fn contact(&self, leg: &Leg, at: view::Stamp) -> Option<resting::Contact>;
}

/// The live fold's own state paired with a pricing snapshot.
pub(super) struct LiveReads<'a> {
    pub fills: &'a Fills,
    pub snapshot: &'a PricingSnapshot,
    pub books: &'a BookIndex,
    pub routes: &'a RoundTrips,
}

fn quotes_of(snapshot: &PricingSnapshot) -> Vec<Quote> {
    snapshot
        .quotes
        .iter()
        .map(|c| (c.origin.clone(), c.exercises.clone(), c.fill.clone()))
        .collect()
}

impl Reads for LiveReads<'_> {
    fn quotes(&self) -> Arc<Vec<Quote>> {
        Arc::new(quotes_of(self.snapshot))
    }
    fn tracks(&self, origin: &str, listing: &Key) -> bool {
        self.fills.flow.tracks(&(origin.to_owned(), listing.clone()))
    }
    fn touch(&self, origin: &str, listing: &Key) -> Option<Touch> {
        self.books.touch(&(origin.to_owned(), listing.clone())).cloned()
    }
    fn touch_eq(&self, origin: &str, listing: &Key, expected: &Option<Touch>) -> bool {
        self.books.touch(&(origin.to_owned(), listing.clone())) == expected.as_ref()
    }
    fn cold(&self, origin: &str, listing: &Key, streams: &[SeriesKey], now: u64) -> depth::Read {
        depth::Read::at(
            self.books,
            &self.fills.activity,
            self.routes,
            &(origin.to_owned(), listing.clone()),
            streams,
            now,
        )
    }
    fn cold_matches(
        &self,
        origin: &str,
        listing: &Key,
        streams: &[SeriesKey],
        now: u64,
        priced: bool,
        prior: &depth::ColdKey,
    ) -> bool {
        self.cold(origin, listing, streams, now).cold_key(priced) == *prior
    }
    fn cold_floors_if_same_levels(
        &self,
        origin: &str,
        listing: &Key,
        streams: &[SeriesKey],
        now: u64,
        priced: bool,
        prior: &depth::ColdKey,
    ) -> Option<Option<(u64, u64, u64)>> {
        let name = (origin.to_owned(), listing.clone());
        let levels = self.books.displayed(&name);
        if !prior.levels_match(levels) {
            return None;
        }
        let Some(rtt) = self.routes.measured(origin) else {
            return Some(None);
        };
        let (span, triggered, active_end) =
            self.fills.activity.span_and_triggered(&name, streams, self.books, now);
        let confirmed_ns = match (self.books.observed(&name), active_end) {
            (Some(obs), Some(end)) if obs >= end => Some(obs),
            (Some(_) | None, Some(end)) => Some(end),
            (obs, None) => obs,
        };
        Some(depth::floors_of(
            span,
            triggered,
            confirmed_ns,
            Some(rtt),
            now,
            priced,
        ))
    }
    fn cold_levels_match(&self, origin: &str, listing: &Key, prior: &depth::ColdKey) -> bool {
        let name = (origin.to_owned(), listing.clone());
        prior.levels_match(self.books.displayed(&name))
    }
    fn rtt_ns(&self, origin: &str) -> Option<u64> {
        self.routes.measured(origin)
    }
    fn contact(&self, leg: &Leg, at: view::Stamp) -> Option<resting::Contact> {
        self.fills.flow.contact(self.snapshot, leg, at)
    }
}

/// What one projected book states, beyond its clock: its touch, shared displayed ladders, and
/// whether those ladders come from a full book (for resting queue contact without duplicating L2).
struct BookEvidence {
    touch: Option<Touch>,
    levels: Option<(Ladder, Ladder)>,
    has_full_book: bool,
}

/// Per-book clock/activity state retained across cuts. Shared socket clocks (`sockets` and
/// `shared_observed`) are resolved at read time so socket ticks never rewrite unchanged books.
struct BookClock {
    continuity: Option<(u64, u64)>,
    shared: Option<(u64, u64)>,
    own_observed_ns: Option<u64>,
    window: Option<BookWindow>,
}

/// What the print flow reads of one listing that has seen at least one print: its print revision,
/// prints by resting side, and scheduled trading close. Full book levels are borrowed directly
/// from `BookEvidence::levels` when `has_full_book` holds (zero duplicate L2 `Vec<BookLevel>`).
struct PrintEvidence {
    version: Option<u64>,
    prints: resting::ListingPrints,
    close: resting::Close,
}

#[derive(Clone)]
struct BookEntry {
    book: Arc<BookEvidence>,
    clock: Arc<BookClock>,
    prints: Option<Arc<PrintEvidence>>,
}

/// The fill laws' inputs at one cut, owned: a pricing worker reads nothing else, and retains no
/// `Arc` from `PricingSnapshot.{books, index, claims, drivers, ticks}`.
#[derive(Clone, Default)]
pub struct FillEvidence {
    /// The cut it was sealed at.
    pub cut: u64,
    snapshot_id: (u64, u64, u64),
    activity_tracking: (u32, u64),
    flow_tracking: (u32, u64),
    entries: HashMap<String, OriginShards>,
    /// One live representative listing per sequenced `(origin, stream, epoch)` so connection clocks
    /// refresh in `O(|sockets|)` (~123 lookups) without scanning 188k books.
    socket_reps: Arc<SocketTable<Key>>,
    /// Per-connection latest observed monotonic timestamp for sequenced sockets (~123 entries).
    shared_observed: Arc<SocketTable<u64>>,
    /// Per-connection activity `(resumed, through)` windows (~123 entries).
    sockets: Arc<SocketTable<SocketWindow>>,
    run_has_skipped: bool,
    routes: RoundTrips,
    triggers: Arc<TriggerSnapshot>,
    flow: resting::FlowClock,
    kinds: Arc<BTreeMap<Kind, Count>>,
    pub unmeasured: u64,
    statistics: Arc<Statistics>,
    quotes: Arc<Vec<Quote>>,
}

fn empty_shards() -> OriginShards {
    (0..SHARDS).map(|_| Arc::new(HashMap::new())).collect()
}

fn empty_window_shards() -> WindowShards {
    (0..SHARDS).map(|_| Arc::new(HashMap::new())).collect()
}

fn empty_print_shards() -> PrintShards {
    (0..SHARDS).map(|_| Arc::new(HashMap::new())).collect()
}

fn build_entry_with(
    window: Option<BookWindow>,
    flow_info: Option<(Option<u64>, impl FnOnce() -> resting::ListingPrints)>,
    snapshot: &PricingSnapshot,
    name: &(String, Key),
    prev_entry: Option<&BookEntry>,
    book_dirty: bool,
    listing_dirty: bool,
) -> BookEntry {
    let books = &snapshot.index;
    let book = match prev_entry.filter(|_| !book_dirty) {
        Some(kept) => Arc::clone(&kept.book),
        None => Arc::new(BookEvidence {
            touch: books.touch(name).cloned(),
            levels: books.displayed(name).cloned(),
            has_full_book: books.has_full_book(name),
        }),
    };
    let shared = books.clocks.shared_clock(name);
    let clock = Arc::new(BookClock {
        continuity: books.clocks.continuity(name),
        shared,
        own_observed_ns: books.clocks.own_observed(name),
        window,
    });
    let prints = match flow_info {
        Some((print_version, load_prints)) => {
            let print_dirty = book_dirty || listing_dirty;
            let reused = prev_entry.and_then(|kept| {
                kept.prints
                    .as_ref()
                    .filter(|p| !print_dirty && p.version == print_version && print_version.is_some())
                    .map(Arc::clone)
            });
            Some(match reused {
                Some(kept) => kept,
                None => Arc::new(PrintEvidence {
                    version: print_version,
                    prints: load_prints(),
                    close: resting::close_of(snapshot, name),
                }),
            })
        }
        None => None,
    };
    BookEntry { book, clock, prints }
}

fn build_entry(
    activity: &Activity,
    flow: &resting::Flow,
    snapshot: &PricingSnapshot,
    name: &(String, Key),
    prev_entry: Option<&BookEntry>,
    book_dirty: bool,
    listing_dirty: bool,
) -> BookEntry {
    let flow_info = if flow.tracks(name) {
        Some((flow.version(name), || flow.prints_of(name)))
    } else {
        None
    };
    build_entry_with(
        activity.book_window_evidence(name),
        flow_info,
        snapshot,
        name,
        prev_entry,
        book_dirty,
        listing_dirty,
    )
}

fn refresh_shared_observed(
    mut live_reps: SocketTable<Key>,
    entries: &HashMap<String, OriginShards>,
    books: &BookIndex,
    fallback_member: impl Fn(&str, u64, u64) -> Option<(String, Key)>,
) -> (SocketTable<Key>, SocketTable<u64>) {
    let mut shared_observed: SocketTable<u64> = HashMap::with_capacity(live_reps.len());
    let origins: Vec<String> = live_reps.keys().cloned().collect();
    for origin in origins {
        let Some(by_sock) = live_reps.get_mut(origin.as_str()) else {
            continue;
        };
        let socks: Vec<(u64, u64)> = by_sock.keys().copied().collect();
        let mut obs_by_sock: HashMap<(u64, u64), u64> = HashMap::with_capacity(socks.len());
        for sock in socks {
            let rep = by_sock.get(&sock).expect("socket rep present");
            let rep_name = (origin.clone(), rep.clone());
            let valid_name = if books.clocks.shared_clock(&rep_name) == Some(sock) {
                Some(rep_name)
            } else {
                let replacement = fallback_member(origin.as_str(), sock.0, sock.1).or_else(|| {
                    entries.get(origin.as_str()).and_then(|shards| {
                        find_socket_rep_in_shards(origin.as_str(), shards, sock, books)
                            .map(|listing| (origin.clone(), listing))
                    })
                });
                if let Some(ref found) = replacement {
                    by_sock.insert(sock, found.1.clone());
                } else {
                    by_sock.remove(&sock);
                }
                replacement
            };
            if let Some(name) = valid_name {
                if let Some(obs) = books.observed(&name) {
                    obs_by_sock.insert(sock, obs);
                }
            }
        }
        if by_sock.is_empty() {
            live_reps.remove(origin.as_str());
        }
        if !obs_by_sock.is_empty() {
            shared_observed.insert(origin, obs_by_sock);
        }
    }
    (live_reps, shared_observed)
}

fn find_socket_rep_in_shards(
    origin: &str,
    shards: &OriginShards,
    sock: (u64, u64),
    books: &BookIndex,
) -> Option<Key> {
    for shard in shards {
        for (listing, entry) in shard.iter() {
            if entry.clock.shared == Some(sock) {
                let name = (origin.to_owned(), listing.clone());
                if books.clocks.shared_clock(&name) == Some(sock) {
                    return Some(listing.clone());
                }
            }
        }
    }
    None
}

impl Fills {
    /// The owned fill evidence at `snapshot.cut` for every projected book in `snapshot.index`:
    /// unchanged books keep `previous`'s sharded `Arc` buckets and `BookEvidence`/`PrintEvidence`
    /// allocations, while shared socket clocks refresh in `O(|sockets|)` (~123 connections).
    pub fn evidence(
        &self,
        previous: &FillEvidence,
        snapshot: &PricingSnapshot,
        routes: &RoundTrips,
    ) -> FillEvidence {
        let books = &snapshot.index;
        let triggers = Arc::new(self.activity.trigger_snapshot());
        let sockets = Arc::new(self.activity.socket_clocks());
        let activity_tracking = self.activity.tracking();
        let flow_tracking = self.flow.tracking();

        let continuous_snapshot = snapshot.snapshot_id.0 != 0
            && previous.snapshot_id.0 == snapshot.snapshot_id.0
            && previous.snapshot_id.1 == snapshot.snapshot_id.1
            && previous.snapshot_id.2.checked_add(1) == Some(snapshot.snapshot_id.2);

        let incremental = continuous_snapshot
            && self.activity.dirty_since(previous.activity_tracking.0, previous.activity_tracking.1).is_some()
            && self.flow.dirty_since(previous.flow_tracking.0, previous.flow_tracking.1).is_some();

        let (entries, socket_reps) = if incremental {
            let mut entries = previous.entries.clone();
            let mut socket_reps = (*previous.socket_reps).clone();
            let mut dirty: HashSet<(String, Key)> = HashSet::with_capacity(snapshot.changed.len());
            for name in snapshot.changed.keys() {
                dirty.insert(name.clone());
            }
            for listing in &snapshot.listings {
                for name in books.names_for_listing(listing) {
                    dirty.insert(name.clone());
                }
            }
            if let Some(act_dirty) = self
                .activity
                .dirty_since(previous.activity_tracking.0, previous.activity_tracking.1)
            {
                for name in act_dirty {
                    if books.cell(name).is_some()
                        || previous.entry(name.0.as_str(), &name.1).is_some()
                    {
                        dirty.insert(name.clone());
                    }
                }
            }
            if let Some(flow_dirty) = self
                .flow
                .dirty_since(previous.flow_tracking.0, previous.flow_tracking.1)
            {
                for name in flow_dirty {
                    if books.cell(name).is_some()
                        || previous.entry(name.0.as_str(), &name.1).is_some()
                    {
                        dirty.insert(name.clone());
                    }
                }
            }
            for name in &dirty {
                let idx = shard_of(&name.1);
                if books.cell(name).is_some() {
                    let prev_entry = previous.entry(name.0.as_str(), &name.1);
                    let book_dirty = snapshot.book_changed(name);
                    let listing_dirty = snapshot.listing_changed(&name.1);
                    let entry = build_entry(
                        &self.activity,
                        &self.flow,
                        snapshot,
                        name,
                        prev_entry,
                        book_dirty,
                        listing_dirty,
                    );
                    if let Some(sock) = entry.clock.shared {
                        socket_reps
                            .entry(name.0.clone())
                            .or_default()
                            .entry(sock)
                            .or_insert_with(|| name.1.clone());
                    }
                    let shards = match entries.get_mut(name.0.as_str()) {
                        Some(shards) => shards,
                        None => entries.entry(name.0.clone()).or_insert_with(empty_shards),
                    };
                    Arc::make_mut(&mut shards[idx]).insert(name.1.clone(), entry);
                } else if let Some(shards) = entries.get_mut(name.0.as_str()) {
                    if shards[idx].contains_key(&name.1) {
                        Arc::make_mut(&mut shards[idx]).remove(&name.1);
                    }
                }
            }
            (entries, socket_reps)
        } else {
            let mut raw_entries: HashMap<String, Vec<Shard>> =
                HashMap::with_capacity(previous.entries.len());
            let mut socket_reps: SocketTable<Key> = HashMap::new();
            for name in books.names() {
                let prev_entry = previous.entry(name.0.as_str(), &name.1);
                let book_dirty = snapshot.snapshot_id.0 == 0 || snapshot.book_changed(name);
                let listing_dirty = snapshot.snapshot_id.0 == 0 || snapshot.listing_changed(&name.1);
                let entry = build_entry(
                    &self.activity,
                    &self.flow,
                    snapshot,
                    name,
                    prev_entry,
                    book_dirty,
                    listing_dirty,
                );
                if let Some(sock) = entry.clock.shared {
                    socket_reps
                        .entry(name.0.clone())
                        .or_default()
                        .entry(sock)
                        .or_insert_with(|| name.1.clone());
                }
                let shards = match raw_entries.get_mut(name.0.as_str()) {
                    Some(shards) => shards,
                    None => raw_entries
                        .entry(name.0.clone())
                        .or_insert_with(|| (0..SHARDS).map(|_| HashMap::new()).collect()),
                };
                shards[shard_of(&name.1)].insert(name.1.clone(), entry);
            }
            let entries: HashMap<String, OriginShards> = raw_entries
                .into_iter()
                .map(|(origin, shards)| {
                    (origin, shards.into_iter().map(Arc::new).collect())
                })
                .collect();
            (entries, socket_reps)
        };

        let (live_reps, shared_observed) =
            refresh_shared_observed(socket_reps, &entries, books, |origin, stream, epoch| {
                self.activity.socket_member(origin, stream, epoch, books)
            });

        FillEvidence {
            cut: snapshot.cut,
            snapshot_id: snapshot.snapshot_id,
            activity_tracking,
            flow_tracking,
            entries,
            socket_reps: Arc::new(live_reps),
            shared_observed: Arc::new(shared_observed),
            sockets,
            run_has_skipped: self.activity.run_has_skipped(),
            routes: routes.clone(),
            triggers,
            flow: self.flow.clock(),
            kinds: Arc::clone(&self.kinds),
            unmeasured: self.unmeasured,
            statistics: Arc::clone(&self.statistics),
            quotes: Arc::new(quotes_of(snapshot)),
        }
    }

    /// Capture an owned CoW-sharded boundary snapshot of `self` in `O(|dirty|)` without deep-cloning
    /// the 200k+ book `Activity` and `Flow` trees inside `DecisionGuard`.
    pub fn boundary_snapshot(&self, previous: Option<&FillsSnapshot>) -> FillsSnapshot {
        let activity_tracking = self.activity.tracking();
        let flow_tracking = self.flow.tracking();
        let (activity_windows, prev_activity_tracking, dirty_activity) = match previous.and_then(|p| {
            self.activity
                .dirty_since(p.activity_tracking.0, p.activity_tracking.1)
                .map(|dirty| (p, dirty))
        }) {
            Some((prev, dirty_iter)) => {
                let mut windows = prev.activity_windows.clone();
                let mut dirty = Vec::new();
                for name in dirty_iter {
                    dirty.push(name.clone());
                    let idx = shard_of(&name.1);
                    match self.activity.book_window_evidence(name) {
                        Some(w) => {
                            let shards = match windows.get_mut(name.0.as_str()) {
                                Some(s) => s,
                                None => windows.entry(name.0.clone()).or_insert_with(empty_window_shards),
                            };
                            Arc::make_mut(&mut shards[idx]).insert(name.1.clone(), w);
                        }
                        None => {
                            if let Some(shards) = windows.get_mut(name.0.as_str()) {
                                if shards[idx].contains_key(&name.1) {
                                    Arc::make_mut(&mut shards[idx]).remove(&name.1);
                                }
                            }
                        }
                    }
                }
                (windows, Some(prev.activity_tracking), dirty)
            }
            None => {
                let mut raw: HashMap<String, Vec<WindowShard>> = HashMap::new();
                for name in self.activity.all_book_names() {
                    if let Some(w) = self.activity.book_window_evidence(&name) {
                        let shards = match raw.get_mut(name.0.as_str()) {
                            Some(s) => s,
                            None => raw
                                .entry(name.0.clone())
                                .or_insert_with(|| (0..SHARDS).map(|_| HashMap::new()).collect()),
                        };
                        shards[shard_of(&name.1)].insert(name.1, w);
                    }
                }
                let windows = raw
                    .into_iter()
                    .map(|(origin, shards)| (origin, shards.into_iter().map(Arc::new).collect()))
                    .collect();
                (windows, None, Vec::new())
            }
        };

        let (flow_prints, prev_flow_tracking, dirty_flow) = match previous.and_then(|p| {
            self.flow
                .dirty_since(p.flow_tracking.0, p.flow_tracking.1)
                .map(|dirty| (p, dirty))
        }) {
            Some((prev, dirty_iter)) => {
                let mut prints = prev.flow_prints.clone();
                let mut dirty = Vec::new();
                for name in dirty_iter {
                    dirty.push(name.clone());
                    let idx = shard_of(&name.1);
                    if self.flow.tracks(name) {
                        let shards = match prints.get_mut(name.0.as_str()) {
                            Some(s) => s,
                            None => prints.entry(name.0.clone()).or_insert_with(empty_print_shards),
                        };
                        Arc::make_mut(&mut shards[idx])
                            .insert(name.1.clone(), (self.flow.version(name), self.flow.prints_of(name)));
                    } else if let Some(shards) = prints.get_mut(name.0.as_str()) {
                        if shards[idx].contains_key(&name.1) {
                            Arc::make_mut(&mut shards[idx]).remove(&name.1);
                        }
                    }
                }
                (prints, Some(prev.flow_tracking), dirty)
            }
            None => {
                let mut raw: HashMap<String, Vec<PrintShard>> = HashMap::new();
                for name in self.flow.all_tracked_names() {
                    if self.flow.tracks(name) {
                        let shards = match raw.get_mut(name.0.as_str()) {
                            Some(s) => s,
                            None => raw
                                .entry(name.0.clone())
                                .or_insert_with(|| (0..SHARDS).map(|_| HashMap::new()).collect()),
                        };
                        shards[shard_of(&name.1)].insert(
                            name.1.clone(),
                            (self.flow.version(name), self.flow.prints_of(name)),
                        );
                    }
                }
                let prints = raw
                    .into_iter()
                    .map(|(origin, shards)| (origin, shards.into_iter().map(Arc::new).collect()))
                    .collect();
                (prints, None, Vec::new())
            }
        };

        FillsSnapshot {
            activity_tracking,
            flow_tracking,
            prev_activity_tracking,
            prev_flow_tracking,
            dirty_activity,
            dirty_flow,
            activity_windows,
            flow_prints,
            sockets: Arc::new(self.activity.socket_clocks()),
            run_has_skipped: self.activity.run_has_skipped(),
            triggers: Arc::new(self.activity.trigger_snapshot()),
            flow_clock: self.flow.clock(),
            kinds: Arc::clone(&self.kinds),
            unmeasured: self.unmeasured,
            statistics: Arc::clone(&self.statistics),
        }
    }
}

impl FillsSnapshot {
    fn window_of(&self, name: &(String, Key)) -> Option<BookWindow> {
        let shards = self.activity_windows.get(name.0.as_str())?;
        shards[shard_of(&name.1)].get(&name.1).cloned()
    }

    fn print_of(&self, name: &(String, Key)) -> Option<&PrintEntry> {
        let shards = self.flow_prints.get(name.0.as_str())?;
        shards[shard_of(&name.1)].get(&name.1)
    }

    fn build_entry(
        &self,
        snapshot: &PricingSnapshot,
        name: &(String, Key),
        prev_entry: Option<&BookEntry>,
        book_dirty: bool,
        listing_dirty: bool,
    ) -> BookEntry {
        let flow_info = self
            .print_of(name)
            .map(|(version, prints)| (*version, || prints.clone()));
        build_entry_with(
            self.window_of(name),
            flow_info,
            snapshot,
            name,
            prev_entry,
            book_dirty,
            listing_dirty,
        )
    }

    /// Materialize owned [`FillEvidence`] against `snapshot` strictly from this boundary snapshot
    /// (zero lock on the unpaused background empirical worker), bit-identical to [`Fills::evidence`].
    pub fn into_evidence(
        &self,
        previous: &FillEvidence,
        snapshot: &PricingSnapshot,
        routes: &RoundTrips,
    ) -> FillEvidence {
        let books = &snapshot.index;
        let continuous_snapshot = snapshot.snapshot_id.0 != 0
            && previous.snapshot_id.0 == snapshot.snapshot_id.0
            && previous.snapshot_id.1 == snapshot.snapshot_id.1
            && previous.snapshot_id.2.checked_add(1) == Some(snapshot.snapshot_id.2);
        let incremental = continuous_snapshot
            && self.prev_activity_tracking == Some(previous.activity_tracking)
            && self.prev_flow_tracking == Some(previous.flow_tracking);

        let (entries, socket_reps) = if incremental {
            let mut entries = previous.entries.clone();
            let mut socket_reps = (*previous.socket_reps).clone();
            let mut dirty: HashSet<(String, Key)> = HashSet::with_capacity(
                snapshot.changed.len() + self.dirty_activity.len() + self.dirty_flow.len(),
            );
            for name in snapshot.changed.keys() {
                dirty.insert(name.clone());
            }
            for listing in &snapshot.listings {
                for name in books.names_for_listing(listing) {
                    dirty.insert(name.clone());
                }
            }
            for name in &self.dirty_activity {
                if books.cell(name).is_some()
                    || previous.entry(name.0.as_str(), &name.1).is_some()
                {
                    dirty.insert(name.clone());
                }
            }
            for name in &self.dirty_flow {
                if books.cell(name).is_some()
                    || previous.entry(name.0.as_str(), &name.1).is_some()
                {
                    dirty.insert(name.clone());
                }
            }
            for name in &dirty {
                let idx = shard_of(&name.1);
                if books.cell(name).is_some() {
                    let prev_entry = previous.entry(name.0.as_str(), &name.1);
                    let book_dirty = snapshot.book_changed(name);
                    let listing_dirty = snapshot.listing_changed(&name.1);
                    let entry = self.build_entry(snapshot, name, prev_entry, book_dirty, listing_dirty);
                    if let Some(sock) = entry.clock.shared {
                        socket_reps
                            .entry(name.0.clone())
                            .or_default()
                            .entry(sock)
                            .or_insert_with(|| name.1.clone());
                    }
                    let shards = match entries.get_mut(name.0.as_str()) {
                        Some(shards) => shards,
                        None => entries.entry(name.0.clone()).or_insert_with(empty_shards),
                    };
                    Arc::make_mut(&mut shards[idx]).insert(name.1.clone(), entry);
                } else if let Some(shards) = entries.get_mut(name.0.as_str()) {
                    if shards[idx].contains_key(&name.1) {
                        Arc::make_mut(&mut shards[idx]).remove(&name.1);
                    }
                }
            }
            (entries, socket_reps)
        } else {
            let mut raw_entries: HashMap<String, Vec<Shard>> =
                HashMap::with_capacity(previous.entries.len());
            let mut socket_reps: SocketTable<Key> = HashMap::new();
            for name in books.names() {
                let prev_entry = previous.entry(name.0.as_str(), &name.1);
                let book_dirty = snapshot.snapshot_id.0 == 0 || snapshot.book_changed(name);
                let listing_dirty = snapshot.snapshot_id.0 == 0 || snapshot.listing_changed(&name.1);
                let entry = self.build_entry(snapshot, name, prev_entry, book_dirty, listing_dirty);
                if let Some(sock) = entry.clock.shared {
                    socket_reps
                        .entry(name.0.clone())
                        .or_default()
                        .entry(sock)
                        .or_insert_with(|| name.1.clone());
                }
                let shards = match raw_entries.get_mut(name.0.as_str()) {
                    Some(shards) => shards,
                    None => raw_entries
                        .entry(name.0.clone())
                        .or_insert_with(|| (0..SHARDS).map(|_| HashMap::new()).collect()),
                };
                shards[shard_of(&name.1)].insert(name.1.clone(), entry);
            }
            let entries: HashMap<String, OriginShards> = raw_entries
                .into_iter()
                .map(|(origin, shards)| (origin, shards.into_iter().map(Arc::new).collect()))
                .collect();
            (entries, socket_reps)
        };

        let (live_reps, shared_observed) =
            refresh_shared_observed(socket_reps, &entries, books, |_, _, _| None);

        FillEvidence {
            cut: snapshot.cut,
            snapshot_id: snapshot.snapshot_id,
            activity_tracking: self.activity_tracking,
            flow_tracking: self.flow_tracking,
            entries,
            socket_reps: Arc::new(live_reps),
            shared_observed: Arc::new(shared_observed),
            sockets: Arc::clone(&self.sockets),
            run_has_skipped: self.run_has_skipped,
            routes: routes.clone(),
            triggers: Arc::clone(&self.triggers),
            flow: self.flow_clock,
            kinds: Arc::clone(&self.kinds),
            unmeasured: self.unmeasured,
            statistics: Arc::clone(&self.statistics),
            quotes: Arc::new(quotes_of(snapshot)),
        }
    }
}

impl FillEvidence {
    fn entry(&self, origin: &str, listing: &Key) -> Option<&BookEntry> {
        let shards = self.entries.get(origin)?;
        shards[shard_of(listing)].get(listing)
    }

    fn observed_ns(&self, origin: &str, clock: &BookClock) -> Option<u64> {
        match clock.shared {
            Some(sock) => self.shared_observed.get(origin)?.get(&sock).copied(),
            None => clock.own_observed_ns,
        }
    }

    fn resolve_cold(
        &self,
        origin: &str,
        entry: &BookEntry,
        streams: &[SeriesKey],
        now: u64,
    ) -> ColdRead {
        let clock = &entry.clock;
        let observed_ns = self.observed_ns(origin, clock);
        if let Some(window) = &clock.window {
            let Some((span, active_bounds)) =
                window.resolve(origin, clock.continuity, &self.sockets)
            else {
                return (None, None, observed_ns);
            };
            let confirmed_ns = match observed_ns {
                Some(obs) if obs >= active_bounds.1 => Some(obs),
                Some(_) | None => Some(active_bounds.1),
            };
            let triggered = self.triggers.worst_triggered_raw(
                Some(active_bounds),
                &window.banked_windows,
                &window.cond_events,
                streams,
                now,
            );
            return (span, triggered, confirmed_ns);
        }
        if !self.run_has_skipped {
            return (None, None, observed_ns);
        }
        let socket = clock
            .continuity
            .and_then(|sock| self.sockets.get(origin)?.get(&sock).copied());
        let Some((span, active_bounds)) =
            resolve_quiet_unbroken_socket(clock.continuity, clock.own_observed_ns, socket)
        else {
            return (None, None, observed_ns);
        };
        let confirmed_ns = match observed_ns {
            Some(obs) if obs >= active_bounds.1 => Some(obs),
            Some(_) | None => Some(active_bounds.1),
        };
        let triggered = self.triggers.worst_triggered_raw(
            Some(active_bounds),
            &[],
            &[],
            streams,
            now,
        );
        (Some(span), triggered, confirmed_ns)
    }
}

impl Reads for FillEvidence {
    fn quotes(&self) -> Arc<Vec<Quote>> {
        Arc::clone(&self.quotes)
    }
    fn tracks(&self, origin: &str, listing: &Key) -> bool {
        self.entry(origin, listing)
            .and_then(|e| e.prints.as_ref())
            .is_some_and(|p| p.prints.any())
    }
    fn touch(&self, origin: &str, listing: &Key) -> Option<Touch> {
        self.entry(origin, listing)?.book.touch.clone()
    }
    fn touch_eq(&self, origin: &str, listing: &Key, expected: &Option<Touch>) -> bool {
        match self.entry(origin, listing) {
            Some(entry) => &entry.book.touch == expected,
            None => expected.is_none(),
        }
    }
    fn cold(&self, origin: &str, listing: &Key, streams: &[SeriesKey], now: u64) -> depth::Read {
        match self.entry(origin, listing) {
            Some(entry) => {
                let (span, triggered, observed_ns) = self.resolve_cold(origin, entry, streams, now);
                depth::Read::of(
                    entry.book.levels.clone(),
                    span,
                    triggered,
                    observed_ns,
                    self.routes.measured(origin),
                    now,
                )
            }
            None => depth::Read::of(None, None, None, None, None, now),
        }
    }
    fn cold_matches(
        &self,
        origin: &str,
        listing: &Key,
        streams: &[SeriesKey],
        now: u64,
        priced: bool,
        prior: &depth::ColdKey,
    ) -> bool {
        match self.entry(origin, listing) {
            Some(entry) => {
                if !prior.levels_match(entry.book.levels.as_ref()) {
                    return false;
                }
                let Some(rtt) = self.routes.measured(origin) else {
                    return prior.floors_match(None);
                };
                let (span, triggered, observed_ns) = self.resolve_cold(origin, entry, streams, now);
                let floors = depth::floors_of(
                    span,
                    triggered,
                    observed_ns,
                    Some(rtt),
                    now,
                    priced,
                );
                prior.floors_match(floors)
            }
            None => prior.matches(None, None),
        }
    }
    fn cold_floors_if_same_levels(
        &self,
        origin: &str,
        listing: &Key,
        streams: &[SeriesKey],
        now: u64,
        priced: bool,
        prior: &depth::ColdKey,
    ) -> Option<Option<(u64, u64, u64)>> {
        match self.entry(origin, listing) {
            Some(entry) => {
                if !prior.levels_match(entry.book.levels.as_ref()) {
                    return None;
                }
                let Some(rtt) = self.routes.measured(origin) else {
                    return Some(None);
                };
                let (span, triggered, observed_ns) = self.resolve_cold(origin, entry, streams, now);
                Some(depth::floors_of(
                    span,
                    triggered,
                    observed_ns,
                    Some(rtt),
                    now,
                    priced,
                ))
            }
            None => prior.levels_match(None).then_some(None),
        }
    }
    fn cold_levels_match(&self, origin: &str, listing: &Key, prior: &depth::ColdKey) -> bool {
        match self.entry(origin, listing) {
            Some(entry) => prior.levels_match(entry.book.levels.as_ref()),
            None => prior.levels_match(None),
        }
    }
    fn rtt_ns(&self, origin: &str) -> Option<u64> {
        self.routes.measured(origin)
    }
    fn contact(&self, leg: &Leg, at: view::Stamp) -> Option<resting::Contact> {
        let entry = self.entry(&leg.origin, &leg.listing)?;
        if !entry.book.has_full_book {
            return None;
        }
        let evidence = entry.prints.as_ref()?;
        let (bids, asks) = entry.book.levels.as_ref()?;
        resting::contact_of(&evidence.prints, bids, asks, &evidence.close, self.flow, leg, at)
    }
}

impl FillEvidence {
    pub fn kinds(&self) -> &Arc<BTreeMap<Kind, Count>> {
        &self.kinds
    }

    pub(crate) fn contact(&self, leg: &Leg, at: view::Stamp) -> Option<resting::Contact> {
        <Self as Reads>::contact(self, leg, at)
    }

    /// Every fill law the scope's menus admit, priced at `now_ns`: exactly what the fold's
    /// [`Fills::laws_indexed`] states at this cut.
    pub fn laws_indexed(
        &self,
        scoped: &Scoped,
        forecast: &crate::outcome::observation::ForecastDelta,
        index: &mut FillIndex,
        now_ns: u64,
    ) -> Result<(FillLaws, BTreeMap<String, u64>), String> {
        let incidence = forecast.incidence();
        let guards = forecast.guards();
        let priced_keys: HashSet<(&str, &Key)> = incidence
            .iter()
            .filter_map(|((o, k), output)| (!output.laws.is_empty()).then_some((o.as_str(), k)))
            .collect();
        let stream_keys: HashSet<(&str, &Key)> = guards
            .keys()
            .chain(incidence.keys())
            .map(|(o, k)| (o.as_str(), k))
            .collect();
        super::price(
            self,
            &self.statistics,
            scoped,
            index,
            |origin, listing| priced_keys.contains(&(origin, listing)),
            |origin, listing| {
                if stream_keys.contains(&(origin, listing)) {
                    forecast.streams_for(&(origin.to_owned(), listing.clone()))
                } else {
                    Vec::new()
                }
            },
            Some(now_ns),
        )
    }

    /// The laws for every leg, as the controls price them.
    #[cfg(test)]
    pub(super) fn price_all(
        &self,
        scoped: &Scoped,
        index: &mut FillIndex,
    ) -> Result<(FillLaws, BTreeMap<String, u64>), String> {
        super::price(self, &self.statistics, scoped, index, |_, _| true, |_, _| Vec::new(), None)
    }

    /// The laws for every leg with explicit series coupling, for trigger-conditioned controls.
    #[cfg(test)]
    pub(super) fn price_all_with_streams(
        &self,
        scoped: &Scoped,
        index: &mut FillIndex,
        streams: impl Fn(&(String, Key)) -> Vec<SeriesKey>,
    ) -> Result<(FillLaws, BTreeMap<String, u64>), String> {
        super::price(
            self,
            &self.statistics,
            scoped,
            index,
            |_, _| true,
            |origin, listing| streams(&(origin.to_owned(), listing.clone())),
            None,
        )
    }
}
