//! A depth index belongs to one receipt history. Each authoritative book
//! and every route governed by it form one indivisible capacity domain.
//! A snapshot owns its numbering, so an outstanding solve can still read
//! its original capacities after a replacement, retirement or rebind.
use super::*;

type BookKey = (String, Key);

use crate::market::pages::Pages;

#[derive(Clone, PartialEq, Eq)]
struct Boundary(exact::num::Int);
impl Ord for Boundary {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.0.compare(&other.0) {
            Cmp::Less => Ordering::Less,
            Cmp::Equal => Ordering::Equal,
            Cmp::Greater => Ordering::Greater,
        }
    }
}
impl PartialOrd for Boundary {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(PartialEq, Eq)]
struct Rule {
    term: VenueTermRecord,
    records: Vec<Mag>,
    active: bool,
    citations: Vec<Option<(bool, Mag, bool)>>,
}

fn mirror_rules(view: &View, at: &UtcInstant) -> BTreeMap<String, Vec<Rule>> {
    let mut rules = BTreeMap::<String, Vec<Rule>>::new();
    for term in view.all_structural_venue_terms() {
        if !matches!(term.rule, VenueTermRule::SharedBookMirror(_)) {
            continue;
        }
        let citations = term
            .provenance
            .iter()
            .map(|citation| {
                let lineage = view.source_lineage(&citation.version.source)?;
                let revision = lineage.active()?;
                Some((
                    lineage.has_conflict(),
                    revision.record.clone(),
                    revision.body.is_some(),
                ))
            })
            .collect();
        rules.entry(term.origin.clone()).or_default().push(Rule {
            term: term.clone(),
            records: view.venue_term_records(&term.origin, &term.id).to_vec(),
            active: crate::terms::is_term_active_at(term, at),
            citations,
        });
    }
    rules
}

/// One latest receipt per input identity. Reader cursors are independent,
/// so a failed or skipped valuation never drains another reader's interval.
#[derive(Default, Clone)]
pub(crate) struct DepthEvents {
    start: Option<u64>,
    latest: BTreeMap<Arc<Change>, u64>,
    by_cut: BTreeMap<u64, BTreeSet<Arc<Change>>>,
}

#[derive(Ord, PartialOrd, Eq, PartialEq)]
enum Change {
    Listing(Key),
    Agreement(Key),
    Lifecycle(Key),
    Source(Key),
    Account(String, String),
    Origin(String),
    Terms(String),
    Funding,
}

#[derive(Default, Debug, PartialEq, Eq)]
pub struct MenuChanges {
    pub listings: BTreeSet<Key>,
    pub agreements: BTreeSet<Key>,
    pub lifecycle: BTreeSet<Key>,
    pub sources: BTreeSet<Key>,
    pub accounts: BTreeSet<(String, String)>,
    pub origins: BTreeSet<String>,
    pub all_funding: bool,
}

impl View {
    fn changes_since(&self, first: u64) -> Option<impl Iterator<Item = &Change>> {
        let events = &self.depth_events;
        let start = match events.start {
            Some(cut) => cut,
            None => self.cut_u64(),
        };
        if first > self.cut_u64() || first < start {
            return None;
        }
        Some(events.by_cut.range(first..).flat_map(|(_, keys)| keys).map(AsRef::as_ref))
    }

    /// Borrow changed listing, parent and governing source identities without
    /// copying the complete menu delta into the funding projection.
    pub fn changed_declarations_since(&self, first: u64) -> Option<impl Iterator<Item = &Key>> {
        Some(self.changes_since(first)?.filter_map(|change| match change {
            Change::Listing(key) | Change::Agreement(key) | Change::Source(key) => Some(key),
            Change::Lifecycle(_) | Change::Account(..) | Change::Origin(_) | Change::Terms(_) | Change::Funding => None,
        }))
    }

    /// A tender or maintenance update can affect executable orders without
    /// changing the inherited clocks or conversion terms of a currency.
    pub fn changed_contract_origins_since(&self, first: u64) -> Option<impl Iterator<Item = &String>> {
        Some(self.changes_since(first)?.filter_map(|change| match change {
            Change::Terms(origin) => Some(origin),
            Change::Listing(_) | Change::Agreement(_) | Change::Source(_) | Change::Lifecycle(_)
            | Change::Account(..) | Change::Origin(_) | Change::Funding => None,
        }))
    }

    /// Inclusive receipt interval [first, cut). After restoration the
    /// retained state supports a full read; older deltas require rebase.
    pub fn menu_changes_since(&self, first: u64) -> Option<MenuChanges> {
        let mut changes = MenuChanges::default();
        for change in self.changes_since(first)? {
            match change {
                Change::Listing(key) => {
                    changes.listings.insert(key.clone());
                }
                Change::Agreement(key) => {
                    changes.agreements.insert(key.clone());
                }
                Change::Lifecycle(key) => {
                    changes.lifecycle.insert(key.clone());
                }
                Change::Source(key) => {
                    changes.sources.insert(key.clone());
                }
                Change::Account(origin, account) => {
                    changes.accounts.insert((origin.clone(), account.clone()));
                }
                Change::Origin(origin) | Change::Terms(origin) => {
                    changes.origins.insert(origin.clone());
                }
                Change::Funding => changes.all_funding = true,
            }
        }
        Some(changes)
    }
}

impl DepthEvents {
    pub(crate) fn begin(&mut self, cut: u64) {
        self.start.get_or_insert(cut);
    }

    fn record(&mut self, cut: u64, key: Change) {
        let key = Arc::new(key);
        if self.latest.get(&key).is_some_and(|at| *at >= cut) {
            return;
        }
        if let Some(old) = self.latest.insert(key.clone(), cut) {
            let keys = self.by_cut.get_mut(&old).expect("indexed receipt");
            keys.remove(&key);
            if keys.is_empty() {
                self.by_cut.remove(&old);
            }
        }
        self.by_cut.entry(cut).or_default().insert(key);
    }

    pub(crate) fn listing(&mut self, cut: u64, key: Key) {
        self.record(cut, Change::Listing(key));
    }

    pub(crate) fn lifecycle(&mut self, cut: u64, key: Key) {
        self.record(cut, Change::Lifecycle(key));
    }

    pub(crate) fn agreement(&mut self, cut: u64, key: Key) {
        self.record(cut, Change::Agreement(key));
    }

    pub(crate) fn source(&mut self, cut: u64, key: Key) {
        self.record(cut, Change::Source(key));
    }

    pub(crate) fn terms(&mut self, cut: u64, origin: String) {
        self.record(cut, Change::Terms(origin));
    }

    pub(crate) fn funding(&mut self, cut: u64) {
        self.record(cut, Change::Funding);
    }

    pub(crate) fn account(&mut self, cut: u64, origin: &str, account: &str) {
        self.record(cut, Change::Account(origin.to_owned(), account.to_owned()));
    }

    pub(crate) fn observe(&mut self, cut: u64, event: &crate::Event) {
        use crate::Event;
        let change = match event {
            Event::Determination {
                listing: target, ..
            }
            | Event::SettlementFinalized { listing: target } => {
                Change::Lifecycle(scoped_key(target.id()))
            }
            Event::AccountTerms {
                origin, account, ..
            }
            | Event::AccountLifecycle {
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
            | Event::BalanceAttested {
                origin, account, ..
            }
            | Event::PositionAttested {
                origin, account, ..
            }
            | Event::CashPosting {
                origin, account, ..
            }
            | Event::OrderState {
                origin, account, ..
            }
            | Event::Fill {
                origin, account, ..
            }
            | Event::OrderSubmitted {
                origin, account, ..
            }
            | Event::OrderDispatched {
                origin, account, ..
            } => Change::Account(origin.clone(), account.clone()),
            Event::Maintenance { origin, .. } | Event::RfqSignal { origin, .. } => {
                Change::Origin(origin.clone())
            }
            Event::WordStated { .. } | Event::ClockReading { .. } => Change::Funding,
            // Recorded conditionally in `View::apply` only when the statement actually changed
            // state, so unchanged periodic restatements never invalidate hundreds of thousands of
            // dependent book resolutions.
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::LifecycleSignal { .. }
            | Event::VenueTermDeclared(_)
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::OfficialRelease { .. }
            | Event::ForecastIssued { .. }
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::StreamTick { .. }
            | Event::TradePrint { .. } => return,
        };
        self.record(cut, change);
    }
}

/// One index per receipt history. All consumers see immutable snapshots.
/// IDs stay valid for unchanged domains. Superseded ranges are never reused.
#[derive(Default)]
pub struct DepthIndex {
    roster: Scope,
    extra: Scope,
    groups: BTreeMap<BookKey, BTreeSet<BookKey>>,
    authority: BTreeMap<BookKey, BookKey>,
    rules: BTreeMap<String, Vec<Rule>>,
    closes: BTreeMap<Boundary, BTreeSet<BookKey>>,
    scheduled: BTreeMap<BookKey, Boundary>,
    previous_end: Option<Boundary>,
    previous_start: Option<Boundary>,
    previous_cut: Option<u64>,
    targets: BTreeMap<BookKey, Vec<Key>>,
    readers: BTreeMap<Key, BTreeSet<BookKey>>,
    effective: BTreeMap<Boundary, BTreeSet<Key>>,
    next_base: u64,
    current: Arc<PortfolioInventory>,
    changed: BTreeSet<BookKey>,
}

struct Segment {
    constraints: Arc<()>,
    depth: LiquidityInventory,
    base: u64,
}

#[derive(Clone, Default)]
pub struct PortfolioInventory {
    segments: Pages<u64, Arc<Segment>>,
    native: Pages<BookKey, Arc<Segment>>,
    canonical: Pages<BookKey, Arc<Segment>>,
}

// Keep the compact clock dependencies alongside the result of native
// compilation. Resolving a contract expands a potentially long lineage.
struct Schedule {
    targets: Vec<Key>,
    close: Option<Boundary>,
}

impl Schedule {
    fn of(key: &BookKey, listing: Option<&Listing>) -> Self {
        let Some(row) = listing else {
            return Self { targets: vec![key.1.clone()], close: None };
        };
        let close = match row.scheduled_trading_close() {
            crate::ScheduledTradingClose::Declared(at) => Some(Boundary(at.ticks_ns().clone())),
            crate::ScheduledTradingClose::Conflicting(_) | crate::ScheduledTradingClose::Absent => None,
        };
        Self { targets: lifecycle_targets(row), close }
    }
}

impl LiquidityInventory {
    // One native ladder has unique prices in side order, so there is no
    // alias resolution, resource join or conflict sort. Number sell levels
    // by ascending price, then buy levels, as in the dense inventory.
    fn native(view: &View, market: &Market, at: &UtcInstant, origin: &str,
              listing: &Agreement, row: Option<Listing>, reach: Option<&OrderReach>) -> Self {
        let mut out = Self::default();
        if view.is_in_maintenance(origin) { return out }
        let Some(book) = market.book(origin, listing) else { return out };
        let Some(row) = row else { return out };
        if retired(view, origin, &row, at) { return out }
        let origin = origin.to_owned();
        let observation = BookObservation::of(&origin, listing, book);
        let records: Arc<[Mag]> = Arc::from(row.records);
        out.eligible_books.insert((origin.clone(), scoped_key(listing.id())), listing.clone());
        for (side, levels, mut left) in [
            (Side::Sell, &book.bids, reach.map(|r| r.sell.clone())),
            (Side::Buy, &book.asks, reach.map(|r| r.buy.clone())),
        ] {
            let mut prefix = Vec::new();
            for level in levels.iter() {
                if let Some(q) = &mut left {
                    if !q.is_positive() { break }
                    *q = q.sub(&level.qty);
                }
                prefix.push(level);
            }
            if side == Side::Sell { prefix.reverse(); }
            for level in prefix {
                let id = u64::try_from(out.routes.len()).expect("inventory fits u64") + 1;
                let key = NativeRouteKey { origin: origin.clone(), listing: listing.clone(), side, price: level.price };
                let resource_key = resource_key(&key);
                out.resources.push(ResourceCapacity { id, source: 1, observation: 1, capacity: level.qty.clone() });
                out.routes.push(RouteCapacity { id, resource_id: id, source: 1, observation: 1,
                    units: Q::one(), capacity: level.qty });
                out.resource_bindings.push(ResourceBinding { id, key: resource_key.clone(),
                    observation: observation.clone(), records: records.clone() });
                out.route_bindings.push(RouteBinding { id, key, resource_key, authoritative: observation.clone(),
                    native_observation: Some(observation.clone()), mirror: None, records: records.clone() });
            }
        }
        out
    }

    // A new observation must be published even when the executable
    // constraints have not moved. Compare every route and its authority,
    // preserving provenance, independent native evidence and alias topology.
    fn same_constraints(&self, other: &Self) -> bool {
        self.routes == other.routes && self.resources == other.resources
            && self.obligations == other.obligations && self.eligible_books == other.eligible_books
            && self.resource_bindings.len() == other.resource_bindings.len()
            && self.resource_bindings.iter().zip(&other.resource_bindings).all(|(a, b)|
                a.id == b.id && a.key == b.key && a.records == b.records)
            && self.route_bindings.len() == other.route_bindings.len()
            && self.route_bindings.iter().zip(&other.route_bindings).all(|(a, b)|
                a.id == b.id && a.key == b.key && a.resource_key == b.resource_key
                    && a.records == b.records && a.mirror == b.mirror
                    && a.native_observation.is_some() == b.native_observation.is_some())
    }
}

impl DepthIndex {
    /// Native ladders whose route ids may have changed since the last freeze.
    pub fn changed_books(&self) -> &BTreeSet<(String, Key)> {
        &self.changed
    }

    fn forget(&mut self, key: &BookKey) {
        if let Some(targets) = self.targets.remove(key) {
            for target in targets {
                let readers = self.readers.get_mut(&target).expect("registered target");
                readers.remove(key);
                if readers.is_empty() {
                    self.readers.remove(&target);
                }
            }
        }
        if let Some(old) = self.scheduled.remove(key) {
            if let Some(keys) = self.closes.get_mut(&old) {
                keys.remove(key);
                if keys.is_empty() {
                    self.closes.remove(&old);
                }
            }
        }
    }

    fn schedule(&mut self, view: &View, key: &BookKey, id: &Agreement) {
        self.install(view, key, Schedule::of(key, view.listing(id).as_ref()));
    }

    fn install(&mut self, view: &View, key: &BookKey, schedule: Schedule) {
        let Schedule { targets, close } = schedule;
        let same = self.targets.get(key) == Some(&targets) && self.scheduled.get(key) == close.as_ref();
        if !same {
            self.forget(key);
        }
        for target in &targets {
            if !same {
                self.readers.entry(target.clone()).or_default().insert(key.clone());
            }
            // A new event can add a future crossing without changing its
            // target. Always incorporate those boundaries on the dirty set.
            if let Some(events) = view.lifecycle_signals().get(target) {
                for at in events.iter().filter_map(|event| event.effective_at.as_ref()) {
                    self.effective.entry(Boundary(at.ticks_ns().clone()))
                        .or_default().insert(target.clone());
                }
            }
        }
        if !same {
            self.targets.insert(key.clone(), targets);
            if let Some(boundary) = close {
                self.scheduled.insert(key.clone(), boundary.clone());
                self.closes.entry(boundary).or_default().insert(key.clone());
            }
        }
    }

    fn advance(&mut self, view: &View, at: &UtcInstant, dirty: &mut BTreeSet<BookKey>) {
        if let Some(first) = self.previous_cut.replace(view.cut_u64()) {
            if let Some(changes) = view.menu_changes_since(first) {
                for origin in &changes.origins {
                    for scope in [&self.roster, &self.extra] {
                        if let Some(books) = scope.get(origin) {
                            dirty.extend(books.keys().map(|key| (origin.clone(), key.clone())));
                        }
                    }
                }
                for target in changes
                    .listings
                    .iter()
                    .chain(&changes.agreements)
                    .chain(&changes.lifecycle)
                {
                    if let Some(keys) = self.readers.get(target) {
                        dirty.extend(keys.iter().cloned());
                    }
                }
            } else {
                dirty.extend(self.targets.keys().cloned());
            }
        }
        let start = Boundary(at.ticks_ns().clone());
        if let Some(prev) = self.previous_start.replace(start.clone()) {
            use std::ops::Bound::{Excluded, Included};
            let (lo, hi) = if prev < start {
                (prev, start)
            } else {
                (start, prev)
            };
            for targets in self
                .effective
                .range((Excluded(lo), Included(hi)))
                .map(|(_, values)| values)
            {
                for target in targets {
                    if let Some(keys) = self.readers.get(target) {
                        dirty.extend(keys.iter().cloned());
                    }
                }
            }
        }
        let end = Boundary(at.ticks_ns().plus(at.precision().step_ns().as_mag()));
        if let Some(prev) = self.previous_end.replace(end.clone()) {
            let range = if prev < end { prev..end } else { end..prev };
            for keys in self.closes.range(range).map(|(_, keys)| keys) {
                dirty.extend(keys.iter().cloned());
            }
        }
    }

    /// First call supplies the full roster. Thereafter every changed listing
    /// supplies all current account reaches, or an empty vector on removal.
    /// The menu reports declaration and lifecycle changes even at equal size.
    pub fn snapshot(
        &mut self,
        view: &View,
        market: &Market,
        at: &UtcInstant,
        changed_slots: &BTreeSet<usize>,
        roster_delta: impl IntoIterator<Item = (String, Agreement, Vec<Option<OrderReach>>)>,
    ) -> Arc<PortfolioInventory> {
        let mut dirty = BTreeSet::new();
        for (origin, listing, reaches) in roster_delta {
            let key = scoped_key(listing.id());
            let books = self.roster.entry(origin.clone()).or_default();
            if reaches.is_empty() {
                if books.remove(&key).is_some() { dirty.insert((origin, key)); }
            } else {
                let mut reach = Some(OrderReach {
                    buy: Q::zero(),
                    sell: Q::zero(),
                });
                for amount in reaches {
                    accumulate(&mut reach, &amount);
                }
                let row = (listing, reach);
                if books.get(&key) != Some(&row) {
                    books.insert(key.clone(), row);
                    dirty.insert((origin, key));
                }
            }
        }
        for slot in changed_slots {
            let cell = market.cell(*slot).expect("slot belongs to this market");
            dirty.insert((cell.origin.clone(), scoped_key(cell.listing.id())));
        }
        let mut extra = LiquidityInventory::order_scope(view, []);
        for resting in view.resting_orders() {
            let key = scoped_key(resting.listing.id());
            if self
                .roster
                .get(&resting.key.0)
                .is_some_and(|books| books.contains_key(&key))
            {
                extra
                    .entry(resting.key.0)
                    .or_default()
                    .insert(key, (resting.listing, None));
            }
        }
        for (origin, books) in self.extra.iter().chain(&extra) {
            for key in books.keys() {
                if self.extra.get(origin).and_then(|b| b.get(key))
                    != extra.get(origin).and_then(|b| b.get(key))
                {
                    dirty.insert((origin.clone(), key.clone()));
                }
            }
        }
        self.extra = extra;
        let rules = mirror_rules(view, at);
        for origin in rules.keys().chain(self.rules.keys()) {
            if rules.get(origin) != self.rules.get(origin) {
                for scope in [&self.roster, &self.extra] {
                    if let Some(books) = scope.get(origin) {
                        dirty.extend(books.keys().map(|key| (origin.clone(), key.clone())));
                    }
                }
            }
        }
        self.rules = rules;
        self.advance(view, at, &mut dirty);
        self.rebuild(view, market, at, dirty);
        self.current.clone()
    }

    fn selected(&self, key: &BookKey) -> Option<&(Agreement, Option<OrderReach>)> {
        self.extra
            .get(&key.0)
            .and_then(|books| books.get(&key.1))
            .or_else(|| self.roster.get(&key.0)?.get(&key.1))
    }

    fn rebuild(&mut self, view: &View, market: &Market, at: &UtcInstant, dirty: BTreeSet<BookKey>) {
        let visited = dirty.len();
        self.changed.clear();
        let mut touched = BTreeSet::new();
        let mut retained = 0usize;
        for key in dirty {
            // A native quantity or price change cannot alter the authority
            // incidence. A new mirror rule or roster withdrawal can.
            if !self.rules.contains_key(&key.0) && self.authority.get(&key) == Some(&key)
                && self.selected(&key).is_some()
            {
                retained += 1;
                touched.insert(key);
                continue;
            }
            if self.groups.contains_key(&key) {
                touched.insert(key.clone());
            }
            if let Some(old) = self.authority.remove(&key) {
                self.groups
                    .get_mut(&old)
                    .expect("indexed native book")
                    .remove(&key);
                touched.insert(old);
                self.changed.insert(key.clone());
            }
            let Some((listing, _)) = self.selected(&key) else {
                if self.groups.contains_key(&key) {
                    let (registry, code) = &key.1;
                    let id = Agreement::of(exact::name::Scoped::of(registry, code));
                    self.schedule(view, &key, &id);
                } else {
                    self.forget(&key);
                }
                continue;
            };
            let alias = self
                .rules
                .contains_key(&key.0)
                .then(|| view.shared_book_mirror_binding(&key.0, listing, at));
            let authority = match alias {
                Some(Ok(Some(binding))) => binding.canonical_listing,
                _ => listing.clone(),
            };
            let group = (key.0.clone(), scoped_key(authority.id()));
            if group != key {
                self.schedule(view, &key, &listing.clone());
            }
            if self.rules.contains_key(&group.0) {
                self.schedule(view, &group, &authority);
            }
            self.authority.insert(key.clone(), group.clone());
            self.groups.entry(group.clone()).or_default().insert(key);
            touched.insert(group);
        }
        if touched.is_empty() {
            return;
        }
        for group in &touched {
            if self.groups[group].is_empty() && !self.authority.contains_key(group) {
                self.forget(group);
            }
        }
        let mirrors = self.rules.keys().map(String::as_str).collect();
        let mut prior = BTreeMap::new();
        let mut recomputed = 0;
        let mut unchanged = 0;
        for group in &touched {
            if let Some(old) = self.current.canonical.get(group) {
                prior.insert(group.clone(), old.clone());
                let base = old.base;
                let out = Arc::make_mut(&mut self.current);
                out.segments.remove(&base);
                out.canonical.remove(group);
            }
            self.changed.extend(self.groups[group].iter().cloned());
        }
        for key in &self.changed {
            Arc::make_mut(&mut self.current).native.remove(key);
        }
        // Each canonical book owns all of its aliases. Build only touched
        // groups independently. Assign IDs in the original sorted order.
        let mut jobs = Vec::with_capacity(touched.len());
        for group in touched {
            if self.groups[&group].is_empty() {
                self.groups.remove(&group);
            } else {
                jobs.push((group, LiquidityInventory::default(), None));
            }
        }
        let build = |group: &BookKey| {
            let keys = &self.groups[group];
            if keys.len() == 1 && keys.contains(group) && !self.rules.contains_key(&group.0) {
                let (listing, reach) = self.selected(group).expect("native roster");
                let row = view.listing(listing);
                let schedule = Schedule::of(group, row.as_ref());
                let depth = LiquidityInventory::native(view, market, at, &group.0, listing, row, reach.as_ref());
                (depth, Some(schedule))
            } else {
                let selected = keys.iter().map(|key|
                    (key.1.clone(), self.selected(key).expect("active route").clone())
                ).collect();
                let scope = Scope::from([(group.0.clone(), selected)]);
                (LiquidityInventory::compile(view, market, at, Some(&scope), &mirrors), None)
            }
        };
        let fill = |batch: &mut [(BookKey, LiquidityInventory, Option<Schedule>)]| {
            for (key, result, clock) in batch {
                (*result, *clock) = build(key);
            }
        };
        // classified(measured_machine): amortize scoped worker startup on a large book burst.
        let batch_minimum = 128usize;
        if jobs.len() <= batch_minimum {
            fill(&mut jobs);
        } else {
            let threads = match std::thread::available_parallelism() {
                Ok(count) => count.get(),
                Err(_) => 1,
            };
            let chunk = jobs.len().div_ceil(threads).max(batch_minimum);
            std::thread::scope(|scope| {
                for batch in jobs.chunks_mut(chunk) {
                    let work = &fill;
                    scope.spawn(move || work(batch));
                }
            });
        }
        let mut native_reads = 0usize;
        for (group, depth, schedule) in jobs {
            if let Some(schedule) = schedule {
                native_reads += 1;
                self.install(view, &group, schedule);
            }
            let keys = &self.groups[&group];
            recomputed += 1;
            let segment = if let Some(old) = prior.remove(&group).filter(|s| s.depth.same_constraints(&depth)) {
                unchanged += 1;
                for key in keys {
                    self.changed.remove(key);
                }
                if old.depth.route_bindings == depth.route_bindings
                    && old.depth.resource_bindings == depth.resource_bindings {
                    old
                } else {
                    // A changed observation is new evidence for the same
                    // feasible set. Do not alter an older snapshot's reads.
                    Arc::new(Segment { constraints: old.constraints.clone(), depth, base: old.base })
                }
            } else {
                let base = self.next_base;
                let width = depth.routes.len().max(depth.resources.len()).max(1);
                self.next_base = base
                    .checked_add(u64::try_from(width).expect("inventory fits u64"))
                    .expect("depth id space exhausted");
                Arc::new(Segment { constraints: Arc::new(()), depth, base })
            };
            let base = segment.base;
            let out = Arc::make_mut(&mut self.current);
            out.segments.insert(base, segment.clone());
            out.canonical.insert(group, segment.clone());
            for key in keys {
                out.native.insert(key.clone(), segment.clone());
            }
        }
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            eprintln!("depth_work cut={} books_visited={visited} books_invalidated={} groups_recomputed={recomputed} groups_unchanged={unchanged} authority_reused={retained} native_resolutions={native_reads}",
                view.cut_u64(), self.changed.len());
        }
    }
}

impl PortfolioInventory {
    #[cfg(test)]
    pub(super) fn shares_book(&self, other: &Self, key: &NativeRouteKey) -> bool {
        let id = (key.origin.clone(), scoped_key(key.listing.id()));
        Arc::ptr_eq(
            self.native.get(&id).unwrap(),
            other.native.get(&id).unwrap(),
        )
    }

    pub fn obligations(&self) -> impl Iterator<Item = &LiquidityObligation> {
        self.segments.values()
            .flat_map(|s| &s.depth.obligations)
    }

    pub fn reserved_uses(&self, view: &View) -> Result<Vec<RouteUse>, ReservationBindingError> {
        rebind(view, self, &[])
    }

    pub fn route_id(&self, key: &NativeRouteKey) -> Option<u64> {
        self.lookup(key).map(|(id, _)| id)
    }

    /// A retired segment leaves a gap above its predecessor. The floor
    /// lookup alone does not establish membership in the current inventory.
    fn segment_for_route(&self, id: u64) -> Option<&Arc<Segment>> {
        let segment = self.segments.floor(&id.checked_sub(1)?)?;
        segment.depth.route_capacity(id - segment.base)?;
        Some(segment)
    }

    /// Groups routes only within this snapshot. Across snapshots the
    /// immutable constraint set must survive, as checked by shares_route.
    pub fn route_segment(&self, id: u64) -> Option<u64> {
        self.segment_for_route(id).map(|segment| segment.base)
    }

    pub fn shares_route(&self, other: &Self, id: u64) -> bool {
        self.segment_for_route(id).is_some_and(|segment| {
            other.segments.floor(&(id - 1)).is_some_and(|next| Arc::ptr_eq(&segment.constraints, &next.constraints))
        })
    }

    pub fn route_capacity(&self, id: u64) -> Option<RouteCapacity> {
        let segment = self.segments.floor(&id.checked_sub(1)?)?;
        let mut route = segment.depth.route_capacity(id - segment.base)?.clone();
        route.id = id;
        route.resource_id += segment.base;
        route.source += segment.base;
        route.observation += segment.base;
        Some(route)
    }

    pub fn resource_capacity(&self, id: u64) -> Option<ResourceCapacity> {
        let segment = self.segments.floor(&id.checked_sub(1)?)?;
        let mut resource = segment.depth.resource_capacity(id - segment.base)?.clone();
        resource.id = id;
        resource.source += segment.base;
        resource.observation += segment.base;
        Some(resource)
    }
}

impl InventoryRead for PortfolioInventory {
    fn lookup(&self, key: &NativeRouteKey) -> Option<(u64, &RouteBinding)> {
        let segment = self
            .native
            .get(&(key.origin.clone(), scoped_key(key.listing.id())))?;
        let route = segment.depth.route(key)?;
        Some((route.id + segment.base, route))
    }

    fn has_resource(&self, key: &SharedResourceKey) -> bool {
        self.canonical
            .get(&(key.origin.clone(), scoped_key(key.canonical_listing.id())))
            .is_some_and(|segment| segment.depth.resource(key).is_some())
    }

    fn capacity(&self, id: u64) -> Option<RouteCapacity> {
        self.route_capacity(id)
    }

    fn shared_capacity(&self, id: u64) -> Option<ResourceCapacity> {
        self.resource_capacity(id)
    }
}

impl From<LiquidityInventory> for PortfolioInventory {
    fn from(depth: LiquidityInventory) -> Self {
        let mut out = Self::default();
        let segment = Arc::new(Segment { constraints: Arc::new(()), depth, base: 0 });
        for binding in &segment.depth.route_bindings {
            let key = &binding.key;
            out.native.insert(
                (key.origin.clone(), scoped_key(key.listing.id())),
                segment.clone(),
            );
        }
        for binding in &segment.depth.resource_bindings {
            let key = &binding.key;
            out.canonical.insert(
                (key.origin.clone(), scoped_key(key.canonical_listing.id())),
                segment.clone(),
            );
        }
        out.segments.insert(0, segment);
        out
    }
}
