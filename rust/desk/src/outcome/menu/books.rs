//! The market overlay and the ledger can both retire a book. Collect their
//! changes until the next economic cut, then read each affected cell once.
use super::{Arc, BTreeMap, BTreeSet, Key, OnceLock};
use view::{market::Cell, scoped_key, Market};

type Name = (String, Key);

/// Zero-copy view of one book's displayed bid/ask ladders backed directly by the immutable
/// `Arc<Cell>` already shared across `Projector` and `BookIndex`. Reads packed
/// `view::market::Ladder` directly without allocating `Arc<[BookLevel]>` or materializing
/// `Ladder::exact` across 210k+ books.
#[derive(Clone)]
pub(in crate::outcome) struct DisplayedLevels(Arc<Cell>);

impl DisplayedLevels {
    pub(in crate::outcome) fn ladders(
        &self,
    ) -> Option<(&view::market::Ladder, &view::market::Ladder)> {
        match (&self.0.book, &self.0.top) {
            (Some(book), _) => Some((&book.bids, &book.asks)),
            (None, Some(top)) => Some((&top.bids, &top.asks)),
            (None, None) => None,
        }
    }

    pub(in crate::outcome) fn touch(&self) -> (Option<Q>, Option<Q>) {
        match self.ladders() {
            Some((bids, asks)) => (bids.first().map(|l| l.price), asks.first().map(|l| l.price)),
            None => (None, None),
        }
    }

    pub(in crate::outcome) fn has_full_book(&self) -> bool {
        self.0.book.is_some()
    }

    #[cfg(test)]
    pub(in crate::outcome) fn from_wire(
        bids: Vec<exact::schema::BookLevel>,
        asks: Vec<exact::schema::BookLevel>,
    ) -> Self {
        let mut market = Market::default();
        let listing = exact::name::Agreement::of(exact::name::Scoped::of(b"test", b"book"));
        let event = view::Event::BookSnapshot {
            origin: "test".to_owned(),
            stream_id: 1,
            listing,
            extent: exact::schema::BookExtent::Full,
            bids,
            asks,
            sequence: None,
        };
        market.apply_delivery(
            1,
            view::Stamp {
                wall_ns: 1,
                monotonic_ns: 1,
            },
            &event,
            false,
            None,
            |_: &str| view::OriginState {
                epoch: 0,
                in_maintenance: false,
            },
        );
        Self(Arc::new(market.cells()[0].clone()))
    }
}

impl PartialEq for DisplayedLevels {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || self.ladders() == other.ladders()
    }
}

impl Eq for DisplayedLevels {}

#[derive(Clone)]
pub(super) struct IndexedBook {
    pub slot: usize,
    /// The book's cell as published: what its levels and touch are read from.
    pub cell: Arc<Cell>,
    full_ns: Option<u64>,
}

#[derive(Clone, Default)]
pub struct BookIndex {
    by_key: BTreeMap<Key, BTreeSet<usize>>,
    full: BTreeMap<(u64, usize), Key>,
    pub(super) books: BTreeMap<Name, IndexedBook>,
    slot_names: Vec<Option<Name>>,
    pub clocks: Arc<view::market::MarketClocks>,
}

impl BookIndex {
    pub fn at(view: &view::Folded) -> Self {
        let clocks = Arc::new(view::market::MarketClocks::at(&view.market, view.cut_u64()));
        Self::build(&view.market, clocks)
    }

    fn build(market: &Market, clocks: Arc<view::market::MarketClocks>) -> Self {
        let mut index = Self {
            books: BTreeMap::new(),
            slot_names: Vec::with_capacity(market.cells().len()),
            by_key: BTreeMap::new(),
            full: BTreeMap::new(),
            clocks,
        };
        for (slot, cell) in market.cells().iter().enumerate() {
            index.update(slot, &Arc::new(cell.clone()));
        }
        index
    }

    /// The clocks of the market read the index's books were frozen at.
    pub(super) fn set_clocks(&mut self, clocks: Arc<view::market::MarketClocks>) {
        self.clocks = clocks;
    }

    /// Withdraw a book, as a retired cell does.
    pub(super) fn remove(&mut self, slot: usize, name: &Name) {
        let Some(row) = self.books.remove(name) else { return };
        if let Some(entry) = self.slot_names.get_mut(slot) {
            *entry = None;
        }
        if let Some(old) = row.full_ns {
            self.full.remove(&(old, slot));
        }
        if let Some(slots) = self.by_key.get_mut(&name.1) {
            slots.remove(&slot);
            if slots.is_empty() {
                self.by_key.remove(&name.1);
            }
        }
    }

    pub(super) fn update(&mut self, slot: usize, cell: &Arc<Cell>) {
        let name = (cell.origin.clone(), scoped_key(cell.listing.id()));
        self.update_named(slot, &name, cell);
    }

    pub(super) fn update_named(&mut self, slot: usize, name: &Name, cell: &Arc<Cell>) {
        let full_ns = cell.book.as_ref().map(|book| book.updated_at.monotonic_ns);
        if cell.book.is_none() && cell.top.is_none() {
            self.remove(slot, name);
            return;
        }
        if let Some(current) = self.books.get_mut(name) {
            // Slot identity is stable within a market. A publication changes
            // the levels and their touch, not the listing's reverse incidence.
            debug_assert_eq!(current.slot, slot);
            if current.full_ns != full_ns {
                if let Some(old) = current.full_ns {
                    self.full.remove(&(old, slot));
                }
                if let Some(now) = full_ns {
                    self.full.insert((now, slot), name.1.clone());
                }
                current.full_ns = full_ns;
            }
            current.cell = Arc::clone(cell);
            return;
        }
        if let Some(now) = full_ns {
            self.full.insert((now, slot), name.1.clone());
        }
        self.by_key.entry(name.1.clone()).or_default().insert(slot);
        if slot >= self.slot_names.len() {
            self.slot_names.resize(slot + 1, None);
        }
        self.slot_names[slot] = Some(name.clone());
        self.books.insert(
            name.clone(),
            IndexedBook {
                slot,
                cell: Arc::clone(cell),
                full_ns,
            },
        );
    }

    /// Rewards require an active full book observed at or before `at`.
    /// Live continuous-socket books never expire on an arbitrary clock window;
    /// `MarketClocks` retires disconnected or closed books directly.
    pub(in crate::outcome) fn current_full(&self, at: u64) -> impl Iterator<Item = (&Key, usize)> {
        use std::ops::Bound::{Included, Unbounded};
        self.full
            .range((Unbounded, Included((at, usize::MAX))))
            .map(|((_, slot), key)| (key, *slot))
    }

    /// Full books whose monotonic timestamp is strictly greater than `at`, ordered by timestamp.
    pub(in crate::outcome) fn future_full(&self, at: u64) -> impl Iterator<Item = (u64, &Key)> {
        use std::ops::Bound::{Excluded, Unbounded};
        self.full
            .range((Excluded((at, usize::MAX)), Unbounded))
            .map(|((ns, _), key)| (*ns, key))
    }

    pub(in crate::outcome) fn slots(&self, listing: &Key) -> impl Iterator<Item = usize> + '_ {
        self.by_key.get(listing).into_iter().flatten().copied()
    }

    pub fn touch(&self, key: &Name) -> Option<(Option<Q>, Option<Q>)> {
        let entry = self.books.get(key)?;
        let cell = &entry.cell;
        let (bids, asks) = match (&cell.book, &cell.top) {
            (Some(book), _) => (&book.bids, &book.asks),
            (None, Some(top)) => (&top.bids, &top.asks),
            (None, None) => unreachable!("retired cell in frozen market"),
        };
        Some((
            bids.first().map(|level| level.price),
            asks.first().map(|level| level.price),
        ))
    }

    /// The same immutable depth the menu reads, including quantities
    /// behind the touch, shared directly from the frozen `Arc<Cell>` with zero cloning.
    pub(in crate::outcome) fn displayed(&self, key: &Name) -> Option<DisplayedLevels> {
        self.books
            .get(key)
            .map(|entry| DisplayedLevels(Arc::clone(&entry.cell)))
    }

    pub fn observed(&self, key: &Name) -> Option<u64> {
        self.clocks.observed(key)
    }

    /// The book's cell as published.
    pub fn cell(&self, key: &Name) -> Option<&Arc<Cell>> {
        self.books.get(key).map(|entry| &entry.cell)
    }

    /// Every projected book key in canonical order.
    pub(in crate::outcome) fn names(&self) -> impl Iterator<Item = &Name> + '_ {
        self.books.keys()
    }

    /// Every projected book matching `listing` (across all origins).
    pub fn names_for_listing<'a>(
        &'a self,
        listing: &Key,
    ) -> impl Iterator<Item = &'a Name> + 'a {
        self.by_key
            .get(listing)
            .into_iter()
            .flatten()
            .filter_map(|&slot| self.slot_names.get(slot).and_then(Option::as_ref))
    }

    /// The cell of the book at `slot`.
    pub fn cell_at(&self, slot: usize) -> Option<&Arc<Cell>> {
        self.slot_names
            .get(slot)
            .and_then(Option::as_ref)
            .and_then(|name| self.cell(name))
    }
}

use crate::markout::cash::Venue;
use exact::num::{PosQ, Q};
use view::Listing;

/// Values derived from the applicable terms. Never includes balance, depth,
/// eligibility, collateral, open orders or a previously granted authorization.
#[derive(Clone)]
pub(super) struct Course {
    pub venue: Arc<Venue>,
    pub plans: Arc<super::plan::Plans>,
    pub lot: PosQ,
    pub tick: PosQ,
    pub units: Q,
    pub admits_sell: bool,
}

type AccountCourses = Vec<(String, Result<Course, String>)>;

pub(super) struct Binding {
    pub listing: Arc<Listing>,
    /// Populated only when settlement compilation fails and overrides claim courses to `Err`;
    /// otherwise borrowed directly from `resolution.accounts` (zero per-book clone across 188k books).
    accounts_override: Option<Result<AccountCourses, String>>,
    retry_body: bool,
    pub settlement: Option<Arc<super::Settlement>>,
    /// The fold thread's resolution this binding compiled: a new one rebinds the book.
    pub resolution: Arc<super::project::Resolution>,
}

impl Binding {
    pub(super) fn accounts(&self) -> &Result<AccountCourses, String> {
        match &self.accounts_override {
            Some(overridden) => overridden,
            None => &self.resolution.accounts,
        }
    }
}

#[derive(Default)]
pub(super) struct Courses(OnceLock<Binding>);

impl Courses {
    pub fn compiled(&self) -> bool {
        self.0.get().is_some()
    }

    pub fn reusable(&self) -> bool {
        self.0.get().is_some_and(|binding| !binding.retry_body)
    }

    /// Bound from exactly this resolution of the fold thread's.
    pub fn bound_to(&self, resolution: &Result<Arc<super::project::Resolution>, String>) -> bool {
        match (self.0.get(), resolution) {
            (Some(binding), Ok(r)) => Arc::ptr_eq(&binding.resolution, r),
            (Some(_) | None, _) => false,
        }
    }

    /// Bind the book's courses from the terms the fold thread resolved, compiling the
    /// listing's settlement where a course is a claim. Each cell has one worker.
    /// Invalidations run before workers start.
    pub fn bind(
        &self,
        resolution: &Arc<super::project::Resolution>,
        compiler: &mut super::Compiler,
    ) -> Result<&Binding, String> {
        if let Some(binding) = self.0.get() {
            return Ok(binding);
        }
        let mut settlement = None;
        let mut retry_body = false;
        let mut accounts_override = None;
        if let (Some(input), Ok(resolved_courses)) = (&resolution.compile, &resolution.accounts) {
            let claim = |course: &Result<Course, String>| {
                matches!(course, Ok(c) if matches!(&*c.venue, Venue::Claim(_)))
            };
            let compiled = match input {
                Ok(input) => compiler.compile_input(input, &resolution.listing, &mut |_| retry_body = true),
                Err(reason) => Err(reason.clone()),
            };
            match compiled {
                Ok(s) => settlement = Some(Arc::new(s)),
                Err(reason) => {
                    let mut courses = resolved_courses.clone();
                    for (_, course) in courses.iter_mut() {
                        if claim(course) {
                            *course = Err(format!("book: settlement terms: {reason}"));
                        }
                    }
                    accounts_override = Some(Ok(courses));
                }
            }
        }
        Ok(self.0.get_or_init(|| Binding {
            listing: Arc::clone(&resolution.listing),
            accounts_override,
            retry_body,
            settlement,
            resolution: Arc::clone(resolution),
        }))
    }
}

/// An invitation without a public book has no market slot. Retain its
/// listing's course only while solicited. Each new quote still reads the
/// actual invitation, child touches, account headroom and active clocks.
#[derive(Default)]
pub(super) struct Solicited {
    pub rows: BTreeMap<Name, Box<Courses>>,
    changed: BTreeSet<Key>,
    origins: BTreeSet<String>,
}

impl Solicited {
    pub fn take(&mut self, key: &Name) -> Option<Box<Courses>> {
        let row = self.rows.remove(key)?;
        let binding = row.0.get()?;
        if binding.retry_body || self.origins.contains(&key.0)
            || (!self.changed.is_empty() && binding.resolution.readers.iter().any(|r| self.changed.contains(r)))
        {
            return None;
        }
        Some(row)
    }
}

#[derive(Clone)]
pub(super) struct CachedScope {
    pub domain: Arc<super::WorldDomain>,
    pub alternatives: super::Alternatives,
    pub holdings: Vec<usize>,
    pub working: Vec<super::Working>,
    pub refusals: BTreeMap<String, u64>,
    pub factors: super::layout::Factors,
    pub has_baskets: bool,
}

#[derive(Clone)]
pub(super) enum CachedEntry {
    Menu(Arc<CachedScope>),
    Refused(Arc<str>),
}

pub(super) enum JobBooks {
    One(std::sync::Weak<super::LiveBook>),
    Many(Vec<std::sync::Weak<super::LiveBook>>),
}

impl JobBooks {
    pub(super) fn from_indices(indices: &[usize], markets: &[Arc<super::LiveBook>]) -> Self {
        match indices {
            &[only] => Self::One(Arc::downgrade(&markets[only])),
            many => Self::Many(many.iter().map(|&idx| Arc::downgrade(&markets[idx])).collect()),
        }
    }
}

#[derive(Default)]
pub(super) struct WarmScopes {
    pub generation: std::sync::Weak<()>,
    pub relation: Option<std::sync::Weak<super::LoweredJointRelation>>,
    pub marks: std::sync::Weak<()>,
    pub mark_jobs: BTreeSet<usize>,
    pub job_by_book: Option<std::collections::HashMap<(String, Key), Vec<usize>>>,
    pub job_by_listing: Option<std::collections::HashMap<Key, Vec<usize>>>,
    pub jobs_by_account: BTreeMap<(String, String), Vec<usize>>,
    pub account_versions: BTreeMap<(String, String), std::sync::Weak<()>>,
    pub job_books: Vec<JobBooks>,
    pub job_has_factors: Vec<bool>,
    pub numeraire: Key,
    pub anchors: super::super::reward::Anchors,
    pub exposed_jobs: BTreeSet<usize>,
    pub had_solicitations: bool,
    pub scopes: Vec<CachedEntry>,
    pub refusals: BTreeMap<String, u64>,
    pub basket_scopes: BTreeSet<usize>,
    pub all_ok: bool,
}

impl WarmScopes {
    pub fn sub_refusal(&mut self, reason: &str, count: u64) {
        if let Some(total) = self.refusals.get_mut(reason) {
            *total -= count;
            if *total == 0 {
                self.refusals.remove(reason);
            }
        }
    }

    pub fn add_refusal(&mut self, reason: &str, count: u64) {
        if count > 0 {
            *self.refusals.entry(reason.to_owned()).or_default() += count;
        }
    }
}

#[derive(Default)]
pub struct MenuState {
    pub(super) layout: super::layout::Cache,
    pub(super) directory: super::directory::Directory,
    pub(super) worlds: super::super::world::WorldCache,
    pub(super) warm: WarmScopes,
    // Directory work is consumed on each warm step. Depth and prediction
    // retain the union of all publications until a successful menu cut.
    pending_books: BTreeSet<usize>,
    pending: BTreeSet<usize>,
    pending_drivers: BTreeSet<Name>,
    pending_series: BTreeSet<(Key, Key)>,
    pending_listings: BTreeSet<Key>,
    lost_parent: bool,
    prior: Vec<Option<Arc<super::WorldDomain>>>,
    delta: MenuDelta,
    pub(super) admitted: super::admission::History,
    pub(super) courses: Vec<Courses>,
    /// Each slot's book, as the projection last named it.
    pub(super) names: Vec<Option<Name>>,
    pub(super) solicited: Solicited,
    by_account: BTreeMap<(String, String), BTreeSet<usize>>,
    retry: BTreeSet<usize>,
    pub(super) funding: super::scope::Funding,
    cut: Option<u64>,
    /// Why the last directory step invalidated the slots it did: slots by cause, and the
    /// origins invalidated whole. Read by the profile line alone.
    pub(super) invalidated: (BTreeMap<&'static str, usize>, BTreeSet<String>),
}

/// Delta against the previous successful menu compilation, even if several
/// overlays were drained or the custody cut did not advance.
#[derive(Default)]
pub struct MenuDelta {
    issued: Option<view::Stamp>,
    pub parent: Option<u64>,
    pub cut: u64,
    pub revision: u64,
    pub changed_slots: BTreeSet<usize>,
    pub changed_slot_names: BTreeMap<usize, Name>,
    pub changed_drivers: BTreeSet<Name>,
    pub changed_series: BTreeSet<(Key, Key)>,
    pub changed_listings: BTreeSet<Key>,
    pub changed_claims: BTreeSet<Name>,
    positions: BTreeMap<Name, Vec<(usize, usize)>>,
}

impl MenuDelta {
    /// The publisher checked every menu against this cut and both clocks.
    pub fn valid_at(&self, issued: view::Stamp) -> bool {
        self.issued == Some(issued)
    }

    /// Current coordinates of revised claims. Removed claims have no coordinates.
    pub fn positions(&self, claim: &Name) -> &[(usize, usize)] {
        match self.positions.get(claim) {
            Some(rows) => rows,
            None => &[],
        }
    }
}

fn same_domain(old: &Arc<super::WorldDomain>, current: &Arc<super::WorldDomain>) -> bool {
    if Arc::ptr_eq(old, current) {
        return true;
    }
    old.same_grid(current)
        && old.claims.len() == current.claims.len()
        && old.claims.iter().zip(&current.claims).all(|(a, b)| same_claim(a, b))
}

fn same_claim(left: &super::ClaimEntry, right: &super::ClaimEntry) -> bool {
    let a = &left.settlement;
    let b = &right.settlement;
    if left.origin != right.origin
        || left.listing != right.listing
        || left.admits_void_refund != right.admits_void_refund
        || left.close != right.close
    {
        return false;
    }
    if Arc::ptr_eq(a, b) {
        return true;
    }
    a.asset == b.asset
        && a.term_id == b.term_id
        && a.records == b.records
        && a.law == b.law
        && a.fixing == b.fixing
        && a.schedule == b.schedule
        && a.quotation_multiplier == b.quotation_multiplier
        && a.witnesses.len() == b.witnesses.len()
        && a.witnesses
            .iter()
            .zip(b.witnesses.iter())
            .all(|(x, y)| x.version == y.version && x.provenance == y.provenance)
}

impl MenuState {
    /// The first unprocessed monotonic book boundary and UTC lifecycle change.
    /// Lightweight collection-size counts for `SEMARB_DESK_PROFILE` memory audits:
    /// `(warm_scopes, world_grids, prior_domains, slot_names)`.
    pub fn audit_counts(&self) -> (usize, Option<usize>, usize, usize) {
        (
            self.warm.scopes.len(),
            self.worlds.grid_count(),
            self.prior.len(),
            self.names.len(),
        )
    }

    pub fn next_deadline(&self) -> (Option<u64>, Option<u64>) {
        self.directory.next_deadline()
    }

    pub fn delta(&self) -> &MenuDelta {
        &self.delta
    }

    /// The book at market slot `slot`, as the projection last named it.
    pub fn name(&self, slot: usize) -> Option<&(String, Key)> {
        self.names.get(slot)?.as_ref()
    }

    pub(super) fn publish(&mut self, menus: &[super::Menu], issued: view::Stamp) -> Result<(), String> {
        let now = view::terms::utc_from_wall_ns(issued.wall_ns);
        let cut = self.cut.ok_or("menu publication without a synchronized directory")?;
        let revision = self
            .delta
            .revision
            .checked_add(1)
            .ok_or("menu revision overflow")?;
        let mut changed = BTreeSet::new();
        let mut positions = BTreeMap::<Name, Vec<(usize, usize)>>::new();
        // Stable coordinates (and single-element shifted runs) need no key allocation
        // or displaced-map mutation. Only genuinely displaced domains enter `displaced`.
        let mut displaced = BTreeMap::new();
        let mut incoming = Vec::new();
        let mut next_prior: Vec<Option<Arc<super::WorldDomain>>> = vec![None; menus.len()];
        let prev_len = self.prior.len();
        let mut cursor = 0usize;
        for (scope, menu) in menus.iter().enumerate() {
            if menu.cut != cut || menu.at != issued || menu.now != now {
                self.lost_parent = true;
                return Err("menu publication has inconsistent cut or clock".into());
            }
            let domain = &menu.domain;
            if !self.lost_parent {
                if let Some(old) = self.prior.get(cursor).and_then(Option::as_ref) {
                    if same_domain(old, domain) {
                        next_prior[scope] = self.prior[cursor].take();
                        cursor += 1;
                        continue;
                    }
                }
                // Insertion lookahead: `prior[cursor]` matches `menus[scope + 1]`.
                if self.prior.get(cursor).and_then(Option::as_ref).is_some_and(|old| {
                    menus
                        .get(scope + 1)
                        .is_some_and(|next_menu| same_domain(old, &next_menu.domain))
                }) {
                    if !domain.claims.is_empty() {
                        incoming.push(scope);
                    }
                    continue;
                }
                // Deletion lookahead: `prior[cursor + 1]` matches `menus[scope]`.
                if self
                    .prior
                    .get(cursor + 1)
                    .and_then(Option::as_ref)
                    .is_some_and(|old| same_domain(old, domain))
                {
                    if let Some(old) = self.prior[cursor].take() {
                        let first = &old.claims[0];
                        displaced.insert((first.origin.clone(), first.listing.clone()), old);
                    }
                    next_prior[scope] = self.prior[cursor + 1].take();
                    cursor += 2;
                    continue;
                }
            }
            if cursor < prev_len {
                if let Some(old) = self.prior[cursor].take() {
                    let first = &old.claims[0];
                    displaced.insert((first.origin.clone(), first.listing.clone()), old);
                }
                cursor += 1;
            }
            if !domain.claims.is_empty() {
                incoming.push(scope);
            }
        }
        for old in self.prior.drain(..).flatten() {
            let first = &old.claims[0];
            displaced.insert((first.origin.clone(), first.listing.clone()), old);
        }
        self.prior = next_prior;
        let mut mark = |domain: &super::WorldDomain| {
            changed.extend(domain.claims.iter().map(|c| (c.origin.clone(), c.listing.clone())));
        };
        for scope in incoming {
            let domain = &menus[scope].domain;
            let Some(first) = domain.claims.first() else { continue };
            let key = (first.origin.clone(), first.listing.clone());
            if let Some(old) = displaced.remove(&key) {
                if !self.lost_parent && same_domain(&old, domain) {
                    self.prior[scope] = Some(old);
                    continue;
                }
                mark(&old);
            }
            for (i, claim) in domain.claims.iter().enumerate() {
                let name = (claim.origin.clone(), claim.listing.clone());
                positions.entry(name).or_default().push((scope, i));
            }
            mark(domain);
            self.prior[scope] = Some(domain.clone());
        }
        for removed in displaced.values() {
            mark(removed);
        }
        let changed_slots = std::mem::take(&mut self.pending);
        let changed_slot_names = changed_slots
            .iter()
            .filter_map(|&slot| {
                self.names
                    .get(slot)
                    .and_then(|name| name.as_ref())
                    .map(|name| (slot, name.clone()))
            })
            .collect();
        self.delta = MenuDelta {
            issued: Some(issued),
            parent: (self.delta.revision != 0 && !self.lost_parent).then_some(self.delta.cut),
            changed_series: std::mem::take(&mut self.pending_series),
            changed_listings: std::mem::take(&mut self.pending_listings),
            cut,
            revision,
            changed_slots,
            changed_slot_names,
            changed_drivers: std::mem::take(&mut self.pending_drivers),
            changed_claims: changed,
            positions,
        };
        self.lost_parent = false;
        Ok(())
    }

    pub(super) fn publish_warm(
        &mut self,
        menus: &[super::Menu],
        dirty_scopes: &BTreeSet<usize>,
        issued: view::Stamp,
    ) -> Result<(), String> {
        if self.lost_parent || self.prior.len() != menus.len() {
            return self.publish(menus, issued);
        }
        let now = view::terms::utc_from_wall_ns(issued.wall_ns);
        let cut = self.cut.ok_or("menu publication without a synchronized directory")?;
        let revision = self
            .delta
            .revision
            .checked_add(1)
            .ok_or("menu revision overflow")?;
        let mut changed = BTreeSet::new();
        let mut positions = BTreeMap::<Name, Vec<(usize, usize)>>::new();
        let mut mark = |domain: &super::WorldDomain| {
            changed.extend(domain.claims.iter().map(|c| (c.origin.clone(), c.listing.clone())));
        };
        for &scope in dirty_scopes {
            let menu = &menus[scope];
            if menu.cut != cut || menu.at != issued || menu.now != now {
                self.lost_parent = true;
                return Err("menu publication has inconsistent cut or clock".into());
            }
            let domain = &menu.domain;
            if let Some(old) = self.prior[scope].as_ref() {
                if same_domain(old, domain) {
                    continue;
                }
                mark(old);
            }
            for (i, claim) in domain.claims.iter().enumerate() {
                let name = (claim.origin.clone(), claim.listing.clone());
                positions.entry(name).or_default().push((scope, i));
            }
            mark(domain);
            self.prior[scope] = if domain.claims.is_empty() {
                None
            } else {
                Some(domain.clone())
            };
        }
        let changed_slots = std::mem::take(&mut self.pending);
        let changed_slot_names = changed_slots
            .iter()
            .filter_map(|&slot| {
                self.names
                    .get(slot)
                    .and_then(|name| name.as_ref())
                    .map(|name| (slot, name.clone()))
            })
            .collect();
        self.delta = MenuDelta {
            issued: Some(issued),
            parent: (self.delta.revision != 0 && !self.lost_parent).then_some(self.delta.cut),
            changed_series: std::mem::take(&mut self.pending_series),
            changed_listings: std::mem::take(&mut self.pending_listings),
            cut,
            revision,
            changed_slots,
            changed_slot_names,
            changed_drivers: std::mem::take(&mut self.pending_drivers),
            changed_claims: changed,
            positions,
        };
        self.lost_parent = false;
        Ok(())
    }

    pub(super) fn changed_books(
        &mut self,
        snapshot: &super::PricingSnapshot,
        at: view::Stamp,
    ) -> BTreeSet<usize> {
        *self.invalidated.0.entry("books").or_default() += self.pending_books.len();
        let dirty = self.directory.advance(snapshot, &self.names, &self.pending_books, at);
        if self.pending.is_empty() {
            self.pending = std::mem::take(&mut self.pending_books);
        } else {
            self.pending.extend(std::mem::take(&mut self.pending_books));
        }
        dirty
    }

    pub(super) fn register(&mut self, slots: Vec<usize>) {
        for slot in slots {
            let Some(binding) = self.courses[slot].0.get() else {
                self.directory.dirty.insert(slot);
                continue;
            };
            if binding.retry_body {
                // A missing body can arrive outside the receipt stream.
                self.retry.insert(slot);
            }
            let Some((origin, _)) = &self.names[slot] else { continue };
            if let Ok(courses) = binding.accounts() {
                for (account, _) in courses {
                    self.by_account.entry((origin.clone(), account.clone()))
                        .or_default().insert(slot);
                }
            }
        }
    }

    fn retire(&mut self, slot: usize) {
        self.directory.dirty.insert(slot);
        let Some(binding) = self.courses[slot].0.take() else {
            return;
        };
        let Some((origin, _)) = &self.names[slot] else { return };
        if let Ok(courses) = binding.accounts() {
            for (account, _) in courses {
                let key = (origin.clone(), account.clone());
                if let Some(slots) = self.by_account.get_mut(&key) {
                    slots.remove(&slot);
                    if slots.is_empty() {
                        self.by_account.remove(&key);
                    }
                }
            }
        }
    }

    /// Take the projection's changes since the last snapshot this state read: a book whose
    /// resolution the fold thread replaced, or which left the projection, binds again; one whose
    /// cell alone changed keeps its binding. A cash edit reaches only the books bound to that
    /// account.
    pub(super) fn advance(
        &mut self,
        snapshot: &super::PricingSnapshot,
        bankroll: &super::BankrollState,
    ) -> Result<(), String> {
        self.invalidated = Default::default();
        let fresh = self.cut.is_none();
        if fresh {
            self.directory = super::directory::Directory::default();
            self.warm = WarmScopes::default();
            self.lost_parent = true;
            self.courses.clear();
            self.names.clear();
            self.pending_drivers.clear();
            self.solicited = Solicited::default();
            self.by_account.clear();
        }
        let mut invalid = std::mem::take(&mut self.retry);
        self.invalidated.0.insert("retry", invalid.len());
        // A fresh state reads every projected book: the projector's changes since its previous
        // snapshot are another reader's history, not this state's.
        let entries: Vec<(&super::project::Name, usize)> = match fresh {
            true => snapshot.books.iter().map(|(name, projected)| (name, projected.slot)).collect(),
            false => snapshot.changed.iter().map(|(name, &slot)| (name, slot)).collect(),
        };
        if let Some(last) = entries.iter().map(|&(_, slot)| slot).max() {
            if self.courses.len() <= last {
                self.courses.resize_with(last + 1, Courses::default);
                self.names.resize(last + 1, None);
            }
        }
        let before = invalid.len();
        for (name, slot) in entries {
            self.names[slot] = Some(name.clone());
            self.pending_books.insert(slot);
            let current = snapshot.books.get(name).map(|p| &p.resolution);
            let rebind = match (self.courses[slot].0.get(), current) {
                (Some(bound), Some(Ok(r))) => !Arc::ptr_eq(&bound.resolution, r),
                (Some(_), Some(Err(_)) | None) => true,
                (None, _) => false,
            };
            if rebind {
                invalid.insert(slot);
            }
        }
        self.pending_listings.extend(snapshot.listings.iter().cloned());
        self.pending_series.extend(snapshot.series.iter().cloned());
        self.pending_drivers.extend(snapshot.changed_drivers.iter().cloned());
        self.invalidated.0.insert("resolutions", invalid.len() - before);
        for slot in invalid {
            self.retire(slot);
        }
        let dirty_before = self.directory.dirty.len();
        for key in self.funding.update(&bankroll.pools) {
            if let Some(slots) = self.by_account.get(&key) {
                for &slot in slots {
                    if self
                        .names
                        .get(slot)
                        .and_then(Option::as_ref)
                        .is_none_or(|name| self.directory.funding_sensitive(name))
                    {
                        self.directory.dirty.insert(slot);
                    }
                }
            }
        }
        self.invalidated.0.insert("funding", self.directory.dirty.len() - dirty_before);
        self.cut = Some(snapshot.cut);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::{
        name::{Agreement, Scoped},
        schema::BookExtent,
    };
    use view::{market::MarketClockIndex, Event, OriginState, Stamp};

    #[test]
    fn initial_directory_skips_history_then_tracks_new_and_retired_listings() {
        use crate::outcome::world::BankrollState;
        use exact::name::Source;
        let market = |frame: &[u8]| {
            let row: serde_json::Value = serde_json::from_slice(frame).unwrap();
            let code = row["payload"]["msg"]["market_ticker"].as_str().unwrap();
            Agreement::of(Scoped::of(b"kalshi market", code.as_bytes()))
        };
        let old = market(include_bytes!(
            "../../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
        ));
        let new = market(include_bytes!(
            "../../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot.json"
        ));
        let declared = |listing| Event::ListingDeclared {
            listing,
            constituting_source: Source::of(Scoped::of(b"source", b"kalshi_markets")),
            params: Vec::new(),
            legs: Vec::new(),
        };
        let stamp = |ns| Stamp { wall_ns: ns, monotonic_ns: ns };
        let mut view = view::Folded::default();
        let mut state = MenuState::default();
        let usd = (b"asset".to_vec(), b"USD".to_vec());
        let funds = BankrollState::new(usd, vec![], vec![], vec![]).unwrap();
        let mut projector = super::super::Projector::default();
        let mut publish = |state: &mut MenuState, view: &view::Folded| {
            let at = view.last_stamp().unwrap();
            let clocks = Arc::new(view::market::MarketClocks::at(&view.market, view.cut_u64()));
            let snapshot = projector.advance(view, Arc::new(funds.clone()), clocks, at).unwrap();
            state.update_books(&snapshot, &mut reading::outcome::Compiler::default(), &funds, at).unwrap();
            state.publish(&[], at).unwrap();
        };
        view.apply(0, stamp(1), &declared(old.clone()));
        assert!(view.menu_changes_since(0).unwrap().listings.contains(&scoped_key(old.id())));
        publish(&mut state, &view);
        assert!(state.delta().parent.is_none());
        assert!(state.delta().changed_listings.is_empty());
        let parent = view.cut_u64();
        view.apply(1, stamp(2), &Event::LifecycleSignal {
            origin: "kalshi".into(),
            target: old.clone(),
            kind: view::LifecycleKind::Finalized,
            detail: String::new(),
            effective_at: None,
        });
        view.apply(2, stamp(3), &declared(new.clone()));
        assert!(view.is_retired(&old) && view.holds_listing(&new));
        publish(&mut state, &view);
        assert_eq!(state.delta().parent, Some(parent));
        assert_eq!(state.delta().changed_listings, BTreeSet::from([
            scoped_key(old.id()), scoped_key(new.id()),
        ]));
        publish(&mut state, &view);
        assert!(state.delta().changed_listings.is_empty());
    }

    /// Step `projector` to the fold's cut under `funds`, with no new market publication.
    fn step(projector: &mut super::super::Projector, fold: &intake::Fold, funds: &crate::outcome::world::BankrollState) -> super::super::PricingSnapshot {
        let view = fold.folded();
        let clocks = Arc::new(view::market::MarketClocks::at(&view.market, view.cut_u64()));
        projector.advance(view, Arc::new(funds.clone()), clocks, view.last_stamp().unwrap()).unwrap()
    }

    #[test]
    fn refused_clearing_route_wakes_on_new_account_without_another_tick() {
        use crate::outcome::world::{BankrollState, PoolAccount};
        let (fold, _) = crate::markout::tests::coinbase_book();
        let listing = fold.view().resolved_listing_by_code("coinbase", "BTC-USD").unwrap();
        let name = ("coinbase".to_owned(), scoped_key(listing.agreement.id()));
        let delivery = intake::forecast::delivery(fold.view(), &listing).unwrap().unwrap();
        let asset = scoped_key(delivery.exchange.quote.id());
        let mut funds = BankrollState::new(asset.clone(), vec![], vec![], vec![]).unwrap();
        let mut projector = super::super::Projector::default();
        // No pool at the book's origin: the book is observation's driver, not a tradable book.
        let unfunded = step(&mut projector, &fold, &funds);
        assert!(!unfunded.books.contains_key(&name));
        assert!(unfunded.drivers.cell(&name).is_some());
        assert!(unfunded.changed_drivers.contains(&name));
        drop(unfunded);
        funds.pools.push(PoolAccount {
            origin: "coinbase".into(), account: "account".into(), asset,
            available_cash: Q::one(), maintenance_floor: Q::zero(), numeraire_rate: Q::one(),
        });
        // The new account alone, with no new tick, admits the book and binds its course.
        let funded = step(&mut projector, &fold, &funds);
        assert!(funded.changed_drivers.contains(&name));
        let projected = &funded.books[&name];
        let slot = projected.slot;
        let accounts = projected.resolution.as_ref().unwrap().accounts.as_ref().unwrap();
        assert_eq!(accounts.len(), 1);
        assert_eq!(accounts[0].0, "account");
        assert!(accounts[0].1.is_ok());
        assert!(funded.changed.contains_key(&name));
        assert!(funded.drivers.cell(&name).is_none());
        let at = fold.view().last_stamp().unwrap();
        let mut menu_state = MenuState::default();
        menu_state.update_books(&funded, &mut reading::outcome::Compiler::default(), &funds, at).unwrap();
        menu_state.publish(&[], at).unwrap();
        drop(funded);
        // Removing funding withdraws the book from `snapshot.index` while emitting its slot in
        // `changed_slots` and preserving its `Name` in `changed_slot_names` and `changed_drivers`.
        funds.pools.clear();
        let withdrawn = step(&mut projector, &fold, &funds);
        assert!(withdrawn.index.cell_at(slot).is_none());
        assert!(withdrawn.changed_drivers.contains(&name));
        menu_state.update_books(&withdrawn, &mut reading::outcome::Compiler::default(), &funds, at).unwrap();
        menu_state.publish(&[], at).unwrap();
        assert!(menu_state.delta().changed_slots.contains(&slot));
        assert_eq!(menu_state.delta().changed_slot_names.get(&slot), Some(&name));
        assert!(menu_state.delta().changed_drivers.contains(&name));
    }

    #[test]
    fn a_book_resolves_again_on_its_declaration_s_revision_and_never_on_its_restatement() {
        use crate::outcome::world::{BankrollState, PoolAccount};
        let (mut fold, _) = crate::markout::tests::coinbase_book();
        let listing = fold.view().resolved_listing_by_code("coinbase", "BTC-USD").unwrap();
        let name = ("coinbase".to_owned(), scoped_key(listing.agreement.id()));
        let delivery = intake::forecast::delivery(fold.view(), &listing).unwrap().unwrap();
        let asset = scoped_key(delivery.exchange.quote.id());
        let funds = BankrollState::new(asset.clone(), vec![PoolAccount {
            origin: "coinbase".into(), account: "account".into(), asset,
            available_cash: Q::one(), maintenance_floor: Q::zero(), numeraire_rate: Q::one(),
        }], vec![], vec![]).unwrap();
        let mut projector = super::super::Projector::default();
        let resolution = |snapshot: &super::super::PricingSnapshot| {
            Arc::clone(snapshot.books[&name].resolution.as_ref().unwrap())
        };
        let first = resolution(&step(&mut projector, &fold, &funds));
        // Restating the same source with no new terms is a no-op.
        let cut = fold.view().cut_u64();
        let at = fold.view().last_stamp().unwrap();
        fold.folded_mut().apply(cut, at, &Event::ListingDeclared {
            listing: listing.agreement.clone(),
            constituting_source: listing.constituting_source.clone(),
            params: Vec::new(),
            legs: Vec::new(),
        });
        assert!(!fold.view().menu_changes_since(cut).unwrap().listings.contains(&name.1));
        let restated = step(&mut projector, &fold, &funds);
        assert!(Arc::ptr_eq(&first, &resolution(&restated)));
        assert!(!restated.changed.contains_key(&name));
        drop(restated);
        let edited = fold.view().cut_u64();
        fold.folded_mut().apply(edited, at, &Event::ListingDeclared {
            listing: listing.agreement.clone(),
            constituting_source: exact::name::Source::of(Scoped::of(b"source", b"revised product terms")),
            params: Vec::new(),
            legs: Vec::new(),
        });
        assert!(fold.view().menu_changes_since(edited).unwrap().listings.contains(&name.1));
        let revised = step(&mut projector, &fold, &funds);
        assert!(!Arc::ptr_eq(&first, &resolution(&revised)));
        assert!(revised.changed.contains_key(&name));
        assert!(revised.listings.contains(&name.1));
    }

    #[test]
    fn unrelated_account_terms_and_restated_venue_terms_never_invalidate_resolutions() {
        use crate::outcome::world::{BankrollState, PoolAccount};
        use exact::name::Quantity;
        use exact::schema::{Param, ParamValue};
        let (mut fold, _) = crate::markout::tests::coinbase_book();
        let listing = fold.view().resolved_listing_by_code("coinbase", "BTC-USD").unwrap();
        let name = ("coinbase".to_owned(), scoped_key(listing.agreement.id()));
        let delivery = intake::forecast::delivery(fold.view(), &listing).unwrap().unwrap();
        let asset = scoped_key(delivery.exchange.quote.id());
        let funds = BankrollState::new(asset.clone(), vec![PoolAccount {
            origin: "coinbase".into(), account: "account".into(), asset,
            available_cash: Q::one(), maintenance_floor: Q::zero(), numeraire_rate: Q::one(),
        }], vec![], vec![]).unwrap();
        let mut projector = super::super::Projector::default();
        let resolution = |snapshot: &super::super::PricingSnapshot| {
            Arc::clone(snapshot.books[&name].resolution.as_ref().unwrap())
        };
        let first = resolution(&step(&mut projector, &fold, &funds));
        let at = fold.view().last_stamp().unwrap();

        // 1. Positive control: non-resolution AccountTerms (e.g. shard_balance / event_exposure)
        // must never invalidate resolutions for the origin's books.
        let cut1 = fold.view().cut_u64();
        fold.folded_mut().apply(cut1, at, &Event::AccountTerms {
            replace_scope: false,
            origin: "coinbase".into(),
            account: "account".into(),
            scope: Agreement::of(Scoped::of(b"shard", b"0")),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"shard_balance")),
                value: ParamValue::Scalar { value: Q::from_u64(42) },
            }],
        });
        let after_shard = step(&mut projector, &fold, &funds);
        assert!(Arc::ptr_eq(&first, &resolution(&after_shard)));
        assert!(!after_shard.changed.contains_key(&name));
        drop(after_shard);

        // 2. Positive control: restating an identical structural VenueTermDeclared must not grow
        // venue_term_records or invalidate the origin's books.
        let term = fold
            .view()
            .structural_venue_terms_for("coinbase")
            .next()
            .expect("coinbase structural venue term")
            .clone();
        let before_records = fold.view().venue_term_records("coinbase", &term.id).len();
        let cut2 = fold.view().cut_u64();
        fold.folded_mut().apply(cut2, at, &Event::VenueTermDeclared(term.clone()));
        assert_eq!(fold.view().venue_term_records("coinbase", &term.id).len(), before_records);
        let after_restate = step(&mut projector, &fold, &funds);
        assert!(Arc::ptr_eq(&first, &resolution(&after_restate)));
        assert!(!after_restate.changed.contains_key(&name));
        drop(after_restate);

        // 3. Adversarial control: changing a resolution-bearing AccountTerms scope
        // (`account/terms` read by FeeFormulaSpec::AccountParam) MUST invalidate and re-resolve!
        let cut3 = fold.view().cut_u64();
        fold.folded_mut().apply(cut3, at, &Event::AccountTerms {
            replace_scope: false,
            origin: "coinbase".into(),
            account: "account".into(),
            scope: Agreement::of(Scoped::of(b"account", b"terms")),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"taker_fee_rate")),
                value: ParamValue::Scalar {
                    value: Q::from_u64_ratio(
                        exact::num::Sign::Pos,
                        1,
                        exact::num::PosMag::from_u64(1000).unwrap(),
                    ),
                },
            }],
        });
        let after_fee = step(&mut projector, &fold, &funds);
        assert!(!Arc::ptr_eq(&first, &resolution(&after_fee)));
        assert!(after_fee.changed.contains_key(&name));
    }

    #[test]
    fn market_reread_preserves_resolutions_and_diffs_only_changed_cells() {
        use crate::outcome::world::{BankrollState, PoolAccount};
        use exact::schema::BookLevel;
        let (mut fold, _) = crate::markout::tests::coinbase_book();
        let listing = fold.view().resolved_listing_by_code("coinbase", "BTC-USD").unwrap();
        let name = ("coinbase".to_owned(), scoped_key(listing.agreement.id()));
        let delivery = intake::forecast::delivery(fold.view(), &listing).unwrap().unwrap();
        let asset = scoped_key(delivery.exchange.quote.id());
        let funds = BankrollState::new(asset.clone(), vec![PoolAccount {
            origin: "coinbase".into(), account: "account".into(), asset,
            available_cash: Q::from_u64(1000), maintenance_floor: Q::zero(), numeraire_rate: Q::one(),
        }], vec![], vec![]).unwrap();
        let mut projector = super::super::Projector::default();
        let first = step(&mut projector, &fold, &funds);
        let first_res = Arc::clone(first.books[&name].resolution.as_ref().unwrap());
        drop(first);

        // 1. Positive control: a `.changes` reread where no cell changed keeps 100% of cached
        // resolutions (`Arc::ptr_eq`) and emits ZERO `changed` entries.
        let all_slots: BTreeSet<usize> = (0..fold.folded().market.cells().len()).collect();
        let clocks = Arc::new(view::market::MarketClocks::at(&fold.folded().market, fold.view().cut_u64()));
        projector.observe_reread(&all_slots, &clocks);
        let quiet_reread = projector
            .advance(fold.folded(), Arc::new(funds.clone()), clocks, fold.view().last_stamp().unwrap())
            .unwrap();
        assert!(Arc::ptr_eq(&first_res, quiet_reread.books[&name].resolution.as_ref().unwrap()));
        assert!(quiet_reread.changed.is_empty(), "unchanged reread must emit no changed books");
        drop(quiet_reread);

        // 2. Adversarial/parity control: a reread after one book moved emits ONLY the moved book
        // while still preserving its cached `Arc<Resolution>`, and matches `PricingSnapshot::cold`.
        let next_cut = fold.view().cut_u64();
        let at = Stamp {
            wall_ns: fold.view().last_stamp().unwrap().wall_ns + 1_000_000,
            monotonic_ns: fold.view().last_stamp().unwrap().monotonic_ns + 1_000_000,
        };
        fold.folded_mut().apply(next_cut, at, &Event::BookSnapshot {
            origin: "coinbase".into(),
            stream_id: 1,
            listing: listing.agreement.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel { price: Q::from_u64(50_000), qty: Q::one() }],
            asks: vec![BookLevel { price: Q::from_u64(50_010), qty: Q::one() }],
            sequence: Some(99),
        });
        let all_slots: BTreeSet<usize> = (0..fold.folded().market.cells().len()).collect();
        let clocks = Arc::new(view::market::MarketClocks::at(&fold.folded().market, fold.view().cut_u64()));
        projector.observe_reread(&all_slots, &clocks);
        let moved_reread = projector
            .advance(fold.folded(), Arc::new(funds.clone()), clocks, at)
            .unwrap();
        assert!(Arc::ptr_eq(&first_res, moved_reread.books[&name].resolution.as_ref().unwrap()));
        assert!(moved_reread.changed.contains_key(&name));
        let cold = super::super::PricingSnapshot::cold(fold.folded(), Arc::new(funds), at).unwrap();
        assert!(moved_reread.index.touch(&name) == cold.index.touch(&name));
    }

    #[test]
    fn parallel_projector_reaches_and_steady_updates_match_cold_above_threshold() {
        use crate::outcome::world::{BankrollState, PoolAccount};
        use exact::schema::BookLevel;
        let (mut fold, _) = crate::markout::tests::coinbase_book();
        let template = fold.view().resolved_listing_by_code("coinbase", "BTC-USD").unwrap();
        let delivery = intake::forecast::delivery(fold.view(), &template).unwrap().unwrap();
        let asset = scoped_key(delivery.exchange.quote.id());
        let funds = BankrollState::new(
            asset.clone(),
            vec![PoolAccount {
                origin: "coinbase".into(),
                account: "account".into(),
                asset,
                available_cash: Q::from_u64(1000),
                maintenance_floor: Q::zero(),
                numeraire_rate: Q::one(),
            }],
            vec![],
            vec![],
        )
        .unwrap();
        let base_stamp = fold.view().last_stamp().unwrap();
        let mut synthetic = Vec::with_capacity(520);
        for idx in 0..520u64 {
            let cut = fold.view().cut_u64();
            let stamp = Stamp {
                wall_ns: base_stamp.wall_ns + idx + 1,
                monotonic_ns: base_stamp.monotonic_ns + idx + 1,
            };
            let code = format!("SYNTH-{idx:04}-USD");
            let ag = Agreement::of(Scoped::of(
                template.agreement.id().registry(),
                code.as_bytes(),
            ));
            fold.folded_mut().apply(
                cut,
                stamp,
                &Event::ListingDeclared {
                    listing: ag.clone(),
                    legs: template.legs.clone(),
                    constituting_source: template.constituting_source.clone(),
                    params: template.params.clone(),
                },
            );
            let cut2 = fold.view().cut_u64();
            fold.folded_mut().apply(
                cut2,
                stamp,
                &Event::BookSnapshot {
                    origin: "coinbase".into(),
                    stream_id: 1,
                    listing: ag.clone(),
                    extent: BookExtent::Full,
                    bids: vec![BookLevel {
                        price: Q::from_u64(100 + idx),
                        qty: Q::one(),
                    }],
                    asks: vec![BookLevel {
                        price: Q::from_u64(101 + idx),
                        qty: Q::one(),
                    }],
                    sequence: Some(idx + 1),
                },
            );
            synthetic.push(ag);
        }
        let mut projector = super::super::Projector::default();
        let first = step(&mut projector, &fold, &funds);
        assert!(
            first.books.len() >= 520,
            "expected >= 520 active books to exercise parallel reaches (got {})",
            first.books.len()
        );
        let first_sample_name = ("coinbase".to_owned(), scoped_key(synthetic[0].id()));
        let first_res = Arc::clone(first.books[&first_sample_name].resolution.as_ref().unwrap());
        drop(first);
        let _ = fold.folded_mut().market.take_changed_slots();

        // Steady-state tick across all 520 synthetic books simultaneously (triggers PARALLEL_REACH_MIN).
        let tick_at = Stamp {
            wall_ns: base_stamp.wall_ns + 1_000_000,
            monotonic_ns: base_stamp.monotonic_ns + 1_000_000,
        };
        for (idx, ag) in synthetic.iter().enumerate() {
            let cut = fold.view().cut_u64();
            let offset = u64::try_from(idx).unwrap();
            fold.folded_mut().apply(
                cut,
                tick_at,
                &Event::BookSnapshot {
                    origin: "coinbase".into(),
                    stream_id: 1,
                    listing: ag.clone(),
                    extent: BookExtent::Full,
                    bids: vec![BookLevel {
                        price: Q::from_u64(200 + offset),
                        qty: Q::from_u64(2),
                    }],
                    asks: vec![BookLevel {
                        price: Q::from_u64(201 + offset),
                        qty: Q::from_u64(2),
                    }],
                    sequence: Some(1_000 + offset),
                },
            );
        }
        let changed_slots = fold.folded_mut().market.take_changed_slots();
        let clocks = Arc::new(view::market::MarketClocks::at(
            &fold.folded().market,
            fold.view().cut_u64(),
        ));
        projector.observe(&changed_slots, &clocks);
        let updated = projector
            .advance(fold.folded(), Arc::new(funds.clone()), clocks, tick_at)
            .unwrap();
        assert!(
            updated.changed.len() >= 520,
            "all 520 moved books must be reported changed (got {})",
            updated.changed.len()
        );
        assert!(Arc::ptr_eq(
            &first_res,
            updated.books[&first_sample_name].resolution.as_ref().unwrap()
        ));
        let cold =
            super::super::PricingSnapshot::cold(fold.folded(), Arc::new(funds), tick_at).unwrap();
        assert_eq!(updated.books.len(), cold.books.len());
        for ag in &synthetic {
            let name = ("coinbase".to_owned(), scoped_key(ag.id()));
            assert!(updated.index.touch(&name) == cold.index.touch(&name));
        }
    }

    #[test]
    fn moved_claims_retain_evidence_until_revision_or_retirement() {
        use crate::outcome::tests::decision::one_take;
        let (mut scoped, _, _) = one_take(10);
        scoped.menus.extend(one_take(5).0.menus);
        let menus = &mut scoped.menus;
        let stamp = menus[0].at;
        for menu in menus.iter_mut() {
            menu.at = stamp;
            menu.now = view::terms::utc_from_wall_ns(stamp.wall_ns);
        }
        Arc::make_mut(&mut menus[1].domain).claims[0].listing.1.push(1);
        let target = &menus[1].domain.claims[0];
        let key = (target.origin.clone(), target.listing.clone());
        let mut state = MenuState { cut: Some(menus[0].cut), ..MenuState::default() };
        state.publish(menus, stamp).unwrap();
        assert_eq!(state.delta().positions(&key), &[(1, 0)]);
        state.publish(menus, stamp).unwrap();
        assert!(state.delta().changed_claims.is_empty());
        menus.swap(0, 1);
        state.publish(menus, stamp).unwrap();
        assert!(state.delta().changed_claims.is_empty());
        Arc::make_mut(&mut menus[0].domain).claims[0].admits_void_refund = false;
        state.publish(menus, stamp).unwrap();
        assert_eq!(state.delta().positions(&key), &[(0, 0)]);
        menus.remove(0);
        state.publish(menus, stamp).unwrap();
        assert_eq!(state.delta().changed_claims, BTreeSet::from([key.clone()]));
        assert!(state.delta().positions(&key).is_empty());
        menus[0].cut += 1;
        assert!(state.publish(menus, stamp).is_err());
        menus[0].cut -= 1;
        state.publish(menus, stamp).unwrap();
        assert!(state.delta().parent.is_none());
        assert_eq!(state.delta().changed_claims.len(), 1);
    }

    #[test]
    fn recorded_books_keep_socket_continuity_only_until_retirement() {
        let full: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
        ))
        .unwrap();
        let other: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot.json"
        ))
        .unwrap();
        let origin = full["origin"].as_str().unwrap();
        let mut market = Market::default();
        let mut clocks = MarketClockIndex::default();
        let mut index = Arc::new(BookIndex::default());
        // Step the index over each drain's slots, as the projector steps its own.
        let mut freeze = |market: &mut Market, cut| {
            let changed = market.take_changed_slots();
            let clock = clocks.freeze(market, cut, &changed);
            let edit = Arc::make_mut(&mut index);
            edit.set_clocks(clock);
            for &slot in &changed {
                edit.update(slot, &Arc::new(market.cells()[slot].clone()));
            }
            let frozen = Arc::clone(&index);
            let cold = view::market::MarketClocks::at(market, cut);
            let rebuilt = BookIndex::build(market, frozen.clocks.clone());
            assert_eq!(frozen.by_key, rebuilt.by_key);
            assert_eq!(frozen.full, rebuilt.full);
            for at in [0, cut, cut + 5_000_000_000] {
                let expected = market.cells().iter().enumerate().filter_map(|(slot, cell)| {
                    let book = cell.book.as_ref()?;
                    (book.updated_at.monotonic_ns <= at)
                        .then(|| (scoped_key(cell.listing.id()), slot))
                }).collect::<BTreeSet<_>>();
                assert_eq!(frozen.current_full(at).map(|(k, i)| (k.clone(), i)).collect::<BTreeSet<_>>(), expected);
            }
            for key in frozen.books.keys() {
                assert_eq!(frozen.observed(key), cold.observed(key));
            }
            frozen
        };
        let state = |_: &str| OriginState {
            epoch: 0,
            in_maintenance: false,
        };
        let apply = |market: &mut Market, frame: &serde_json::Value, stream_id, ns| {
            let msg = &frame["payload"]["msg"];
            let listing = Agreement::of(Scoped::of(
                origin.as_bytes(),
                msg["market_ticker"].as_str().unwrap().as_bytes(),
            ));
            let levels = |name: &str| {
                msg[name]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|pair| exact::schema::BookLevel {
                        price: intake::forecast::number(pair[0].as_str().unwrap()).unwrap(),
                        qty: intake::forecast::number(pair[1].as_str().unwrap()).unwrap(),
                    })
                    .collect()
            };
            let key = (origin.to_owned(), scoped_key(listing.id()));
            let event = Event::BookSnapshot {
                origin: origin.into(),
                listing,
                stream_id,
                extent: BookExtent::Full,
                bids: levels("yes_dollars_fp"),
                asks: levels("no_dollars_fp"),
                // Numbered on its socket, as Kalshi's socket books are: only a sequenced
                // book borrows its socket's newer publications as its clock.
                sequence: Some(ns),
            };
            market.apply_delivery(
                ns,
                Stamp {
                    wall_ns: ns,
                    monotonic_ns: ns,
                },
                &event,
                true,
                None,
                state,
            );
            key
        };
        for stream in [0, 7] {
            let key = apply(&mut market, &full, stream, 4_000_000_000);
            let first = freeze(&mut market, 4_000_000_001);
            let mut directory = super::super::directory::Directory::default();
            let slot = first.books[&key].slot;
            let mut advance = |market: &Market, index: &Arc<BookIndex>, slots: BTreeSet<usize>, ns| {
                let names: Vec<Option<(String, Key)>> = market.cells().iter()
                    .map(|cell| Some((cell.origin.clone(), scoped_key(cell.listing.id()))))
                    .collect();
                let at = Stamp { wall_ns: ns, monotonic_ns: ns };
                let snapshot = super::super::PricingSnapshot::of_index(Arc::clone(index), ns);
                directory.advance(&snapshot, &names, &slots, at)
            };
            assert!(advance(&market, &first, BTreeSet::new(), 4_000_000_001).contains(&slot));
            assert!(advance(&market, &first, BTreeSet::new(), 5_000_000_000).is_empty());
            // The book's clock passing its immediate window rebuilds nothing: each leg
            // carries its book's clock and the valuation judges its age.
            assert!(advance(&market, &first, BTreeSet::new(), 6_000_000_000).is_empty());
            assert!(first.touch(&key).unwrap().0.is_some());
            assert_eq!(first.clocks.continuity(&key), (stream != 0).then_some((stream, 0)));
            let sibling = apply(&mut market, &other, 7, 10_000_000_000);
            let next = freeze(&mut market, 10_000_000_001);
            assert_eq!(first.observed(&key), Some(4_000_000_000));
            let sibling_slot = next.books[&sibling].slot;
            assert_eq!(
                next.current_full(10_000_000_000).collect::<BTreeSet<_>>(),
                BTreeSet::from([(&key.1, slot), (&sibling.1, sibling_slot)])
            );
            assert_eq!(next.current_full(4_000_000_000).collect::<Vec<_>>(), vec![(&key.1, slot)]);
            assert_eq!(next.current_full(9_000_000_000).collect::<Vec<_>>(), vec![(&key.1, slot)]);
            // A sibling's publication refreshes the book's clock without rebuilding it.
            let dirty = advance(&market, &next, BTreeSet::from([sibling_slot]), 10_000_000_001);
            assert!(dirty.contains(&sibling_slot) && !dirty.contains(&slot));
            assert!(advance(&market, &next, BTreeSet::new(), 11_000_000_000).is_empty());
            assert!(advance(&market, &next, BTreeSet::new(), 12_000_000_000).is_empty());
            let observed = next.observed(&key).unwrap();
            assert_eq!(observed, if stream != 0 { 10_000_000_000 } else { 4_000_000_000 });
            assert!(super::super::current_at(observed, 12_000_000_000, true).is_ok());
            assert!(super::super::current_at(observed, observed - 1, true).is_err());
            assert!(next.observed(&("another".into(), key.1.clone())).is_none());
            drop(next);
            // Reuse the frozen directory on the same socket, then move
            // the listing and ensure the old socket no longer refreshes it.
            apply(&mut market, &full, stream, 13_000_000_000);
            let renewal = freeze(&mut market, 13_000_000_001);
            let refreshed = advance(&market, &renewal, BTreeSet::from([slot]), 13_000_000_001);
            assert!(refreshed.contains(&slot));
            assert!(!refreshed.contains(&sibling_slot), "a sibling's clock moving rebuilds nothing");
            assert_eq!(renewal.observed(&key), Some(13_000_000_000));
            assert!(renewal.touch(&key).unwrap().0.is_some());
            drop(renewal);
            apply(&mut market, &full, 9, 14_000_000_000);
            let replacement = freeze(&mut market, 14_000_000_001);
            assert_eq!(replacement.clocks.continuity(&key), Some((9, 0)));
            let moved = advance(&market, &replacement, BTreeSet::from([slot]), 14_000_000_001);
            assert!(moved.contains(&slot));
            assert!(!moved.contains(&sibling_slot), "a sibling leaving the socket rebuilds nothing");
            drop(replacement);
            apply(&mut market, &other, 7, 15_000_000_000);
            let later = freeze(&mut market, 15_000_000_001);
            assert_eq!(later.observed(&key), Some(14_000_000_000));
            assert_eq!(later.observed(&sibling), Some(15_000_000_000));
            advance(&market, &later, BTreeSet::from([sibling_slot]), 15_000_000_001);
            drop(later);
            let stamp = Stamp {
                wall_ns: 16_000_000_000,
                monotonic_ns: 16_000_000_000,
            };
            market.apply_op(16_000_000_000, stamp, &view::Op::RetireSessionBooks, state);
            let retired = freeze(&mut market, 16_000_000_001);
            let retired_slots = BTreeSet::from([slot, sibling_slot]);
            advance(&market, &retired, retired_slots, 16_000_000_001);
            assert!(advance(&market, &retired, BTreeSet::new(), 18_000_000_000).is_empty());
            assert!(retired.observed(&key).is_none());
            assert!(retired.clocks.continuity(&key).is_none());
            assert!(retired.touch(&key).is_none());
        }
    }
}
