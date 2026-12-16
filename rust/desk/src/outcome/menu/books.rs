//! The market overlay and the ledger can both retire a book. Collect their
//! changes until the next economic cut, then read each affected cell once.
use super::{Arc, BTreeMap, BTreeSet, BookLevel, Key, OnceLock};
use view::{market::Cell, scoped_key, Market};

type Name = (String, Key);
pub(super) type Levels = (Arc<[BookLevel]>, Arc<[BookLevel]>);

pub(super) struct IndexedBook {
    pub slot: usize,
    pub levels: OnceLock<Levels>,
    touch: OnceLock<(Option<Q>, Option<Q>)>,
    full_ns: Option<u64>,
}

#[derive(Default)]
pub struct BookIndex {
    by_key: BTreeMap<Key, BTreeSet<usize>>,
    full: BTreeMap<(u64, usize), Key>,
    pub(super) books: BTreeMap<Name, IndexedBook>,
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
            by_key: BTreeMap::new(),
            full: BTreeMap::new(),
            clocks,
        };
        for (slot, cell) in market.cells().iter().enumerate() {
            index.update(slot, cell);
        }
        index
    }

    fn update(&mut self, slot: usize, cell: &Cell) {
        let name = (cell.origin.clone(), scoped_key(cell.listing.id()));
        let full_ns = cell.book.as_ref().map(|book| book.updated_at.monotonic_ns);
        let prior = self.books.get(&name).and_then(|row| row.full_ns);
        if prior != full_ns {
            if let Some(old) = prior {
                self.full.remove(&(old, slot));
            }
            if let Some(now) = full_ns {
                self.full.insert((now, slot), name.1.clone());
            }
        }
        if cell.book.is_none() && cell.top.is_none() {
            self.books.remove(&name);
            if let Some(slots) = self.by_key.get_mut(&name.1) {
                slots.remove(&slot);
                if slots.is_empty() {
                    self.by_key.remove(&name.1);
                }
            }
            return;
        }
        if let Some(current) = self.books.get_mut(&name) {
            // Slot identity is stable within a market. A publication changes
            // the levels and their touch, not the listing's reverse incidence.
            debug_assert_eq!(current.slot, slot);
            current.levels.take();
            current.touch.take();
            current.full_ns = full_ns;
            return;
        }
        self.by_key.entry(name.1.clone()).or_default().insert(slot);
        self.books.insert(
            name,
            IndexedBook {
                slot,
                levels: OnceLock::new(),
                touch: OnceLock::new(),
                full_ns,
            },
        );
    }

    /// Rewards require actual full depth within the resting window. A
    /// sibling on the same socket cannot refresh the score of this book.
    pub(in crate::outcome) fn current_full(&self, at: u64) -> impl Iterator<Item = (&Key, usize)> {
        use std::ops::Bound::{Excluded, Included, Unbounded};
        let start = match at.checked_sub(super::validity_ns(false)) {
            Some(expired) => Excluded((expired, usize::MAX)),
            None => Unbounded,
        };
        self.full.range((start, Included((at, usize::MAX))))
            .filter(move |((ns, _), _)| super::current_at(*ns, at, false).is_ok())
            .map(|((_, slot), key)| (key, *slot))
    }

    pub(in crate::outcome) fn slots(&self, listing: &Key) -> impl Iterator<Item = usize> + '_ {
        self.by_key.get(listing).into_iter().flatten().copied()
    }

    pub fn touch(
        &self,
        market: &Market,
        key: &Name,
    ) -> Option<&(Option<Q>, Option<Q>)> {
        let entry = self.books.get(key)?;
        Some(entry.touch.get_or_init(|| {
            let cell = &market.cells()[entry.slot];
            let (bids, asks) = match (&cell.book, &cell.top) {
                (Some(book), _) => (&book.bids, &book.asks),
                (None, Some(top)) => (&top.bids, &top.asks),
                (None, None) => unreachable!("retired cell in frozen market"),
            };
            (
                bids.first().map(|level| level.price),
                asks.first().map(|level| level.price),
            )
        }))
    }

    /// The same immutable depth the menu reads, including quantities
    /// behind the touch. The next update replaces both ladders together.
    pub(in crate::outcome) fn displayed(&self, market: &Market, key: &Name) -> Option<&Levels> {
        let entry = self.books.get(key)?;
        Some(entry.levels.get_or_init(|| {
            let cell = &market.cells()[entry.slot];
            let (bids, asks) = match (&cell.book, &cell.top) {
                (Some(book), _) => (&book.bids, &book.asks),
                (None, Some(top)) => (&top.bids, &top.asks),
                (None, None) => unreachable!("retired cell in frozen market"),
            };
            (bids.iter().collect(), asks.iter().collect())
        }))
    }

    pub fn observed(&self, key: &Name) -> Option<u64> {
        self.clocks.observed(key)
    }
}

/// One drain per linked cut. Keep changes until a menu actually consumes
/// them, including across unfunded cuts and failed builds.
#[derive(Default)]
pub struct BookChanges {
    index: Option<Arc<BookIndex>>,
}

impl BookChanges {
    pub fn freeze(
        &mut self,
        market: &Market,
        menus: &mut MenuState,
        slots: &BTreeSet<usize>,
        clocks: Arc<view::market::MarketClocks>,
    ) -> Arc<BookIndex> {
        menus.pending_series.extend(clocks.changed_series().iter().cloned());
        if let Some(index) = self.index.as_mut().and_then(Arc::get_mut) {
            index.clocks = clocks;
            for &slot in slots {
                index.update(slot, &market.cells()[slot]);
            }
        } else {
            self.index = Some(Arc::new(BookIndex::build(market, clocks)));
        }
        menus.pending_books.extend(slots);
        Arc::clone(self.index.as_ref().expect("frozen market"))
    }
}

use crate::markout::{cash::Venue, Fold};
use exact::{
    instant::UtcInstant,
    num::{PosQ, Q},
};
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
    pub accounts: Result<AccountCourses, String>,
    retry_body: bool,
    pub settlement: Option<Arc<super::Settlement>>,
    readers: Vec<Key>,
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

    /// Each cell has one worker. Invalidations run before workers start.
    pub fn bind(
        &self,
        resolver: &mut view::ListingResolver<'_>,
        origin: &str,
        agreement: &super::Agreement,
        bankroll: &super::BankrollState,
        at: &UtcInstant,
        compiler: &mut super::Compiler,
    ) -> Result<&Binding, String> {
        if let Some(binding) = self.0.get() {
            return Ok(binding);
        }
        let view = resolver.view();
        // Resolve once at this immutable cut. Only the checked pair may
        // skip the foreign-listing comparison in compile_tracking.
        let (current, _) = reading::outcome::CurrentListing::from_batch(resolver, agreement)
            .ok_or("book: no listing declaration")?;
        let listing = current.listing();
        let eligible = bankroll
            .pools
            .iter()
            .filter(|p| p.origin == origin)
            .map(|p| p.account.as_str());
        let accounts = intake::clearing::clearing_accounts(view, origin, listing, at, eligible)
            .map_err(|reason| format!("book: {reason}"));
        let resolve = |account: &str| -> Result<Course, String> {
            let (venue, lot, tick, units, admits_sell) =
                Fold::venue_for(view, origin, listing, Some(account), at)
                    .map_err(|e| format!("book: venue terms: {e}"))?;
            let venue = venue.map_err(|e| format!("book: venue terms: {e}"))?;
            Ok(Course {
                venue: Arc::new(venue),
                lot,
                tick,
                units,
                admits_sell,
                plans: Arc::default(),
            })
        };
        let mut settlement = None;
        let mut retry_body = false;
        let accounts = accounts.map(|selected| {
            let mut courses: AccountCourses = selected.into_iter()
                .map(|a| (a.to_owned(), resolve(a)))
                .collect();
            let claim = |course: &Result<Course, String>| {
                matches!(course, Ok(c) if matches!(&*c.venue, Venue::Claim(_)))
            };
            if courses.iter().any(|(_, course)| claim(course)) {
                match current.compile(compiler, &mut |_| retry_body = true) {
                    Ok(s) => settlement = Some(Arc::new(s)),
                    Err(reason) => {
                        for (_, course) in &mut courses {
                            if claim(course) {
                                *course = Err(format!("book: settlement terms: {reason}"));
                            }
                        }
                    }
                }
            }
            courses
        });
        // Rejected routes read the same declarations and ancestors. Register
        // them so a new account, term or previously absent parent wakes them.
        // Dependency traversal follows both parent declarations and
        // parent listings, even when inheritance masks one of them.
        let mut readers: Vec<_> = view
            .agreement_lineage(agreement)
            .iter()
            .map(|a| scoped_key(a.id()))
            .collect();
        readers.push(scoped_key(listing.constituting_source.id()));
        for param in &listing.params {
            if let super::ParamValue::Source { source } = &param.value {
                readers.push(scoped_key(source.id()));
            }
        }
        readers.sort();
        readers.dedup();
        Ok(self.0.get_or_init(|| Binding {
            listing: Arc::new(current.into_listing()),
            accounts,
            retry_body,
            settlement,
            readers,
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
            || (!self.changed.is_empty() && binding.readers.iter().any(|r| self.changed.contains(r)))
        {
            return None;
        }
        Some(row)
    }
}

#[derive(PartialEq, Eq)]
struct ApplicableTerm {
    term: view::VenueTermRecord,
    records: Vec<exact::num::Mag>,
    at_issue: bool,
    at_ledger: bool,
}

#[derive(Default)]
pub struct MenuState {
    pub(super) layout: super::layout::Cache,
    pub(super) directory: super::directory::Directory,
    pub(super) worlds: super::super::world::WorldCache,
    pub(super) depth: view::liquidity::DepthIndex,
    // Directory work is consumed on each warm step. Depth and prediction
    // retain the union of all publications until a successful menu cut.
    pending_books: BTreeSet<usize>,
    pending: BTreeSet<usize>,
    pending_series: BTreeSet<(Key, Key)>,
    pending_listings: BTreeSet<Key>,
    lost_parent: bool,
    roster: BTreeMap<Name, Roster>,
    exposed: BTreeSet<Name>,
    prior: Vec<Option<Arc<super::WorldDomain>>>,
    delta: MenuDelta,
    pub(super) admitted: super::admission::History,
    pub(super) courses: Vec<Courses>,
    pub(super) solicited: Solicited,
    readers: BTreeMap<Key, BTreeSet<usize>>,
    by_account: BTreeMap<(String, String), BTreeSet<usize>>,
    recourse: BTreeSet<(String, String, view::state::AccountKey)>,
    retry: BTreeSet<usize>,
    pub(super) funding: super::scope::Funding,
    terms: BTreeMap<String, Vec<ApplicableTerm>>,
    cut: Option<u64>,
    accounts: BTreeSet<(String, String)>,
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

struct Roster {
    agreement: super::Agreement,
    exposed: bool,
    accounts: Vec<AccountReach>,
}

struct AccountReach {
    principal: Option<super::OrderReach>,
    reach: Option<super::OrderReach>,
    funding: Option<Arc<()>>,
    plans: Arc<super::plan::Plans>,
    settlement: Option<Arc<super::Settlement>>,
    bid: Option<Q>,
    ask: Option<Q>,
    buy: bool,
    sell: bool,
}

impl AccountReach {
    fn matches(&self, m: &super::LiveBook) -> bool {
        Arc::ptr_eq(&self.plans, &m.plans)
            && self.bid.as_ref() == m.bids.first().map(|level| &level.price)
            && self.ask.as_ref() == m.asks.first().map(|level| &level.price)
            && self.buy == m.admits_buy
            && self.sell == m.admits_sell
            && self.settlement.as_ref().map(|s| &s.asset) == m.settlement.as_ref().map(|s| &s.asset)
    }
}

impl MenuState {
    /// The first unprocessed monotonic book boundary and UTC lifecycle change.
    pub fn next_deadline(&self) -> (Option<u64>, Option<u64>) {
        self.directory.next_deadline()
    }

    pub(super) fn inventory(
        &mut self,
        view: &view::Folded,
        now: &UtcInstant,
        bankroll: &super::BankrollState,
    ) -> Arc<super::PortfolioInventory> {
        let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some().then(std::time::Instant::now);
        let mut reached = 0;
        let mut reused = 0;
        let mut principal_time = std::time::Duration::ZERO;
        let exposed: BTreeSet<_> = bankroll
            .holdings
            .iter()
            .map(|h| (h.origin.clone(), h.holding.listing.clone()))
            .chain(
                bankroll
                    .working_orders
                    .iter()
                    .map(|w| (w.origin.clone(), scoped_key(w.listing.id()))),
            )
            .collect();
        let mut changes = Vec::new();
        let mut affected = self.directory.take_changes();
        if std::mem::take(&mut self.directory.rebased) {
            affected.extend(self.roster.keys().cloned());
        }
        affected.extend(exposed.symmetric_difference(&self.exposed).cloned());
        self.exposed = exposed;
        for name in affected {
            let active = self.directory.active(&name);
            let Some(first) = active.clone().next() else {
                if let Some(old) = self.roster.remove(&name) {
                    for account in &old.accounts {
                        account.plans.invalidate();
                    }
                    changes.push((name.0, old.agreement, Vec::new()));
                }
                continue;
            };
            let held = self.exposed.contains(&name);
            let prior = self.roster.get(&name).filter(|old| old.exposed == held);
            let accounts: Vec<_> = active.enumerate().map(|(i, m)| {
                let funding = self.funding.account(&m.origin, &m.account);
                let existing = prior.and_then(|old| old.accounts.get(i))
                    .filter(|a| a.matches(m) && a.funding.as_ref().zip(funding)
                        .is_some_and(|(a, b)| Arc::ptr_eq(a, b)));
                let principal = match existing {
                    Some(old) => {
                        reused += 1;
                        old.principal.clone()
                    }
                    None if held => None,
                    None => {
                        let begin = profile.map(|_| std::time::Instant::now());
                        let result = super::principal_reach(m, bankroll);
                        if let Some(begin) = begin {
                            principal_time += begin.elapsed();
                        }
                        reached += 1;
                        result
                    }
                };
                AccountReach {
                    funding: funding.cloned(),
                    reach: principal.as_ref().map(|p| super::executable_reach(m, p)),
                    principal,
                    plans: m.plans.clone(),
                    settlement: m.settlement.clone(),
                    bid: m.bids.first().map(|level| level.price.clone()),
                    ask: m.asks.first().map(|level| level.price.clone()),
                    buy: m.admits_buy,
                    sell: m.admits_sell,
                }
            }).collect();
            // Depth consumes the agreement and reaches. The independent
            // slot, term, mirror and reservation feeds still reach snapshot.
            if !prior.is_some_and(|old| old.agreement == first.agreement
                && old.accounts.iter().map(|a| &a.reach).eq(accounts.iter().map(|a| &a.reach)))
            {
                let reaches = accounts.iter().map(|a| a.reach.clone()).collect();
                changes.push((name.0.clone(), first.agreement.clone(), reaches));
            }
            self.roster.insert(
                name.clone(),
                Roster {
                    agreement: first.agreement.clone(),
                    exposed: held,
                    accounts,
                },
            );
        }
        let snapshot = std::time::Instant::now();
        let inventory = self.depth.snapshot(&view.view, &view.market, now, &self.pending, changes);
        if let Some(begin) = profile {
            eprintln!("reach {}", serde_json::json!({
                "cut": view.cut_u64(), "visited": reused + reached, "unchanged": reused,
                "recomputed": reached, "principal": principal_time.as_secs_f64(),
                "roster": (snapshot - begin).as_secs_f64(), "snapshot": snapshot.elapsed().as_secs_f64(),
            }));
        }
        // A mirror, standing reservation or authority change can replace a
        // native route even if this listing received no price update.
        for name in self.depth.changed_books() {
            self.directory.clear_routes(name);
        }
        inventory
    }

    pub fn delta(&self) -> &MenuDelta {
        &self.delta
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
        // Stable coordinates need no key allocation or index mutation.
        // On movement collect just the displaced domains, then match by
        // claim identity before reporting a semantic edit to prediction.
        let mut displaced = BTreeMap::new();
        let mut incoming = Vec::new();
        for (scope, menu) in menus.iter().enumerate() {
            if menu.cut != cut || menu.at != issued || menu.now != now {
                self.lost_parent = true;
                return Err("menu publication has inconsistent cut or clock".into());
            }
            let domain = &menu.domain;
            let prior = self.prior.get(scope).and_then(Option::as_ref);
            if !self.lost_parent && prior.is_some_and(|old| same_domain(old, domain)) {
                continue;
            }
            if prior.is_some() || !domain.claims.is_empty() {
                incoming.push(scope);
            }
        }
        for scope in incoming.iter().copied().chain(menus.len()..self.prior.len()) {
            if let Some(old) = self.prior.get_mut(scope).and_then(Option::take) {
                let first = &old.claims[0];
                displaced.insert((first.origin.clone(), first.listing.clone()), old);
            }
        }
        self.prior.resize_with(menus.len(), || None);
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
        self.delta = MenuDelta {
            issued: Some(issued),
            parent: (self.delta.revision != 0 && !self.lost_parent).then_some(self.delta.cut),
            changed_series: std::mem::take(&mut self.pending_series),
            changed_listings: std::mem::take(&mut self.pending_listings),
            cut,
            revision,
            changed_slots: std::mem::take(&mut self.pending),
            changed_claims: changed,
            positions,
        };
        self.lost_parent = false;
        Ok(())
    }

    pub(super) fn changed_books(
        &mut self,
        view: &view::Folded,
        index: &BookIndex,
        at: view::Stamp,
    ) -> BTreeSet<usize> {
        *self.invalidated.0.entry("books").or_default() += self.pending_books.len();
        let dirty = self.directory.advance(view, index, &self.pending_books, at);
        if self.pending.is_empty() {
            self.pending = std::mem::take(&mut self.pending_books);
        } else {
            self.pending.extend(std::mem::take(&mut self.pending_books));
        }
        dirty
    }

    pub(super) fn register(&mut self, market: &Market, slots: Vec<usize>) {
        for slot in slots {
            let Some(binding) = self.courses[slot].0.get() else {
                self.directory.dirty.insert(slot);
                continue;
            };
            if binding.retry_body {
                // A missing body can arrive outside the receipt stream.
                self.retry.insert(slot);
            }
            for key in &binding.readers {
                self.readers.entry(key.clone()).or_default().insert(slot);
            }
            let origin = &market.cells()[slot].origin;
            if let Ok(courses) = &binding.accounts {
                for (account, _) in courses {
                    self.by_account.entry((origin.clone(), account.clone()))
                        .or_default().insert(slot);
                }
            }
        }
    }

    fn retire(&mut self, market: &Market, slot: usize) {
        self.directory.dirty.insert(slot);
        let Some(binding) = self.courses[slot].0.take() else {
            return;
        };
        for key in binding.readers {
            if let Some(readers) = self.readers.get_mut(&key) {
                readers.remove(&slot);
                if readers.is_empty() {
                    self.readers.remove(&key);
                }
            }
        }
        if let Ok(courses) = binding.accounts {
            for (account, _) in courses {
                let key = (market.cells()[slot].origin.clone(), account);
                if let Some(slots) = self.by_account.get_mut(&key) {
                    slots.remove(&slot);
                    if slots.is_empty() {
                        self.by_account.remove(&key);
                    }
                }
            }
        }
    }

    pub(super) fn advance(
        &mut self,
        view: &view::Folded,
        bankroll: &super::BankrollState,
        issued: &UtcInstant,
        index: &BookIndex,
    ) -> Result<(), String> {
        // Public payout selects schedules at the ledger clock. Execution
        // terms use the overlay clock. Either interval boundary matters.
        let ledger = view.current_utc().ok_or("market without a custody clock")?;
        let mut terms = BTreeMap::<String, Vec<ApplicableTerm>>::new();
        for term in view.all_structural_venue_terms() {
            terms
                .entry(term.origin.clone())
                .or_default()
                .push(ApplicableTerm {
                    term: term.clone(),
                    records: view.venue_term_records(&term.origin, &term.id).to_vec(),
                    at_issue: view::terms::is_term_active_at(term, issued),
                    at_ledger: view::terms::is_term_active_at(term, &ledger),
                });
        }
        let accounts: BTreeSet<_> = bankroll
            .pools
            .iter()
            .map(|pool| (pool.origin.clone(), pool.account.clone()))
            .collect();
        let recourse: BTreeSet<_> = view
            .accounts()
            .values()
            .flat_map(|ledger| {
                ledger
                    .recourse
                    .iter()
                    .map(|key| (ledger.origin.clone(), ledger.account.clone(), key.clone()))
            })
            .collect();
        let mut origins = BTreeSet::new();
        for (origin, _) in accounts.symmetric_difference(&self.accounts) {
            origins.insert(origin.clone());
        }
        for (origin, _, _) in recourse.symmetric_difference(&self.recourse) {
            origins.insert(origin.clone());
        }
        self.recourse = recourse;
        self.invalidated = Default::default();
        let mut invalid = std::mem::take(&mut self.retry);
        self.invalidated.0.insert("retry", invalid.len());
        let dirty_before = self.directory.dirty.len();
        // No previous directory means no dependency readers. The full
        // current book image seeds the first publication, just as after
        // restoration. Only a linked cut needs the intervening edits.
        if let Some((first, changes)) = self.cut.and_then(|first| {
            view.menu_changes_since(first).map(|changes| (first, changes))
        }) {
            self.pending_listings.extend(changes.listings.iter().cloned());
            for key in changes.lifecycle.iter().chain(&changes.listings) {
                self.directory.dirty.extend(index.slots(key));
            }
            self.invalidated.0.insert("changes", self.directory.dirty.len() - dirty_before);
            let invalid_before = invalid.len();
            for key in changes
                .listings
                .iter()
                .chain(&changes.agreements)
                .chain(&changes.sources)
            {
                if !self.solicited.rows.is_empty() {
                    self.solicited.changed.insert(key.clone());
                }
                if let Some(slots) = self.readers.get(key) {
                    invalid.extend(slots);
                }
            }
            for (origin, account) in &accounts {
                if view.account_terms_changed_since(origin, account, first) {
                    origins.insert(origin.clone());
                }
            }
            for origin in self.terms.keys().chain(terms.keys()) {
                if self.terms.get(origin) != terms.get(origin) {
                    origins.insert(origin.clone());
                }
            }
            if !changes.sources.is_empty() {
                for (origin, rules) in &terms {
                    if rules
                        .iter()
                        .flat_map(|r| r.term.contract_citations())
                        .any(|citation| {
                            changes
                                .sources
                                .contains(&scoped_key(citation.version.source.id()))
                        })
                    {
                        origins.insert(origin.clone());
                    }
                }
            }
            if !self.solicited.rows.is_empty() {
                self.solicited.origins.extend(origins.iter().cloned());
            }
            self.invalidated.0.insert("readers", invalid.len() - invalid_before);
            let invalid_before = invalid.len();
            for origin in &origins {
                if let Some(slots) = self.directory.by_origin.get(origin) {
                    invalid.extend(slots);
                }
            }
            self.invalidated.0.insert("origins", invalid.len() - invalid_before);
            self.invalidated.1 = origins;
            for slot in invalid {
                self.retire(&view.market, slot);
            }
        } else {
            self.directory = super::directory::Directory::default();
            self.lost_parent = true;
            self.courses.clear();
            self.solicited = Solicited::default();
            self.readers.clear();
            self.by_account.clear();
        }
        // Account membership changes above re-resolve clearing even for
        // previously unfunded books. A cash edit only changes the reachable
        // levels and funded quantities of books mapped to that account.
        let dirty_before = self.directory.dirty.len();
        for key in self.funding.update(&bankroll.pools) {
            if let Some(slots) = self.by_account.get(&key) {
                self.directory.dirty.extend(slots);
            }
        }
        self.invalidated.0.insert("funding", self.directory.dirty.len() - dirty_before);
        self.accounts = accounts;
        self.terms = terms;
        self.cut = Some(view.cut_u64());
        self.courses
            .resize_with(view.market.cells().len(), Courses::default);
        let removed: Vec<_> = self
            .pending_books
            .iter()
            .copied()
            .filter(|&slot| {
                let cell = &view.market.cells()[slot];
                cell.book.is_none() && cell.top.is_none()
            })
            .collect();
        for slot in removed {
            self.retire(&view.market, slot);
        }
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
    use view::{market::MarketClockIndex, Event, OriginState, Stamp, View};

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
        let publish = |state: &mut MenuState, view: &view::Folded| {
            let at = view.last_stamp().unwrap();
            let index = BookIndex::at(view);
            state.advance(view, &funds, &view.current_utc().unwrap(), &index).unwrap();
            state.changed_books(view, &index, at);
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

    #[test]
    fn refused_clearing_route_wakes_on_new_account_without_another_tick() {
        use crate::outcome::world::{BankrollState, PoolAccount};
        let (fold, _) = crate::markout::tests::coinbase_book();
        let view = fold.folded();
        let listing = fold.view().resolved_listing_by_code("coinbase", "BTC-USD").unwrap();
        let key = scoped_key(listing.agreement.id());
        let books = BookIndex::at(view);
        let slot = books.books[&("coinbase".to_owned(), key.clone())].slot;
        let now = fold.view().current_utc().unwrap();
        let mut compiler = reading::outcome::Compiler::default();
        let mut state = MenuState::default();
        let delivery = intake::forecast::delivery(fold.view(), &listing).unwrap().unwrap();
        let asset = scoped_key(delivery.exchange.quote.id());
        let mut funds = BankrollState::new(asset.clone(), vec![], vec![], vec![]).unwrap();
        state.advance(view, &funds, &now, &books).unwrap();
        let dirty = state.changed_books(view, &books, fold.view().last_stamp().unwrap());
        assert!(dirty.contains(&slot));
        let binding = state.courses[slot].bind(
            &mut fold.view().listing_resolver(), "coinbase", &listing.agreement, &funds, &now, &mut compiler,
        ).unwrap();
        assert!(matches!(&binding.accounts, Err(reason) if reason == "book: no eligible clearing account"));
        state.register(&view.market, vec![slot]);
        assert!(state.retry.is_empty());
        assert!(state.readers[&key].contains(&slot));
        state.advance(view, &funds, &now, &books).unwrap();
        assert!(state.courses[slot].compiled());
        funds.pools.push(PoolAccount {
            origin: "coinbase".into(), account: "account".into(), asset,
            available_cash: Q::one(), maintenance_floor: Q::zero(), numeraire_rate: Q::one(),
        });
        state.advance(view, &funds, &now, &books).unwrap();
        assert!(!state.courses[slot].compiled());
        let rebound = state.courses[slot].bind(
            &mut fold.view().listing_resolver(), "coinbase", &listing.agreement, &funds, &now, &mut compiler,
        ).unwrap();
        let accounts = rebound.accounts.as_ref().unwrap();
        assert_eq!(accounts.len(), 1);
        assert_eq!(accounts[0].0, "account");
        assert!(accounts[0].1.is_ok());
    }

    #[test]
    fn solicited_course_follows_listing_readers_and_eligibility_without_a_public_slot() {
        use crate::outcome::world::{BankrollState, PoolAccount};
        let (mut fold, _) = crate::markout::tests::coinbase_book();
        let listing = fold.view().resolved_listing_by_code("coinbase", "BTC-USD").unwrap();
        let key = ("coinbase".to_owned(), scoped_key(listing.agreement.id()));
        let delivery = intake::forecast::delivery(fold.view(), &listing).unwrap().unwrap();
        let asset = scoped_key(delivery.exchange.quote.id());
        let mut funds = BankrollState::new(asset.clone(), vec![], vec![], vec![]).unwrap();
        let mut state = MenuState::default();
        let advance = |state: &mut MenuState, fold: &intake::Fold, funds: &BankrollState| {
            let view = fold.folded();
            state.advance(view, funds, &view.current_utc().unwrap(), &BookIndex::at(view)).unwrap();
        };
        let compile = |fold: &intake::Fold, funds: &BankrollState| {
            let courses = Box::<Courses>::default();
            courses.bind(
                &mut fold.view().listing_resolver(), "coinbase", &listing.agreement, funds,
                &fold.view().current_utc().unwrap(), &mut reading::outcome::Compiler::default(),
            ).unwrap();
            assert!(courses.reusable());
            courses
        };
        advance(&mut state, &fold, &funds);
        state.solicited.rows.insert(key.clone(), compile(&fold, &funds));
        advance(&mut state, &fold, &funds);
        let retained = state.solicited.take(&key).unwrap();
        assert!(retained.0.get().unwrap().accounts.is_err());
        state.solicited.rows.insert(key.clone(), retained);
        funds.pools.push(PoolAccount {
            origin: key.0.clone(), account: "account".into(), asset,
            available_cash: Q::one(), maintenance_floor: Q::zero(), numeraire_rate: Q::one(),
        });
        advance(&mut state, &fold, &funds);
        assert!(state.solicited.take(&key).is_none());
        state.solicited = Solicited::default();
        let rebound = compile(&fold, &funds);
        assert!(rebound.0.get().unwrap().accounts.is_ok());
        state.solicited.rows.insert(key.clone(), rebound);
        let cut = fold.view().cut_u64();
        let at = fold.view().last_stamp().unwrap();
        fold.folded_mut().apply(cut, at, &Event::ListingDeclared {
            listing: listing.agreement.clone(),
            constituting_source: listing.constituting_source.clone(),
            params: Vec::new(),
            legs: Vec::new(),
        });
        // Restating the same source with no new terms is a no-op.
        advance(&mut state, &fold, &funds);
        assert!(!fold.view().menu_changes_since(cut).unwrap().listings.contains(&key.1));
        let same = state.solicited.take(&key).unwrap();
        state.solicited.rows.insert(key.clone(), same);
        let edited = fold.view().cut_u64();
        fold.folded_mut().apply(edited, at, &Event::ListingDeclared {
            listing: listing.agreement.clone(),
            constituting_source: exact::name::Source::of(Scoped::of(b"source", b"revised product terms")),
            params: Vec::new(),
            legs: Vec::new(),
        });
        assert!(fold.view().menu_changes_since(edited).unwrap().listings.contains(&key.1));
        advance(&mut state, &fold, &funds);
        advance(&mut state, &fold, &funds);
        assert!(state.solicited.take(&key).is_none());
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
        let mut changes = BookChanges::default();
        let mut clocks = MarketClockIndex::default();
        let mut menus = MenuState::default();
        let mut freeze = |market: &mut Market, cut| {
            let changed = market.take_changed_slots();
            let clock = clocks.freeze(market, cut, &changed);
            let frozen = changes.freeze(market, &mut menus, &changed, clock);
            let cold = view::market::MarketClocks::at(market, cut);
            let rebuilt = BookIndex::build(market, frozen.clocks.clone());
            assert_eq!(frozen.by_key, rebuilt.by_key);
            assert_eq!(frozen.full, rebuilt.full);
            for at in [0, cut, cut + super::super::validity_ns(false)] {
                let expected = market.cells().iter().enumerate().filter_map(|(slot, cell)| {
                    let book = cell.book.as_ref()?;
                    super::super::current_at(book.updated_at.monotonic_ns, at, false)
                        .is_ok().then(|| (scoped_key(cell.listing.id()), slot))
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
                    .map(|pair| BookLevel {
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
            let mut advance = |market: &Market, index: &BookIndex, slots: BTreeSet<usize>, ns| {
                let view = view::Folded { view: View::new(), market: market.clone() };
                directory.advance(&view, index, &slots, Stamp { wall_ns: ns, monotonic_ns: ns })
            };
            assert!(advance(&market, &first, BTreeSet::new(), 4_000_000_001).contains(&slot));
            assert!(advance(&market, &first, BTreeSet::new(), 5_000_000_000).is_empty());
            // The book's clock passing its immediate window rebuilds nothing: each leg
            // carries its book's clock and the valuation judges its age.
            assert!(advance(&market, &first, BTreeSet::new(), 6_000_000_000).is_empty());
            assert!(first.touch(&market, &key).unwrap().0.is_some());
            assert_eq!(first.clocks.continuity(&key), (stream != 0).then_some((stream, 0)));
            let sibling = apply(&mut market, &other, 7, 10_000_000_000);
            let next = freeze(&mut market, 10_000_000_001);
            assert_eq!(first.observed(&key), Some(4_000_000_000));
            let sibling_slot = next.books[&sibling].slot;
            assert_eq!(next.current_full(10_000_000_000).collect::<Vec<_>>(), vec![(&sibling.1, sibling_slot)]);
            assert_eq!(next.current_full(4_000_000_000).collect::<Vec<_>>(), vec![(&key.1, slot)]);
            assert!(next.current_full(9_000_000_000).next().is_none());
            // A sibling's publication refreshes the book's clock without rebuilding it.
            let dirty = advance(&market, &next, BTreeSet::from([sibling_slot]), 10_000_000_001);
            assert!(dirty.contains(&sibling_slot) && !dirty.contains(&slot));
            assert!(advance(&market, &next, BTreeSet::new(), 11_000_000_000).is_empty());
            assert!(advance(&market, &next, BTreeSet::new(), 12_000_000_000).is_empty());
            let observed = next.observed(&key).unwrap();
            assert_eq!(
                super::super::current_at(observed, 10_500_000_000, true).is_ok(),
                stream != 0
            );
            assert!(super::super::current_at(observed, 12_000_000_000, true).is_err());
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
            assert!(renewal.touch(&market, &key).unwrap().0.is_some());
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
            assert!(retired.touch(&market, &key).is_none());
        }
    }
}
