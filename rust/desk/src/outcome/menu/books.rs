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
    stream: u64,
    stamp: u64,
}

#[derive(Default)]
pub struct BookIndex {
    pub(super) books: BTreeMap<Name, IndexedBook>,
    // Include the slot so simultaneous stamps survive removal of one member.
    streams: BTreeMap<String, BTreeMap<u64, BTreeSet<(u64, usize)>>>,
}

impl BookIndex {
    pub fn at(market: &Market) -> Self {
        let mut index = Self::default();
        for (slot, cell) in market.cells().iter().enumerate() {
            index.update(slot, cell);
        }
        index
    }

    fn update(&mut self, slot: usize, cell: &Cell) {
        let name = (cell.origin.clone(), scoped_key(cell.listing.id()));
        if let Some(old) = self.books.remove(&name) {
            if old.stream != 0 {
                let streams = self.streams.get_mut(&cell.origin).expect("indexed origin");
                let members = streams.get_mut(&old.stream).expect("indexed stream");
                members.remove(&(old.stamp, old.slot));
                if members.is_empty() {
                    streams.remove(&old.stream);
                }
                if streams.is_empty() {
                    self.streams.remove(&cell.origin);
                }
            }
        }
        let (stream, stamp) = match (&cell.book, &cell.top) {
            (Some(book), _) => (book.stream_id, book.updated_at.monotonic_ns),
            (None, Some(top)) => (top.stream_id, top.updated_at.monotonic_ns),
            (None, None) => return,
        };
        if stream != 0 {
            self.streams
                .entry(cell.origin.clone())
                .or_default()
                .entry(stream)
                .or_default()
                .insert((stamp, slot));
        }
        self.books.insert(
            name,
            IndexedBook {
                slot,
                stream,
                stamp,
                levels: OnceLock::new(),
                touch: OnceLock::new(),
            },
        );
    }

    pub(super) fn arrival(&self, origin: &str, book: &IndexedBook) -> u64 {
        if book.stream == 0 {
            return book.stamp;
        }
        self.streams[origin][&book.stream]
            .last()
            .expect("live stream")
            .0
    }

    pub(in crate::outcome) fn touch(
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

    pub fn observed(&self, key: &Name) -> Option<u64> {
        self.books.get(key).map(|book| self.arrival(&key.0, book))
    }
}

/// One drain per linked cut. Keep changes until a menu actually consumes
/// them, including across unfunded cuts and failed builds.
#[derive(Default)]
pub struct BookChanges {
    index: Option<Arc<BookIndex>>,
}

impl BookChanges {
    pub fn freeze(&mut self, market: &mut Market, menus: &mut MenuState) -> Arc<BookIndex> {
        let slots = market.take_changed_slots();
        if let Some(index) = self.index.as_mut().and_then(Arc::get_mut) {
            for &slot in &slots {
                index.update(slot, &market.cells()[slot]);
            }
        } else if self.index.is_none() || !slots.is_empty() {
            self.index = Some(Arc::new(BookIndex::at(market)));
        }
        menus.pending.extend(slots);
        Arc::clone(self.index.as_ref().expect("frozen market"))
    }
}

use crate::markout::{cash::Venue, Fold};
use exact::{
    instant::UtcInstant,
    num::{PosQ, Q},
};
use view::{Listing, View};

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

struct Binding {
    origin: String,
    listing: Arc<Listing>,
    accounts: BTreeMap<String, Course>,
}

impl Binding {
    fn matches(&self, current: &Listing) -> bool {
        let old = &self.listing;
        old.agreement == current.agreement
            && old.constituting_source == current.constituting_source
            && old.params == current.params
            && old.legs == current.legs
            && old.records == current.records
            && old.obligations == current.obligations
    }
}

#[derive(Default)]
pub(super) struct Courses(std::sync::Mutex<Option<Binding>>);

impl Courses {
    pub fn resolve(
        &self,
        view: &View,
        origin: &str,
        listing: &Arc<Listing>,
        account: &str,
        at: &UtcInstant,
    ) -> Result<Course, String> {
        let mut prior = self.0.lock().map_err(|_| "book terms poisoned")?;
        if prior
            .as_ref()
            .is_none_or(|old| old.origin != origin || !old.matches(listing))
        {
            *prior = Some(Binding {
                origin: origin.to_owned(),
                listing: listing.clone(),
                accounts: BTreeMap::new(),
            });
        }
        let binding = prior.as_mut().expect("bound listing");
        if let Some(course) = binding.accounts.get(account) {
            return Ok(course.clone());
        }
        let (venue, lot, tick, units, admits_sell) =
            Fold::venue_for(view, origin, listing, Some(account), at)
                .map_err(|e| format!("book: venue terms: {e}"))?;
        let venue = venue.map_err(|e| format!("book: venue terms: {e}"))?;
        let course = Course {
            venue: Arc::new(venue),
            lot,
            tick,
            units,
            admits_sell,
            plans: Arc::default(),
        };
        // A delivery also reads current source revisions in forecast::delivery.
        // Recheck those proofs on every cut. Claim proofs are independently
        // rebound by Compiler::compile, including on a terms hit.
        if matches!(&*course.venue, Venue::Claim(_)) {
            binding.accounts.insert(account.to_owned(), course.clone());
        }
        Ok(course)
    }
}

#[derive(Default)]
pub struct MenuState {
    pub(super) worlds: super::super::world::WorldCache,
    pub(super) depth: view::liquidity::DepthIndex,
    pending: BTreeSet<usize>,
    roster: BTreeMap<Name, Roster>,
    depth_funding: Arc<[super::super::world::PoolAccount]>,
    prior: BTreeMap<Name, super::WorldDomain>,
    delta: MenuDelta,
    pub(super) courses: Vec<Courses>,
    pub(super) funding: Arc<[super::super::world::PoolAccount]>,
    terms: Vec<(view::VenueTermRecord, bool, bool)>,
    cut: u64,
    accounts: BTreeSet<(String, String)>,
}

/// Delta against the previous successful menu compilation, even if several
/// overlays were drained or the custody cut did not advance.
#[derive(Default)]
pub struct MenuDelta {
    pub parent: Option<u64>,
    pub cut: u64,
    pub revision: u64,
    pub changed_slots: BTreeSet<usize>,
    pub changed_claims: BTreeSet<Name>,
}

fn same_claim(left: &super::ClaimEntry, right: &super::ClaimEntry) -> bool {
    let a = &left.settlement;
    let b = &right.settlement;
    left.origin == right.origin
        && left.listing == right.listing
        && left.admits_void_refund == right.admits_void_refund
        && left.close == right.close
        && a.asset == b.asset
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
    plans: Arc<super::plan::Plans>,
    settlement: Option<Arc<super::Settlement>>,
    bids: Arc<[BookLevel]>,
    asks: Arc<[BookLevel]>,
    buy: bool,
    sell: bool,
}

impl AccountReach {
    fn matches(&self, m: &super::LiveBook) -> bool {
        Arc::ptr_eq(&self.plans, &m.plans)
            && Arc::ptr_eq(&self.bids, &m.bids)
            && Arc::ptr_eq(&self.asks, &m.asks)
            && self.buy == m.admits_buy
            && self.sell == m.admits_sell
            && self.settlement.as_ref().map(|s| &s.asset) == m.settlement.as_ref().map(|s| &s.asset)
    }
}

impl MenuState {
    pub(super) fn inventory(
        &mut self,
        view: &view::Folded,
        now: &UtcInstant,
        bankroll: &super::BankrollState,
        by_listing: BTreeMap<Name, Vec<usize>>,
        markets: &[super::LiveBook],
    ) -> Arc<super::PortfolioInventory> {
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
        let changed_funding = !Arc::ptr_eq(&self.depth_funding, &self.funding);
        let mut changes = Vec::new();
        self.roster.retain(|name, old| {
            let retained = by_listing
                .get(name)
                .is_some_and(|ids| ids.iter().any(|&i| markets[i].immediate));
            if !retained {
                changes.push((name.0.clone(), old.agreement.clone(), Vec::new()));
            }
            retained
        });
        for (name, ids) in by_listing {
            let active = ids.iter().map(|&i| &markets[i]).filter(|m| m.immediate);
            let Some(first) = active.clone().next() else {
                continue;
            };
            let held = exposed.contains(&name);
            if !changed_funding
                && self.roster.get(&name).is_some_and(|old| {
                    old.exposed == held
                        && old.accounts.len() == active.clone().count()
                        && old
                            .accounts
                            .iter()
                            .zip(active.clone())
                            .all(|(a, m)| a.matches(m))
                })
            {
                continue;
            }
            let reaches = active
                .clone()
                .map(|m| {
                    if held {
                        None
                    } else {
                        super::order_reach(m, bankroll)
                    }
                })
                .collect();
            let accounts = active
                .map(|m| AccountReach {
                    plans: m.plans.clone(),
                    settlement: m.settlement.clone(),
                    bids: m.bids.clone(),
                    asks: m.asks.clone(),
                    buy: m.admits_buy,
                    sell: m.admits_sell,
                })
                .collect();
            changes.push((name.0.clone(), first.agreement.clone(), reaches));
            self.roster.insert(
                name,
                Roster {
                    agreement: first.agreement.clone(),
                    exposed: held,
                    accounts,
                },
            );
        }
        self.depth_funding = self.funding.clone();
        self.depth
            .snapshot(&view.view, &view.market, now, &self.pending, changes)
    }

    pub fn delta(&self) -> &MenuDelta {
        &self.delta
    }

    pub(super) fn publish(&mut self, menus: &[super::Menu]) -> Result<(), String> {
        let revision = self
            .delta
            .revision
            .checked_add(1)
            .ok_or("menu revision overflow")?;
        let mut changed = BTreeSet::new();
        let mut next = BTreeMap::new();
        let mut mark = |domain: &super::WorldDomain| {
            changed.extend(
                domain
                    .claims
                    .iter()
                    .map(|c| (c.origin.clone(), c.listing.clone())),
            );
        };
        for menu in menus {
            let domain = &menu.domain;
            let Some(first) = domain.claims.first() else {
                continue;
            };
            let key = (first.origin.clone(), first.listing.clone());
            if let Some(old) = self.prior.remove(&key) {
                if old.same_grid(domain)
                    && old.claims.len() == domain.claims.len()
                    && old
                        .claims
                        .iter()
                        .zip(&domain.claims)
                        .all(|(a, b)| same_claim(a, b))
                {
                    next.insert(key, old);
                    continue;
                }
                mark(&old);
            }
            mark(domain);
            next.insert(key, domain.clone());
        }
        for removed in self.prior.values() {
            mark(removed);
        }
        self.prior = next;
        self.delta = MenuDelta {
            parent: (self.delta.revision != 0).then_some(self.delta.cut),
            cut: self.cut,
            revision,
            changed_slots: std::mem::take(&mut self.pending),
            changed_claims: changed,
        };
        Ok(())
    }

    pub(super) fn advance(
        &mut self,
        view: &view::Folded,
        bankroll: &super::BankrollState,
        issued: &UtcInstant,
    ) -> Result<(), String> {
        // Public payout selects schedules at the ledger clock. Execution
        // terms use the overlay clock. Either interval boundary matters.
        let ledger = view.current_utc().ok_or("market without a custody clock")?;
        let terms: Vec<_> = view
            .all_structural_venue_terms()
            .map(|term| {
                (
                    term.clone(),
                    view::terms::is_term_active_at(term, issued),
                    view::terms::is_term_active_at(term, &ledger),
                )
            })
            .collect();
        let accounts: BTreeSet<_> = bankroll
            .pools
            .iter()
            .map(|pool| (pool.origin.clone(), pool.account.clone()))
            .collect();
        if self.cut > view.cut_u64()
            || self.terms != terms
            || self.accounts != accounts
            || accounts
                .iter()
                .any(|(o, a)| view.account_terms_changed_since(o, a, self.cut))
        {
            self.courses.clear();
        }
        if self.funding.as_ref() != bankroll.pools.as_slice() {
            self.funding = bankroll.pools.clone().into();
        }
        self.accounts = accounts;
        self.terms = terms;
        self.cut = view.cut_u64();
        self.courses
            .resize_with(view.market.cells().len(), Courses::default);
        for &slot in &self.pending {
            let cell = &view.market.cells()[slot];
            if cell.book.is_none() && cell.top.is_none() {
                self.courses[slot] = Courses::default();
            }
        }
        Ok(())
    }
}
