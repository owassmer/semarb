//! The tradable projection, maintained on the fold thread. A book enters it when the desk can
//! trade it (its origin has a funded pool, its listing is declared, and it displays a level) or
//! when the desk holds or works its listing. For each book it holds the terms the book's courses
//! bind under, resolved from the ledger view once per change to the declarations they read, and
//! the book's cell as published. The pricing worker binds, compiles and prices from a
//! [`PricingSnapshot`] of it alone, and never reads the view.
//!
//! Resolution here is exactly what [`super::books::Courses`] read from the view before: the
//! current listing, each clearing account's course, the declarations a change to which
//! re-resolves it, and what compiling the listing's settlement reads ([`CompileInput`]). Its
//! invalidation is the directory's former ledger tracking, moved here unchanged.

use super::books::{BookIndex, Course};
use super::{scoped_key, Arc, BTreeMap, BTreeSet, Key};
use crate::markout::{cash::Venue, Fold};
use crate::outcome::world::BankrollState;
use exact::instant::UtcInstant;
use exact::num::Mag;
use reading::outcome::{CompileInput, TermCache};
use view::{market::Cell, state::LifecycleRecord, LifecycleKind, Listing, Stamp, VenueTermRecord};

/// A book: its origin and its listing's scoped key.
pub type Name = (String, Key);

/// Each clearing account's course on a book, or why no account clears it.
pub(super) type Accounts = Result<Vec<(String, Result<Course, String>)>, String>;

/// What binding one book's courses reads from the ledger view at one cut.
pub struct Resolution {
    pub(super) listing: Arc<Listing>,
    pub(super) accounts: Accounts,
    /// What compiling the listing's settlement reads, where any course is a claim.
    pub(super) compile: Option<Result<CompileInput, String>>,
    /// The declarations a change to which re-resolves the book: its agreement's lineage, its
    /// constituting source and every source its parameters cite.
    pub(super) readers: Vec<Key>,
    /// The venue's price grid on the listing for no particular account: what reward anchors read.
    pub(super) grid: Option<crate::outcome::reward::VenueGrid>,
    /// Cached payout asset key derived once from `compile` + `listing` so `Projector::reaches`
    /// never re-walks listing params on every book tick.
    payout_asset: Option<Key>,
}

/// Whether the listing stands open for trading, as the view states it at the cut.
#[derive(Clone, Eq)]
pub(super) struct Standing {
    payout_fixed: bool,
    lifecycle: Option<LifecycleRecord>,
    /// The desk holds the listing.
    pub(super) held: bool,
}

impl PartialEq for Standing {
    fn eq(&self, other: &Self) -> bool {
        self.payout_fixed == other.payout_fixed
            && self.held == other.held
            && self.lifecycle.as_ref().map(|l| (l.kind, &l.effective_at))
                == other.lifecycle.as_ref().map(|l| (l.kind, &l.effective_at))
    }
}

impl Standing {
    fn of(view: &view::Folded, origin: &str, listing: &exact::name::Agreement) -> Self {
        Self {
            payout_fixed: view.payout_fix(listing).is_some(),
            lifecycle: view.lifecycle(origin, listing).cloned(),
            held: view.holds_listing(listing),
        }
    }

    /// Open for trading at `now`: not fixed, and not halted, closed or finalized by then.
    pub(super) fn active(&self, now: &UtcInstant) -> bool {
        if self.payout_fixed {
            return false;
        }
        let Some(rec) = &self.lifecycle else { return true };
        if !matches!(rec.kind, LifecycleKind::Halted | LifecycleKind::Closed | LifecycleKind::Finalized) {
            return true;
        }
        rec.effective_at.as_ref().is_some_and(|eff| eff.ticks_ns().compare(now.ticks_ns()) == exact::num::Cmp::Greater)
    }

    /// The wall-clock nanosecond the lifecycle record takes effect, where it is still ahead.
    pub(super) fn takes_effect_after(&self, wall_ns: u64) -> Option<u64> {
        use exact::num::{Int, Sign};
        let time = self.lifecycle.as_ref()?.effective_at.as_ref()?;
        let Int::Of { sign: Sign::Pos, mag } = time.ticks_ns() else { return None };
        let ticks = mag.as_mag();
        let ns = ticks.limb_at(0);
        (ticks.limb_len() == 1 && ns > wall_ns).then_some(ns)
    }
}

/// One projected book at the snapshot's cut.
pub struct Projected {
    pub(super) slot: usize,
    pub(super) cell: Arc<Cell>,
    pub(super) resolution: Result<Arc<Resolution>, String>,
    pub(super) standing: Standing,
}

/// Everything the pricing worker reads of the ledger and the market at one cut, owned. Each
/// entry is shared with the projector until the projector replaces it, so taking a snapshot
/// costs one pointer per projected book.
pub struct PricingSnapshot {
    pub cut: u64,
    /// `(projector_id, epoch, seq)` for continuous incremental evidence reuse; `(0, 0, 0)` on cold reads.
    pub(crate) snapshot_id: (u64, u64, u64),
    pub(super) books: Arc<BTreeMap<Name, Arc<Projected>>>,
    /// Books whose entry changed since the previous snapshot, entered or left included, with
    /// their market slot.
    pub(in crate::outcome) changed: BTreeMap<Name, usize>,
    /// Non-acting driver books whose cell entered, moved or left since the previous snapshot.
    pub(super) changed_drivers: BTreeSet<Name>,
    /// Listings whose declarations changed since the previous snapshot.
    pub(in crate::outcome) listings: BTreeSet<Key>,
    /// Published series whose clock changed since the previous snapshot.
    pub(super) series: BTreeSet<(Key, Key)>,
    /// Books outside the projection, counted by why.
    pub(super) excluded: BTreeMap<String, u64>,
    pub index: Arc<BookIndex>,
    pub bankroll: Arc<BankrollState>,
    /// Every held or worked listing's terms, whether or not a book shows it.
    pub(super) claims: Arc<BTreeMap<Name, Arc<ClaimTerms>>>,
    /// Every open request for quote at a funded origin, with its listing's terms.
    pub(super) solicitations: Arc<Vec<Arc<Solicitation>>>,
    pub(super) inventory: ProjectedInventory,
    /// Every authenticated quote the desk made, with its fill, as the view records it.
    pub(crate) quotes: Arc<Vec<QuoteTicket>>,
    /// The declared listing of every book, in a snapshot of the whole market only.
    market_listings: BTreeMap<Name, Arc<Listing>>,
    /// Books at origins the desk does not trade, which observation reads as drivers and
    /// references: their cells and declared listings.
    pub(crate) drivers: Arc<Drivers>,
    /// Every published series value at the cut.
    pub(crate) ticks: Arc<BTreeMap<view::state::StreamTickKey, view::StreamTickState>>,
    /// The bound the ledger clock states on the instant it reads.
    pub(crate) clock_bound_ns: Option<u64>,
}

/// Record `name`'s exclusion for `reason`, or its admission where there is none, keeping the
/// count by reason with it.
fn exclude(excluded: &mut BTreeMap<Name, String>, counts: &mut BTreeMap<String, u64>, name: &Name, reason: Option<String>) {
    let replaced = match reason {
        Some(reason) => {
            *counts.entry(reason.clone()).or_default() += 1;
            excluded.insert(name.clone(), reason)
        }
        None => excluded.remove(name),
    };
    let Some(old) = replaced else { return };
    let Some(count) = counts.get_mut(&old) else { return };
    match count.checked_sub(1) {
        Some(0) | None => {
            counts.remove(&old);
        }
        Some(left) => *count = left,
    }
}

/// Books outside the projection that observation reads as drivers: every book at an origin
/// without a funded pool. Small beside the tradable books.
#[derive(Clone, Default)]
pub struct Drivers {
    books: BTreeMap<Name, Arc<Driver>>,
    slots: BTreeMap<usize, Name>,
    by_key: BTreeMap<Key, BTreeSet<usize>>,
}

pub struct Driver {
    slot: usize,
    cell: Arc<Cell>,
    listing: Option<Arc<Listing>>,
}

impl Drivers {
    fn insert(&mut self, name: Name, driver: Driver) {
        self.slots.insert(driver.slot, name.clone());
        self.by_key.entry(name.1.clone()).or_default().insert(driver.slot);
        self.books.insert(name, Arc::new(driver));
    }

    fn remove(&mut self, name: &Name) -> bool {
        let Some(old) = self.books.remove(name) else { return false };
        self.slots.remove(&old.slot);
        if let Some(slots) = self.by_key.get_mut(&name.1) {
            slots.remove(&old.slot);
            if slots.is_empty() {
                self.by_key.remove(&name.1);
            }
        }
        true
    }

    /// A driver's cell.
    pub fn cell(&self, name: &Name) -> Option<&Arc<Cell>> {
        self.books.get(name).map(|d| &d.cell)
    }

    /// The driver at market slot `slot`.
    pub fn cell_at(&self, slot: usize) -> Option<&Arc<Cell>> {
        self.cell(self.slots.get(&slot)?)
    }

    /// Every driver slot of the listing keyed `key`.
    pub fn slots(&self, key: &Key) -> impl Iterator<Item = usize> + '_ {
        self.by_key.get(key).into_iter().flatten().copied()
    }

    /// A driver's declared listing.
    pub fn listing(&self, name: &Name) -> Option<&Listing> {
        self.books.get(name)?.listing.as_deref()
    }
}

fn quotes_of(view: &view::Folded) -> Vec<QuoteTicket> {
    view.quote_contacts().map(|ticket| QuoteTicket {
        origin: ticket.origin.to_owned(),
        exercises: ticket.exercises.to_vec(),
        fill: ticket.fill.map(|(side, q)| (side, q.clone())),
    }).collect()
}

/// One authenticated quote the desk made: its origin, the exercises it permits and its fill.
pub struct QuoteTicket {
    pub origin: String,
    pub exercises: Vec<view::state::QuoteExercise>,
    pub fill: Option<(exact::schema::Side, exact::num::Q)>,
}

impl PricingSnapshot {
    /// Keys of projected books whose entry changed since the previous snapshot.
    pub fn changed_keys(&self) -> impl Iterator<Item = &Name> + '_ {
        self.changed.keys()
    }

    /// The tradable projection of `view` read cold: every slot observed at once and stepped
    /// once. A projection stepped drain by drain to the same cut prices exactly as this does.
    pub fn cold(view: &view::Folded, bankroll: Arc<BankrollState>, at: Stamp) -> Result<Self, String> {
        let clocks = Arc::new(view::market::MarketClocks::at(&view.market, view.cut_u64()));
        let slots = (0..view.market.cells().len()).collect();
        let mut projector = Projector::default();
        projector.observe(&slots, &clocks);
        projector.advance(view, bankroll, clocks, at)
    }

    /// `index` alone as a snapshot, with nothing projected: what a directory reads in a test.
    #[cfg(test)]
    pub(super) fn of_index(index: Arc<BookIndex>, cut: u64) -> Self {
        Self {
            cut,
            snapshot_id: (0, 0, 0),
            books: Arc::default(),
            changed: BTreeMap::new(),
            changed_drivers: BTreeSet::new(),
            listings: BTreeSet::new(),
            series: BTreeSet::new(),
            excluded: BTreeMap::new(),
            index,
            bankroll: Arc::new(BankrollState::new((Vec::new(), Vec::new()), Vec::new(), Vec::new(), Vec::new()).expect("an empty bankroll")),
            claims: Arc::default(),
            solicitations: Arc::default(),
            inventory: ProjectedInventory::default(),
            quotes: Arc::default(),
            market_listings: BTreeMap::new(),
            drivers: Arc::default(),
            ticks: Arc::default(),
            clock_bound_ns: None,
        }
    }

    /// The whole market as a snapshot, with every book's declared listing and the desk's
    /// quotes, and nothing projected: what a cold read of one cut's laws prices from.
    pub fn of_market(view: &view::Folded) -> Result<Self, String> {
        let index = Arc::new(BookIndex::at(view));
        let listings = index.books.keys().filter_map(|name| {
            let agreement = exact::name::Agreement::of(exact::name::Scoped::of(&name.1 .0, &name.1 .1));
            view.listing(&agreement).map(|listing| (name.clone(), Arc::new(listing)))
        }).collect();
        Ok(Self {
            cut: view.cut_u64(),
            snapshot_id: (0, 0, 0),
            books: Arc::default(),
            changed: BTreeMap::new(),
            changed_drivers: BTreeSet::new(),
            listings: BTreeSet::new(),
            series: BTreeSet::new(),
            excluded: BTreeMap::new(),
            index,
            bankroll: Arc::new(BankrollState::new((Vec::new(), Vec::new()), Vec::new(), Vec::new(), Vec::new())?),
            claims: Arc::default(),
            solicitations: Arc::default(),
            inventory: ProjectedInventory::default(),
            quotes: Arc::new(quotes_of(view)),
            market_listings: listings,
            drivers: Arc::default(),
            ticks: Arc::new(filter_pricing_ticks(view.market.stream_ticks())),
            clock_bound_ns: view.clock_bound_ns(),
        })
    }

    /// The view states a payout fix on a projected book's listing.
    pub fn payout_fixed(&self, name: &Name) -> bool {
        self.books.get(name).is_some_and(|p| p.standing.payout_fixed)
    }

    /// A projected book's venue price grid for no particular account.
    pub fn grid(&self, name: &Name) -> Option<crate::outcome::reward::VenueGrid> {
        match &self.books.get(name)?.resolution {
            Ok(resolution) => resolution.grid.clone(),
            // An unresolved book is refused by its reason in the projection's exclusions.
            Err(_) => None,
        }
    }

    /// A projected book's or a held claim's listing, as resolved at the cut.
    pub fn listing(&self, name: &Name) -> Option<&Listing> {
        let resolved = match self.books.get(name) {
            Some(projected) => Some(&projected.resolution),
            None => self.claims.get(name).map(|terms| &terms.resolution),
        };
        let resolution = match resolved {
            Some(Ok(resolution)) => Some(resolution),
            // An unresolved book or claim states no listing; its reason is refused where it prices.
            Some(Err(_)) | None => None,
        };
        match resolution {
            Some(r) => Some(&*r.listing),
            None => self.market_listings.get(name).map(|listing| &**listing),
        }
    }

    /// Whether `name`'s book changed since the previous snapshot.
    pub(crate) fn book_changed(&self, name: &Name) -> bool {
        self.changed.contains_key(name)
    }

    /// Whether `key`'s listing declaration changed since the previous snapshot.
    pub(crate) fn listing_changed(&self, key: &Key) -> bool {
        self.listings.contains(key)
    }

    /// The latest instant a held or worked claim's award can be determined at, as its
    /// declaration states it ([`super::release_of`]).
    pub(super) fn release(&self, origin: &str, key: &Key) -> Option<UtcInstant> {
        self.claims.get(&(origin.to_owned(), key.clone()))?.release.clone()
    }
}

/// A held or worked listing's terms: its resolution, a course for each account an order works
/// it from (funded or not), and the latest instant its award can be determined at.
pub struct ClaimTerms {
    pub(super) resolution: Result<Arc<Resolution>, String>,
    pub(super) working: BTreeMap<String, Result<Course, String>>,
    pub(super) release: Option<UtcInstant>,
}

/// One open request for quote, with the origin's quote form and its listing's terms. The worker
/// prices it from the snapshot's books.
pub struct Solicitation {
    pub(super) rfq: view::state::RfqRecord,
    pub(super) form: Result<view::QuoteForm, String>,
    pub(super) resolution: Result<Arc<Resolution>, String>,
    pub(super) standing: Standing,
}

/// The inventory the fold thread keeps beside the projection: the depth index over every
/// projected book's reach, the reservations the view states, and the books whose routes a
/// mirror, reservation or authority change replaced.
#[derive(Clone, Default)]
pub struct ProjectedInventory {
    pub(super) inventory: Arc<view::liquidity::PortfolioInventory>,
    pub(super) reserved: Arc<Vec<exact::liquidity::RouteUse>>,
    pub(super) routes_changed: BTreeSet<Name>,
}

#[derive(PartialEq, Eq)]
struct ApplicableTerm {
    term: VenueTermRecord,
    records: Vec<Mag>,
    at_issue: bool,
    at_ledger: bool,
}

/// The fold thread's half of the menu: which books the desk can trade, and the terms each binds
/// under, kept current from the view's changes.
#[derive(Clone, PartialEq, Eq, Default)]
struct ResolutionAccountTerms {
    holders: BTreeSet<String>,
    params: BTreeMap<(String, Key), Vec<exact::schema::Param>>,
    lifecycles: BTreeMap<(String, Key), Vec<LifecycleRecord>>,
}

fn collect_fee_account_scopes(spec: &view::terms::FeeFormulaSpec, scopes: &mut BTreeSet<Key>) {
    use view::terms::{FeeFormulaSpec, RateSource};
    let mut record = |rate: &RateSource| match rate {
        RateSource::AccountParam(_) => {
            scopes.insert((b"account".to_vec(), b"terms".to_vec()));
        }
        RateSource::AccountListingParam { scope, .. } => {
            scopes.insert((b"account".to_vec(), scope.as_bytes().to_vec()));
        }
        RateSource::Const(_)
        | RateSource::ListingParam(_)
        | RateSource::ListingParamScaled { .. } => {}
    };
    match spec {
        FeeFormulaSpec::Zero | FeeFormulaSpec::FlatTicket { .. } => {}
        FeeFormulaSpec::Quadratic { rate, .. }
        | FeeFormulaSpec::Notional { rate, .. }
        | FeeFormulaSpec::PerContract { rate, .. }
        | FeeFormulaSpec::MinTicketPerContract { rate, .. }
        | FeeFormulaSpec::MinTicketNotional { rate, .. } => record(rate),
        FeeFormulaSpec::Sum { parts, .. } => {
            for part in parts {
                collect_fee_account_scopes(part, scopes);
            }
        }
    }
}

type HoldersByOrigin = BTreeMap<String, Vec<String>>;

fn resolution_account_terms(
    view: &view::Folded,
    terms: &BTreeMap<String, Vec<ApplicableTerm>>,
    accounts: &BTreeSet<(String, String)>,
) -> (BTreeMap<String, ResolutionAccountTerms>, HoldersByOrigin) {
    let mut holders_by_origin = BTreeMap::<String, BTreeSet<String>>::new();
    for (origin, account, _) in view.account_term_keys() {
        holders_by_origin
            .entry(origin.clone())
            .or_default()
            .insert(account.clone());
    }
    let mut all_origins = BTreeSet::<String>::new();
    all_origins.extend(holders_by_origin.keys().cloned());
    all_origins.extend(terms.keys().cloned());
    all_origins.extend(accounts.iter().map(|(o, _)| o.clone()));
    for (origin, _, _) in view.account_lifecycles().keys() {
        all_origins.insert(origin.clone());
    }
    let mut out = BTreeMap::<String, ResolutionAccountTerms>::new();
    for origin in all_origins {
        let mut scopes = BTreeSet::<Key>::new();
        if let Some(rules) = terms.get(&origin) {
            for rule in rules {
                match &rule.term.rule {
                    view::VenueTermRule::CapitalEnvironment(spec) => {
                        for route in &spec.account_routes {
                            if let Some(role) = &route.subaccount {
                                scopes.insert((
                                    role.registry.as_bytes().to_vec(),
                                    role.code.as_bytes().to_vec(),
                                ));
                            }
                        }
                    }
                    view::VenueTermRule::FeeFormula(spec) => {
                        collect_fee_account_scopes(spec, &mut scopes);
                    }
                    view::VenueTermRule::PostingFormula(_)
                    | view::VenueTermRule::OrderFeeFold(_)
                    | view::VenueTermRule::Rebate(_)
                    | view::VenueTermRule::BalancePrecision { .. }
                    | view::VenueTermRule::LeastFill { .. }
                    | view::VenueTermRule::PriceTick { .. }
                    | view::VenueTermRule::TradingClose { .. }
                    | view::VenueTermRule::ContractSpec(_)
                    | view::VenueTermRule::OrderEndpoints(_)
                    | view::VenueTermRule::RateQuota(_)
                    | view::VenueTermRule::SharedBookMirror(_)
                    | view::VenueTermRule::CashHistoryStreams(_)
                    | view::VenueTermRule::FeedManifest(_)
                    | view::VenueTermRule::TransferEndpoint(_)
                    | view::VenueTermRule::ConversionEndpoint(_)
                    | view::VenueTermRule::RestingReward(_) => {}
                }
            }
        }
        let mut holders = BTreeSet::<String>::new();
        if let Some(set) = holders_by_origin.get(&origin) {
            holders.clone_from(set);
        }
        let mut check_accounts = holders.clone();
        for (o, a) in accounts {
            if *o == origin {
                check_accounts.insert(a.clone());
            }
        }
        let mut params = BTreeMap::new();
        for account in &check_accounts {
            let cap_key = (b"capital_environment".to_vec(), account.as_bytes().to_vec());
            let cap_scope = exact::name::Agreement::of(exact::name::Scoped::of(
                &cap_key.0, &cap_key.1,
            ));
            if let Some(list) = view.account_term_params(&origin, account, &cap_scope) {
                params.insert((account.clone(), cap_key), list.to_vec());
            }
            for scope_key in &scopes {
                let scope = exact::name::Agreement::of(exact::name::Scoped::of(
                    &scope_key.0, &scope_key.1,
                ));
                if let Some(list) = view.account_term_params(&origin, account, &scope) {
                    params.insert((account.clone(), scope_key.clone()), list.to_vec());
                }
            }
        }
        let mut lifecycles = BTreeMap::new();
        let low = (origin.clone(), String::new(), (Vec::new(), Vec::new()));
        for ((o, account, target), history) in view
            .account_lifecycles()
            .range(low..)
            .take_while(|((o, _, _), _)| *o == origin)
        {
            let _ = o;
            lifecycles.insert((account.clone(), target.clone()), history.clone());
        }
        out.insert(
            origin,
            ResolutionAccountTerms {
                holders,
                params,
                lifecycles,
            },
        );
    }
    let holders_vec = holders_by_origin
        .into_iter()
        .map(|(origin, set)| (origin, set.into_iter().collect()))
        .collect();
    (out, holders_vec)
}

// classified(measured_machine): parallel resolve threshold above scoped thread-spawn overhead on 2 decide cores
const PARALLEL_RESOLVE_MIN: usize = 512;
// classified(measured_machine): parallel reach computation threshold above scoped thread-spawn overhead on decide cores
const PARALLEL_REACH_MIN: usize = 512;

#[derive(Clone, Copy, PartialEq, Eq)]
enum SlotKind {
    Active,
    EmptyExcluded,
    DriverExcluded,
    Absent,
    Other,
}

/// Per-origin intern table sharing canonical `Arc<Venue>` instances across all 200k+ resolved
/// books so identical `ResolvedVenueTerms` (price bands, fee schedules, rebates) allocate once
/// per unique rule set rather than 210k times.
#[derive(Default)]
struct VenueInterner(std::sync::RwLock<BTreeMap<String, Vec<Arc<Venue>>>>);

impl VenueInterner {
    fn intern(&self, origin: &str, venue: Venue) -> Arc<Venue> {
        if let Ok(map) = self.0.read() {
            if let Some(list) = map.get(origin) {
                if let Some(existing) = list.iter().find(|v| v.as_ref() == &venue) {
                    return Arc::clone(existing);
                }
            }
        }
        let Ok(mut map) = self.0.write() else {
            return Arc::new(venue);
        };
        let list = map.entry(origin.to_owned()).or_default();
        if let Some(existing) = list.iter().find(|v| v.as_ref() == &venue) {
            return Arc::clone(existing);
        }
        let shared = Arc::new(venue);
        list.push(Arc::clone(&shared));
        shared
    }
}

#[derive(Default)]
pub struct Projector {
    books: Arc<BTreeMap<Name, Arc<Projected>>>,
    index: Arc<BookIndex>,
    changed: BTreeMap<Name, usize>,
    excluded: BTreeMap<Name, String>,
    /// The excluded books counted by why, kept with each exclusion and admission.
    excluded_counts: BTreeMap<String, u64>,
    /// Every published series value, kept from the series each drain moved.
    ticks: Arc<BTreeMap<view::state::StreamTickKey, view::StreamTickState>>,
    listings: BTreeSet<Key>,
    series: BTreeSet<(Key, Key)>,
    /// The series each drain since the last step moved, as the clocks froze them: shared, so a
    /// drain copies no key, and the step takes each key once.
    moved_series: Vec<Arc<BTreeSet<(Key, Key)>>>,
    /// Market slots published since the last step, accumulated while the worker is busy.
    slots: BTreeSet<usize>,
    /// Dense slot -> `(Name, SlotKind)` cache enabling O(1) zero-allocation skip of unchanged
    /// empty, active, and driver slots before constructing `BTreeSet<Name>` invalidation sets.
    slot_track: Vec<Option<(Name, SlotKind)>>,
    /// A `.changes` ring reread occurred since the last step while `View` stayed continuous:
    /// diff cells and ticks against retained state without discarding cached resolutions.
    reread: bool,
    readers: std::collections::HashMap<Key, BTreeSet<Name>>,
    claims: Arc<BTreeMap<Name, Arc<ClaimTerms>>>,
    drivers: Arc<Drivers>,
    changed_drivers: BTreeSet<Name>,
    solicited: BTreeMap<Name, Result<Arc<Resolution>, String>>,
    depth: view::liquidity::DepthIndex,
    pools: Vec<(String, String, Key, exact::num::Q, exact::num::Q)>,
    prev_exposed: BTreeSet<Name>,
    roster: BTreeMap<Name, (exact::name::Agreement, Vec<Option<view::liquidity::OrderReach>>)>,
    by_origin: BTreeMap<String, BTreeSet<Name>>,
    retry: BTreeSet<Name>,
    accounts: BTreeSet<(String, String)>,
    recourse: BTreeSet<(String, String, view::state::AccountKey)>,
    terms: BTreeMap<String, Vec<ApplicableTerm>>,
    account_terms: BTreeMap<String, ResolutionAccountTerms>,
    term_cache: TermCache,
    venues: VenueInterner,
    cut: Option<u64>,
    projector_id: u64,
    snapshot_epoch: u64,
    snapshot_seq: u64,
}

impl Projector {
    /// Lightweight collection-size counts for `SEMARB_DESK_PROFILE` memory audits:
    /// `(books, ticks, claims, roster)`.
    pub fn audit_counts(&self) -> (usize, usize, usize, usize) {
        (
            self.books.len(),
            self.ticks.len(),
            self.claims.len(),
            self.roster.len(),
        )
    }

    /// Take the market slots one drain published and the series whose clock it moved. Taken on
    /// every drain, whether or not the worker is busy, so no step loses a change.
    pub fn observe(&mut self, slots: &BTreeSet<usize>, clocks: &view::market::MarketClocks) {
        self.slots.extend(slots);
        self.moved_series.push(clocks.changed_series_shared());
    }

    /// Take a `.changes` ring reread while `View` stayed continuous: scan all slots and ticks on
    /// the next step, diffing cells against cached state without discarding cached resolutions.
    pub fn observe_reread(&mut self, slots: &BTreeSet<usize>, clocks: &view::market::MarketClocks) {
        self.reread = true;
        self.slots.extend(slots);
        self.moved_series.push(clocks.changed_series_shared());
    }

    /// The worker has dropped the last snapshot: a step now edits the projection in place.
    pub fn ready(&self) -> bool {
        Arc::strong_count(&self.books) == 1 && Arc::strong_count(&self.index) == 1
            && Arc::strong_count(&self.claims) == 1 && Arc::strong_count(&self.drivers) == 1
            && Arc::strong_count(&self.ticks) == 1
    }

    /// Bring the projection to the view's cut, from everything observed since the last step.
    /// Call only when [`Self::ready`]. Returns the snapshot the pricing worker reads.
    pub fn advance(
        &mut self,
        view: &view::Folded,
        bankroll: Arc<BankrollState>,
        clocks: Arc<view::market::MarketClocks>,
        at: Stamp,
    ) -> Result<PricingSnapshot, String> {
        let started = std::time::Instant::now();
        let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
        let utc = view::terms::utc_from_wall_ns(at.wall_ns);
        let reread = std::mem::take(&mut self.reread);
        self.moved_series.push(clocks.changed_series_shared());
        let moved_series_batches = self.moved_series.len();
        for moved in std::mem::take(&mut self.moved_series) {
            for key in moved.iter() {
                if !crate::outcome::observation::is_pricing_relevant_series(&key.0, &key.1) {
                    continue;
                }
                if !self.series.contains(key) {
                    self.series.insert(key.clone());
                }
            }
        }
        let series_len = self.series.len();
        let ticks_shared = Arc::strong_count(&self.ticks);
        self.step_ticks(view, reread);
        let t_ticks = profile.then(|| started.elapsed().as_secs_f64());
        let slots = std::mem::take(&mut self.slots);
        // Books whose terms must be resolved again, and books whose cell alone changed.
        let (resolve, holders_by_origin) = self.invalidate(view, &bankroll, &utc)?;
        let t_inv = profile.then(|| started.elapsed().as_secs_f64());
        // A held or worked listing stays priceable whatever its book shows.
        let exposed: BTreeSet<Name> = bankroll.holdings.iter()
            .map(|h| (h.origin.clone(), h.holding.listing.clone()))
            .chain(bankroll.working_orders.iter().map(|w| (w.origin.clone(), scoped_key(w.listing.id()))))
            .collect();
        let acting: BTreeSet<&str> = bankroll.pools.iter().map(|p| p.origin.as_str()).collect();
        let cells = view.market.cells();
        if self.slot_track.len() < cells.len() {
            self.slot_track.resize(cells.len(), None);
        }
        let mut invalid = resolve.clone();
        let mut known_slots: std::collections::HashMap<Name, usize> =
            std::collections::HashMap::with_capacity(slots.len());
        let mut fast_skipped = 0usize;
        for &slot in &slots {
            let cell = &cells[slot];
            let matches_cached = self.slot_track[slot].as_ref().is_some_and(|(cached, _)| {
                cached.0 == cell.origin
                    && cached.1 .0 == cell.listing.id().registry()
                    && cached.1 .1 == cell.listing.id().code()
            });
            if !matches_cached {
                let name = (cell.origin.clone(), scoped_key(cell.listing.id()));
                self.slot_track[slot] = Some((name, SlotKind::Other));
            }
            let (name, kind) = self.slot_track[slot].as_ref().expect("populated slot track");
            if !resolve.contains(name) && !exposed.contains(name) {
                let is_acting = acting.contains(cell.origin.as_str());
                let has_book = cell.book.is_some() || cell.top.is_some();
                match kind {
                    SlotKind::Absent if !has_book => {
                        fast_skipped += 1;
                        continue;
                    }
                    SlotKind::EmptyExcluded if is_acting && has_book => {
                        let empty = match (&cell.book, &cell.top) {
                            (Some(book), _) => book.bids.is_empty() && book.asks.is_empty(),
                            (None, Some(top)) => top.bids.is_empty() && top.asks.is_empty(),
                            (None, None) => false,
                        };
                        if empty {
                            fast_skipped += 1;
                            continue;
                        }
                    }
                    SlotKind::Active if is_acting => {
                        if self.books.get(name).is_some_and(|old| old.slot == slot && *old.cell == *cell) {
                            fast_skipped += 1;
                            continue;
                        }
                    }
                    SlotKind::DriverExcluded if !is_acting && has_book => {
                        if self.drivers.books.get(name).is_some_and(|old| old.slot == slot && *old.cell == *cell) {
                            fast_skipped += 1;
                            continue;
                        }
                    }
                    SlotKind::Active
                    | SlotKind::EmptyExcluded
                    | SlotKind::DriverExcluded
                    | SlotKind::Absent
                    | SlotKind::Other => {}
                }
            }
            known_slots.insert(name.clone(), slot);
            invalid.insert(name.clone());
        }
        invalid.extend(exposed.iter().cloned());
        let t_slots = profile.then(|| started.elapsed().as_secs_f64());
        // Identify the subset of `invalid` that genuinely needs `Self::resolve`; parallelize when
        // large (e.g. cold start across ~160k books) while keeping deterministic merge order.
        let need_resolve: Vec<(Name, usize)> = {
            let mut list = Vec::new();
            for name in &invalid {
                let held = exposed.contains(name);
                if !held && !acting.contains(name.0.as_str()) {
                    continue;
                }
                let slot = match known_slots.get(name).copied() {
                    Some(slot) => slot,
                    None => {
                        let agreement = exact::name::Agreement::of(exact::name::Scoped::of(&name.1 .0, &name.1 .1));
                        let Some(slot) = view.market.slot(&name.0, &agreement) else {
                            continue;
                        };
                        slot
                    }
                };
                let cell = &cells[slot];
                let non_empty = match (&cell.book, &cell.top) {
                    (Some(book), _) => !book.bids.is_empty() || !book.asks.is_empty(),
                    (None, Some(top)) => !top.bids.is_empty() || !top.asks.is_empty(),
                    (None, None) => false,
                };
                if !held && !non_empty {
                    continue;
                }
                let kept = match self.books.get(name).map(|p| &p.resolution) {
                    Some(Ok(_)) if !resolve.contains(name) => true,
                    Some(Ok(_) | Err(_)) | None => false,
                };
                if !kept {
                    list.push((name.clone(), slot));
                }
            }
            list
        };
        let resolved_count = need_resolve.len();
        let mut pre_resolved: BTreeMap<Name, Result<Arc<Resolution>, String>> = BTreeMap::new();
        if need_resolve.len() >= PARALLEL_RESOLVE_MIN {
            let mid = need_resolve.len() / 2;
            let (left, right) = need_resolve.split_at(mid);
            let run_chunk = |chunk: &[(Name, usize)]| -> Vec<(Name, Result<Arc<Resolution>, String>)> {
                let mut local_resolver = view.listing_resolver();
                let mut local_cache = TermCache::default();
                let mut out = Vec::with_capacity(chunk.len());
                for (name, slot) in chunk {
                    let cell = &view.market.cells()[*slot];
                    let origin_holders: &[String] = match holders_by_origin.get(&name.0) {
                        Some(list) => list.as_slice(),
                        None => &[],
                    };
                    let res = Self::resolve(
                        &mut local_resolver,
                        view,
                        &cell.listing,
                        &name.0,
                        &bankroll,
                        &utc,
                        &mut local_cache,
                        &self.venues,
                        origin_holders,
                    );
                    out.push((name.clone(), res));
                }
                out
            };
            let (left_out, right_out) =
                crate::parallel::join(|| run_chunk(left), || run_chunk(right));
            for (name, res) in left_out.into_iter().chain(right_out) {
                pre_resolved.insert(name, res);
            }
        }
        let t_resolve = profile.then(|| started.elapsed().as_secs_f64());
        let Self { books, index, changed, changed_drivers, excluded, excluded_counts, readers, by_origin, drivers, term_cache, venues, slot_track, .. } = self;
        let books = Arc::make_mut(books);
        let index = Arc::make_mut(index);
        let drivers = Arc::make_mut(drivers);
        index.set_clocks(clocks);
        let mut resolver = view.listing_resolver();
        let invalid_count = invalid.len();
        let mut dirty_slots = BTreeSet::new();
        for name in invalid {
            let held = exposed.contains(&name);
            let is_acting = acting.contains(name.0.as_str());
            let must_resolve = resolve.contains(&name);
            let current_slot = match known_slots.get(&name).copied() {
                Some(slot) => Some(slot),
                None => {
                    let agreement = exact::name::Agreement::of(exact::name::Scoped::of(&name.1 .0, &name.1 .1));
                    view.market.slot(&name.0, &agreement)
                }
            };
            let current_cell = current_slot.map(|slot| &cells[slot]);
            // A book at an origin the desk does not trade is observation's driver.
            if !is_acting && !held {
                let next_driver = current_slot.and_then(|slot| {
                    let cell = &cells[slot];
                    (cell.book.is_some() || cell.top.is_some()).then_some((slot, cell))
                });
                let driver_same = match (drivers.books.get(&name), next_driver) {
                    (None, None) => true,
                    (Some(old), Some((slot, cell))) => {
                        !must_resolve && old.slot == slot && *old.cell == *cell
                    }
                    (Some(_), None) | (None, Some(_)) => false,
                };
                if !driver_same {
                    drivers.remove(&name);
                    if let Some((slot, cell)) = next_driver {
                        let listing = view.listing(&cell.listing).map(Arc::new);
                        drivers.insert(name.clone(), Driver { slot, cell: Arc::new(cell.clone()), listing });
                        dirty_slots.insert(slot);
                    } else if let Some(slot) = current_slot {
                        dirty_slots.insert(slot);
                    }
                    changed_drivers.insert(name.clone());
                }
                if !books.contains_key(&name)
                    && next_driver.is_some()
                    && excluded.get(&name).is_some_and(|reason| {
                        *reason == format!("book: no funded pool at its origin ({})", name.0)
                    })
                {
                    if let Some(slot) = current_slot {
                        slot_track[slot] = Some((name, SlotKind::DriverExcluded));
                    }
                    continue;
                }
            } else if drivers.remove(&name) {
                changed_drivers.insert(name.clone());
            }
            // Fast-path projected books when resolution does not need rebuilding: one single
            // `BTreeMap::get_mut` lookup handles BOTH unchanged fast-skip AND steady-state book
            // price updates in-place (1 lookup instead of 4, zero `readers`/`exclude`/`by_origin`).
            let mut computed_standing = None;
            if !must_resolve {
                if let (Some(slot), Some(cell)) = (current_slot, current_cell) {
                    if let Some(old_arc) = books.get_mut(&name) {
                        let standing = Standing::of(view, &name.0, &cell.listing);
                        if old_arc.slot == slot && *old_arc.cell == *cell && old_arc.standing == standing {
                            slot_track[slot] = Some((name, SlotKind::Active));
                            continue;
                        }
                        if old_arc.slot == slot && old_arc.resolution.is_ok() && (held || is_acting) {
                            let non_empty = match (&cell.book, &cell.top) {
                                (Some(book), _) => !book.bids.is_empty() || !book.asks.is_empty(),
                                (None, Some(top)) => !top.bids.is_empty() || !top.asks.is_empty(),
                                (None, None) => false,
                            };
                            if held || non_empty {
                                let new_cell = Arc::new(cell.clone());
                                *old_arc = Arc::new(Projected {
                                    slot,
                                    cell: Arc::clone(&new_cell),
                                    resolution: old_arc.resolution.clone(),
                                    standing,
                                });
                                index.update_named(slot, &name, &new_cell);
                                changed.insert(name.clone(), slot);
                                dirty_slots.insert(slot);
                                slot_track[slot] = Some((name, SlotKind::Active));
                                continue;
                            }
                        }
                        computed_standing = Some(standing);
                    } else if !held {
                        let empty = match (&cell.book, &cell.top) {
                            (Some(book), _) => book.bids.is_empty() && book.asks.is_empty(),
                            (None, Some(top)) => top.bids.is_empty() && top.asks.is_empty(),
                            (None, None) => true,
                        };
                        if empty
                            && excluded
                                .get(&name)
                                .is_some_and(|r| r == "book: no displayed level")
                        {
                            slot_track[slot] = Some((name, SlotKind::EmptyExcluded));
                            continue;
                        }
                    }
                } else if !held && !books.contains_key(&name) && !excluded.contains_key(&name) {
                    continue;
                }
            }
            let origin_holders: &[String] = match holders_by_origin.get(&name.0) {
                Some(list) => list.as_slice(),
                None => &[],
            };
            let entry = Self::entry(
                view,
                &mut resolver,
                &name,
                current_slot,
                computed_standing,
                held,
                is_acting,
                must_resolve,
                books,
                &bankroll,
                &utc,
                term_cache,
                venues,
                origin_holders,
                pre_resolved.remove(&name),
            );
            match entry {
                Ok(projected) => {
                    let prev = books.get(&name);
                    let was_active = prev.is_some();
                    let same_resolution = prev.is_some_and(|old| {
                        match (&old.resolution, &projected.resolution) {
                            (Ok(a), Ok(b)) => Arc::ptr_eq(a, b),
                            (Err(a), Err(b)) => a == b,
                            (Ok(_), Err(_)) | (Err(_), Ok(_)) => false,
                        }
                    });
                    let unchanged = prev.is_some_and(|old| {
                        old.slot == projected.slot
                            && *old.cell == *projected.cell
                            && old.standing == projected.standing
                            && same_resolution
                    });
                    if unchanged {
                        slot_track[projected.slot] = Some((name, SlotKind::Active));
                        continue;
                    }
                    if !same_resolution {
                        if let Ok(r) = &projected.resolution {
                            for key in &r.readers {
                                readers.entry(key.clone()).or_default().insert(name.clone());
                            }
                        }
                    }
                    if !was_active {
                        exclude(excluded, excluded_counts, &name, None);
                        by_origin.entry(name.0.clone()).or_default().insert(name.clone());
                    }
                    let new_slot = projected.slot;
                    index.update_named(new_slot, &name, &projected.cell);
                    changed.insert(name.clone(), new_slot);
                    dirty_slots.insert(new_slot);
                    slot_track[new_slot] = Some((name.clone(), SlotKind::Active));
                    if let Some(old) = books.insert(name, Arc::new(projected)) {
                        if old.slot != new_slot && old.slot < slot_track.len() {
                            slot_track[old.slot] = None;
                        }
                    }
                }
                Err(reason) => {
                    if let Some(old) = books.remove(&name) {
                        index.remove(old.slot, &name);
                        changed.insert(name.clone(), old.slot);
                        dirty_slots.insert(old.slot);
                        if old.slot < slot_track.len() {
                            slot_track[old.slot] = None;
                        }
                    }
                    if let Some(names) = by_origin.get_mut(&name.0) {
                        names.remove(&name);
                    }
                    let has_book = current_cell.is_some_and(|c| c.book.is_some() || c.top.is_some());
                    let track_kind = match reason.as_deref() {
                        Some("book: no displayed level") if is_acting && !held && has_book => SlotKind::EmptyExcluded,
                        Some(_) if !is_acting && !held && has_book => SlotKind::DriverExcluded,
                        None if !has_book && !held => SlotKind::Absent,
                        Some(_) | None => SlotKind::Other,
                    };
                    exclude(excluded, excluded_counts, &name, reason);
                    if let Some(slot) = current_slot {
                        slot_track[slot] = Some((name, track_kind));
                    }
                }
            }
        }
        let t_books = profile.then(|| started.elapsed().as_secs_f64());
        let moved_origins = self.moved_pool_origins(&bankroll);
        let claims = self.claims(view, &mut resolver, &exposed, &resolve, &bankroll, &utc, &holders_by_origin);
        let solicitations = self.solicitations(view, &mut resolver, &acting, &resolve, &bankroll, &utc, &holders_by_origin);
        let t_claims = profile.then(|| started.elapsed().as_secs_f64());
        let (inventory, reaches_s, depth_s, reserved_s) =
            self.inventory(view, &dirty_slots, &exposed, &moved_origins, &bankroll, &utc)?;
        self.cut = Some(view.cut_u64());
        if let (Some(ticks_s), Some(inv), Some(sl), Some(res), Some(bk), Some(cl)) =
            (t_ticks, t_inv, t_slots, t_resolve, t_books, t_claims)
        {
            eprintln!(
                "projector_advance cut={} reread={} invalid={} resolve={} resolved={} changed={} slots={} fast_skipped={} dirty_slots={} moved_series={} series_len={} ticks_shared={} ticks_len={} secs={:.3} ticks_s={:.3} inv={:.3} slots_s={:.3} res_s={:.3} books_s={:.3} claims_s={:.3} reaches_s={:.3} depth_s={:.3} reserved_s={:.3}",
                view.cut_u64(),
                reread,
                invalid_count,
                resolve.len(),
                resolved_count,
                self.changed.len(),
                slots.len(),
                fast_skipped,
                dirty_slots.len(),
                moved_series_batches,
                series_len,
                ticks_shared,
                self.ticks.len(),
                started.elapsed().as_secs_f64(),
                ticks_s,
                inv - ticks_s,
                sl - inv,
                res - sl,
                bk - res,
                cl - bk,
                reaches_s,
                depth_s,
                reserved_s,
            );
        }
        if self.projector_id == 0 {
            static NEXT_PROJECTOR_ID: std::sync::atomic::AtomicU64 =
                std::sync::atomic::AtomicU64::new(1);
            self.projector_id = NEXT_PROJECTOR_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        self.snapshot_seq = self.snapshot_seq.wrapping_add(1);
        let excluded = self.excluded_counts.clone();
        Ok(PricingSnapshot {
            cut: view.cut_u64(),
            snapshot_id: (self.projector_id, self.snapshot_epoch, self.snapshot_seq),
            books: Arc::clone(&self.books),
            changed: std::mem::take(&mut self.changed),
            changed_drivers: std::mem::take(&mut self.changed_drivers),
            listings: std::mem::take(&mut self.listings),
            series: std::mem::take(&mut self.series),
            excluded,
            index: Arc::clone(&self.index),
            bankroll,
            claims,
            solicitations,
            inventory,
            quotes: Arc::new(quotes_of(view)),
            market_listings: BTreeMap::new(),
            drivers: Arc::clone(&self.drivers),
            ticks: Arc::clone(&self.ticks),
            clock_bound_ns: view.clock_bound_ns(),
        })
    }

    /// Bring the pricing-relevant series values to the view's cut: skips unrelated high-cardinality
    /// telemetry series (e.g. 400k+ sports game-stat ticks) in `O(1)` per `(party, quantity)` while
    /// keeping 100% of publisher fixing streams, indicative bid/ask quote streams, and option
    /// IV/forward instrument streams bit-for-bit intact.
    fn step_ticks(&mut self, view: &view::Folded, reread: bool) {
        if self.cut.is_some() && !reread && self.series.is_empty() {
            return;
        }
        let published = view.market.stream_ticks();
        if self.cut.is_none() {
            *Arc::make_mut(&mut self.ticks) = filter_pricing_ticks(published);
            return;
        }
        if reread {
            let next = filter_pricing_ticks(published);
            let ticks = Arc::make_mut(&mut self.ticks);
            let mut diff = false;
            for (key, value) in &next {
                if ticks.get(key) != Some(value) {
                    self.series.insert((key.0.clone(), key.1.clone()));
                    diff = true;
                }
            }
            for key in ticks.keys() {
                if !next.contains_key(key) {
                    self.series.insert((key.0.clone(), key.1.clone()));
                    diff = true;
                }
            }
            if diff {
                *ticks = next;
            }
            return;
        }
        let mut any_relevant = false;
        for (party, quantity) in &self.series {
            if crate::outcome::observation::is_pricing_relevant_series(party, quantity) {
                any_relevant = true;
                break;
            }
        }
        if !any_relevant {
            return;
        }
        let ticks = Arc::make_mut(&mut self.ticks);
        for (party, quantity) in &self.series {
            if !crate::outcome::observation::is_pricing_relevant_series(party, quantity) {
                continue;
            }
            let start = (party.clone(), quantity.clone(), String::new());
            let within = |key: &view::state::StreamTickKey| key.0 == *party && key.1 == *quantity;
            let stale: Vec<_> = ticks
                .range(start.clone()..)
                .take_while(|(key, _)| within(key))
                .filter(|(key, _)| {
                    !published
                        .get(*key)
                        .is_some_and(|v| crate::outcome::observation::is_pricing_relevant_tick(key, v))
                })
                .map(|(key, _)| key.clone())
                .collect();
            for key in stale {
                ticks.remove(&key);
            }
            for (key, value) in published.range(start..).take_while(|(key, _)| within(key)) {
                if !crate::outcome::observation::is_pricing_relevant_tick(key, value) {
                    continue;
                }
                if ticks.get(key) != Some(value) {
                    ticks.insert(key.clone(), value.clone());
                }
            }
        }
    }

    /// Origins whose spendable pool state moved since the last step: only books at those origins
    /// need reach recomputation instead of rescanning every unrelated venue's books.
    fn moved_pool_origins(&mut self, bankroll: &BankrollState) -> BTreeSet<String> {
        type PoolRow = (String, String, Key, exact::num::Q, exact::num::Q);
        let pools: Vec<PoolRow> = bankroll
            .pools
            .iter()
            .map(|p| {
                (
                    p.origin.clone(),
                    p.account.clone(),
                    p.asset.clone(),
                    p.available_cash.clone(),
                    p.maintenance_floor.clone(),
                )
            })
            .collect();
        let mut moved = BTreeSet::new();
        if pools != self.pools {
            let mut old_by: BTreeMap<&str, Vec<&PoolRow>> = BTreeMap::new();
            for row in &self.pools {
                old_by.entry(row.0.as_str()).or_default().push(row);
            }
            let mut new_by: BTreeMap<&str, Vec<&PoolRow>> = BTreeMap::new();
            for row in &pools {
                new_by.entry(row.0.as_str()).or_default().push(row);
            }
            for origin in old_by.keys().chain(new_by.keys()) {
                if old_by.get(origin) != new_by.get(origin) {
                    moved.insert((*origin).to_owned());
                }
            }
            self.pools = pools;
        }
        moved
    }

    /// Every held or worked listing's terms. A worked listing's course is resolved for the
    /// order's own account, funded or not, as the order was placed from it.
    #[allow(clippy::too_many_arguments)]
    fn claims(
        &mut self,
        view: &view::Folded,
        resolver: &mut view::ListingResolver<'_>,
        exposed: &BTreeSet<Name>,
        resolve: &BTreeSet<Name>,
        bankroll: &BankrollState,
        utc: &UtcInstant,
        holders_by_origin: &BTreeMap<String, Vec<String>>,
    ) -> Arc<BTreeMap<Name, Arc<ClaimTerms>>> {
        let mut working = BTreeMap::<Name, BTreeSet<String>>::new();
        for order in &bankroll.working_orders {
            working.entry((order.origin.clone(), scoped_key(order.listing.id()))).or_default().insert(order.account.clone());
        }
        let claims = Arc::make_mut(&mut self.claims);
        claims.retain(|name, _| exposed.contains(name));
        for name in exposed {
            let accounts = working.get(name);
            let current = claims.get(name).filter(|terms| {
                !resolve.contains(name) && terms.working.keys().eq(accounts.into_iter().flatten())
            });
            if current.is_some() {
                continue;
            }
            let agreement = exact::name::Agreement::of(exact::name::Scoped::of(&name.1 .0, &name.1 .1));
            let origin_holders: &[String] = match holders_by_origin.get(&name.0) {
                Some(list) => list.as_slice(),
                None => &[],
            };
            let resolution = Self::resolve(resolver, view, &agreement, &name.0, bankroll, utc, &mut self.term_cache, &self.venues, origin_holders);
            let listing = view.listing(&agreement);
            let working = accounts.into_iter().flatten().map(|account| {
                let course = match &listing {
                    Some(listing) => course_of(view, &name.0, listing, account, utc, &self.venues),
                    None => Err("book: no listing declaration".to_owned()),
                };
                (account.clone(), course)
            }).collect();
            let release = listing.as_ref().and_then(super::release_of);
            if let Ok(r) = &resolution {
                for key in &r.readers {
                    self.readers.entry(key.clone()).or_default().insert(name.clone());
                }
            }
            claims.insert(name.clone(), Arc::new(ClaimTerms { resolution, working, release }));
        }
        Arc::clone(&self.claims)
    }

    /// Every open request for quote at a funded origin, with its listing's terms, resolved once
    /// per change to the declarations they read.
    #[allow(clippy::too_many_arguments)]
    fn solicitations(
        &mut self,
        view: &view::Folded,
        resolver: &mut view::ListingResolver<'_>,
        acting: &BTreeSet<&str>,
        resolve: &BTreeSet<Name>,
        bankroll: &BankrollState,
        utc: &UtcInstant,
        holders_by_origin: &BTreeMap<String, Vec<String>>,
    ) -> Arc<Vec<Arc<Solicitation>>> {
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for rfq in view.open_rfqs().values() {
            if !acting.contains(rfq.origin.as_str()) {
                continue;
            }
            let key = (rfq.origin.clone(), scoped_key(rfq.listing.id()));
            let form = view.order_endpoint_config(&rfq.origin, utc)
                .and_then(|cfg| cfg.endpoints.iter().find_map(|rule| rule.quote.as_deref()))
                .cloned()
                .ok_or_else(|| "undeclared quote endpoint".to_owned());
            let resolution = match self.solicited.get(&key).filter(|_| !resolve.contains(&key)) {
                Some(kept) => kept.clone(),
                None => {
                    let origin_holders: &[String] = match holders_by_origin.get(&rfq.origin) {
                        Some(list) => list.as_slice(),
                        None => &[],
                    };
                    let fresh = Self::resolve(resolver, view, &rfq.listing, &rfq.origin, bankroll, utc, &mut self.term_cache, &self.venues, origin_holders);
                    if let Ok(r) = &fresh {
                        for reader in &r.readers {
                            self.readers.entry(reader.clone()).or_default().insert(key.clone());
                        }
                    }
                    self.solicited.insert(key.clone(), fresh.clone());
                    fresh
                }
            };
            let standing = Standing::of(view, &rfq.origin, &rfq.listing);
            seen.insert(key);
            out.push(Arc::new(Solicitation { rfq: rfq.clone(), form, resolution, standing }));
        }
        self.solicited.retain(|key, _| seen.contains(key));
        Arc::new(out)
    }

    /// The inventory at the step's cut: the reach of every projected book whose entry changed,
    /// whose held/working exposure flipped, or whose own origin's spendable pool cash moved,
    /// folded into the depth index with the slots published since the last step.
    fn inventory(
        &mut self,
        view: &view::Folded,
        slots: &BTreeSet<usize>,
        exposed: &BTreeSet<Name>,
        moved_origins: &BTreeSet<String>,
        bankroll: &BankrollState,
        utc: &UtcInstant,
    ) -> Result<(ProjectedInventory, f64, f64, f64), String> {
        let t0 = std::time::Instant::now();
        let names: Vec<Name> = if moved_origins.is_empty() && *exposed == self.prev_exposed {
            self.changed.keys().cloned().collect()
        } else {
            let mut set: BTreeSet<Name> = self.changed.keys().cloned().collect();
            for name in exposed.symmetric_difference(&self.prev_exposed) {
                set.insert(name.clone());
            }
            for origin in moved_origins {
                if let Some(active) = self.by_origin.get(origin) {
                    set.extend(active.iter().cloned());
                }
                let first = (origin.clone(), Key::default());
                for name in self
                    .roster
                    .range(first..)
                    .map(|(name, _)| name)
                    .take_while(|name| name.0 == *origin)
                {
                    set.insert(name.clone());
                }
            }
            set.into_iter().collect()
        };
        self.prev_exposed = exposed.clone();
        let computed: Vec<Vec<Option<view::liquidity::OrderReach>>> =
            if names.len() >= PARALLEL_REACH_MIN {
                let threads = match std::thread::available_parallelism() {
                    Ok(count) => count.get(),
                    Err(_) => 1,
                };
                let chunk = names.len().div_ceil(threads).max(PARALLEL_REACH_MIN);
                let books_ref = &self.books;
                let batches = crate::parallel::map_chunks(&names, chunk, |slice| {
                    slice
                        .iter()
                        .map(|name| match books_ref.get(name) {
                            Some(p) => Self::reaches(p, bankroll, exposed.contains(name), utc),
                            None => Vec::new(),
                        })
                        .collect::<Vec<_>>()
                });
                let mut out = Vec::with_capacity(names.len());
                for batch in batches {
                    out.extend(batch);
                }
                out
            } else {
                names
                    .iter()
                    .map(|name| match self.books.get(name) {
                        Some(p) => Self::reaches(p, bankroll, exposed.contains(name), utc),
                        None => Vec::new(),
                    })
                    .collect()
            };
        let mut changes = Vec::new();
        for (name, reaches) in names.into_iter().zip(computed) {
            if reaches.is_empty() {
                if let Some((agreement, _)) = self.roster.remove(&name) {
                    changes.push((name.0, agreement, Vec::new()));
                }
                continue;
            }
            let agreement = exact::name::Agreement::of(exact::name::Scoped::of(&name.1 .0, &name.1 .1));
            let row = (agreement.clone(), reaches.clone());
            if self.roster.get(&name) != Some(&row) {
                self.roster.insert(name.clone(), row);
                changes.push((name.0, agreement, reaches));
            }
        }
        let t_reaches = t0.elapsed().as_secs_f64();
        let inventory = self.depth.snapshot(&view.view, &view.market, utc, slots, changes);
        let t_depth = t0.elapsed().as_secs_f64();
        let reserved = Arc::new(inventory.reserved_uses(&view.view).map_err(|e| format!("{e:?}"))?);
        let t_reserved = t0.elapsed().as_secs_f64();
        let routes_changed = self.depth.changed_books().iter().cloned().collect();
        Ok((
            ProjectedInventory { inventory, reserved, routes_changed },
            t_reaches,
            t_depth - t_reaches,
            t_reserved - t_depth,
        ))
    }

    /// Each immediately executable course's reach on `projected`, as the directory's live books
    /// state it: what the inventory's roster reads.
    fn reaches(projected: &Projected, bankroll: &BankrollState, held: bool, utc: &UtcInstant) -> Vec<Option<view::liquidity::OrderReach>> {
        let Ok(resolution) = &projected.resolution else { return Vec::new() };
        let Ok(courses) = &resolution.accounts else { return Vec::new() };
        if !projected.standing.active(utc) {
            return Vec::new();
        }
        let (bids, asks) = match (&projected.cell.book, &projected.cell.top) {
            (Some(book), _) => (&book.bids, &book.asks),
            (None, Some(top)) => (&top.bids, &top.asks),
            (None, None) => return Vec::new(),
        };
        let payout = &resolution.payout_asset;
        let origin = projected.cell.origin.as_str();
        let mut out = Vec::new();
        for (account, course) in courses {
            let Ok(course) = course else { continue };
            if course.venue.terms().require_fees(true, false).is_err() {
                continue;
            }
            let (admits_buy, admits_sell) = match &*course.venue {
                Venue::Claim(_) => (true, course.admits_sell),
                Venue::Delivery(_, exchange) => {
                    let buy = super::can_spend(bankroll, origin, account, &scoped_key(exchange.quote.id()));
                    let sell = course.admits_sell && super::can_spend(bankroll, origin, account, &scoped_key(exchange.base.id()));
                    if !buy && !sell {
                        continue;
                    }
                    (buy, sell)
                }
            };
            let terms = super::ReachTerms {
                origin, account, venue: &course.venue, lot: &course.lot, tick: &course.tick,
                admits_buy, admits_sell, payout: payout.clone(), bid: bids.first(), ask: asks.first(),
            };
            let principal = match held {
                true => None,
                false => super::principal_reach(&terms, bankroll),
            };
            out.push(principal.as_ref().map(|p| super::executable_reach(&terms, p)));
        }
        out
    }

    /// `name`'s entry at the view's cut, or why it stands outside the projection (none where
    /// the market holds no book for it).
    #[allow(clippy::too_many_arguments)]
    fn entry(
        view: &view::Folded,
        resolver: &mut view::ListingResolver<'_>,
        name: &Name,
        slot: Option<usize>,
        computed_standing: Option<Standing>,
        held: bool,
        is_acting: bool,
        must_resolve: bool,
        books: &BTreeMap<Name, Arc<Projected>>,
        bankroll: &BankrollState,
        utc: &UtcInstant,
        term_cache: &mut TermCache,
        venues: &VenueInterner,
        holders: &[String],
        pre_resolved: Option<Result<Arc<Resolution>, String>>,
    ) -> Result<Projected, Option<String>> {
        let slot = slot.ok_or(None)?;
        let cell = &view.market.cells()[slot];
        let (bids, asks) = match (&cell.book, &cell.top) {
            (Some(book), _) => (&book.bids, &book.asks),
            (None, Some(top)) => (&top.bids, &top.asks),
            (None, None) => return Err(None),
        };
        if !held && !is_acting {
            return Err(Some(format!("book: no funded pool at its origin ({})", name.0)));
        }
        if !held && bids.is_empty() && asks.is_empty() {
            return Err(Some("book: no displayed level".to_owned()));
        }
        let kept = match books.get(name).map(|p| &p.resolution) {
            Some(Ok(kept)) if !must_resolve => Some(kept),
            // A failed resolution is attempted again, as is any book whose terms changed.
            Some(Ok(_) | Err(_)) | None => None,
        };
        let resolution = match kept {
            Some(kept) => Ok(Arc::clone(kept)),
            None => match pre_resolved {
                Some(res) => res,
                None => Self::resolve(resolver, view, &cell.listing, &name.0, bankroll, utc, term_cache, venues, holders),
            },
        };
        if let Err(reason) = &resolution {
            if !held {
                return Err(Some(reason.clone()));
            }
        }
        let standing = match computed_standing {
            Some(standing) => standing,
            None => Standing::of(view, &name.0, &cell.listing),
        };
        Ok(Projected {
            slot,
            cell: Arc::new(cell.clone()),
            resolution,
            standing,
        })
    }

    /// Books whose resolution the view's changes since the last step invalidate, as the
    /// directory tracked them: changed declarations they read, origins whose clearing accounts,
    /// recourse, resolution-bearing account terms or venue terms changed, and bodies awaiting a retry.
    fn invalidate(
        &mut self,
        view: &view::Folded,
        bankroll: &BankrollState,
        issued: &UtcInstant,
    ) -> Result<(BTreeSet<Name>, HoldersByOrigin), String> {
        let t_inv_start = std::time::Instant::now();
        let ledger = view.current_utc().ok_or("market without a custody clock")?;
        let mut terms = BTreeMap::<String, Vec<ApplicableTerm>>::new();
        for term in view.all_structural_venue_terms() {
            terms.entry(term.origin.clone()).or_default().push(ApplicableTerm {
                term: term.clone(),
                records: view.venue_term_records(&term.origin, &term.id).to_vec(),
                at_issue: view::terms::is_term_active_at(term, issued),
                at_ledger: view::terms::is_term_active_at(term, &ledger),
            });
        }
        let t_terms = t_inv_start.elapsed().as_secs_f64();
        let accounts: BTreeSet<_> = bankroll.pools.iter().map(|p| (p.origin.clone(), p.account.clone())).collect();
        let recourse: BTreeSet<_> = view.accounts().values()
            .flat_map(|l| l.recourse.iter().map(|key| (l.origin.clone(), l.account.clone(), key.clone())))
            .collect();
        let (account_terms, holders_by_origin) = resolution_account_terms(view, &terms, &accounts);
        let t_acct = t_inv_start.elapsed().as_secs_f64();
        let mut origins = BTreeSet::new();
        let mut acct_diff_origins = Vec::new();
        let mut recourse_diff_origins = Vec::new();
        let mut acct_term_diff_origins = Vec::new();
        let mut venue_term_diff_origins = Vec::new();
        let mut source_diff_origins = Vec::new();
        for (origin, _) in accounts.symmetric_difference(&self.accounts) {
            if origins.insert(origin.clone()) {
                acct_diff_origins.push(origin.clone());
            }
        }
        for (origin, _, _) in recourse.symmetric_difference(&self.recourse) {
            if origins.insert(origin.clone()) {
                recourse_diff_origins.push(origin.clone());
            }
        }
        let mut invalid: BTreeSet<Name> = std::mem::take(&mut self.retry);
        let mut readers_hits = 0usize;
        let mut top_readers: Vec<(usize, String)> = Vec::new();
        let mut reset_full = false;
        let mut t_changes = t_acct;
        let mut t_readers = t_acct;
        let mut changed_listings_len = 0usize;
        let mut changed_agreements_len = 0usize;
        match self.cut.and_then(|first| view.menu_changes_since(first).map(|changes| (first, changes))) {
            Some((_first, changes)) => {
                t_changes = t_inv_start.elapsed().as_secs_f64();
                changed_listings_len = changes.listings.len();
                changed_agreements_len = changes.agreements.len();
                self.listings.extend(changes.listings.iter().cloned());
                // A changed listing or lifecycle re-reads the book at every funded origin,
                // an excluded one included: a declaration can admit it.
                for key in changes.lifecycle.iter().chain(&changes.listings) {
                    let agreement = exact::name::Agreement::of(exact::name::Scoped::of(&key.0, &key.1));
                    for (origin, _) in &accounts {
                        if view.market.slot(origin, &agreement).is_some() {
                            invalid.insert((origin.clone(), key.clone()));
                        }
                    }
                }
                for key in changes.listings.iter().chain(&changes.agreements).chain(&changes.sources) {
                    if let Some(names) = self.readers.get(key) {
                        readers_hits += names.len();
                        if !names.is_empty() && std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
                            top_readers.push((
                                names.len(),
                                format!(
                                    "{}:{}",
                                    String::from_utf8_lossy(&key.0),
                                    String::from_utf8_lossy(&key.1)
                                ),
                            ));
                        }
                        invalid.extend(names.iter().cloned());
                    }
                }
                t_readers = t_inv_start.elapsed().as_secs_f64();
                for origin in self.account_terms.keys().chain(account_terms.keys()) {
                    if self.account_terms.get(origin) != account_terms.get(origin)
                        && origins.insert(origin.clone())
                    {
                        acct_term_diff_origins.push(origin.clone());
                    }
                }
                for origin in self.terms.keys().chain(terms.keys()) {
                    if self.terms.get(origin) != terms.get(origin)
                        && origins.insert(origin.clone())
                    {
                        venue_term_diff_origins.push(origin.clone());
                    }
                }
                if !changes.sources.is_empty() {
                    self.term_cache.clear();
                    for (origin, rules) in &terms {
                        let cited = rules.iter().flat_map(|r| r.term.contract_citations())
                            .any(|c| changes.sources.contains(&scoped_key(c.version.source.id())));
                        if cited && origins.insert(origin.clone()) {
                            source_diff_origins.push(origin.clone());
                        }
                    }
                }
            }
            None => {
                reset_full = true;
                self.snapshot_epoch = self.snapshot_epoch.wrapping_add(1);
                // No linked cut: every book the market holds is resolved afresh.
                self.term_cache.clear();
                self.slot_track.clear();
                Arc::make_mut(&mut self.books).clear();
                self.index = Arc::default();
                self.drivers = Arc::default();
                self.changed_drivers.clear();
                self.readers.clear();
                self.by_origin.clear();
                self.excluded.clear();
                self.excluded_counts.clear();
                for cell in view.market.cells() {
                    if cell.book.is_some() || cell.top.is_some() {
                        invalid.insert((cell.origin.clone(), scoped_key(cell.listing.id())));
                    }
                }
            }
        }
        if !origins.is_empty() {
            self.term_cache.clear();
            self.slot_track.clear();
        }
        for origin in &origins {
            if let Some(names) = self.by_origin.get(origin) {
                invalid.extend(names.iter().cloned());
            }
            let first = (origin.clone(), Key::default());
            invalid.extend(self.excluded.range(first..).map(|(name, _)| name).take_while(|name| name.0 == *origin).cloned());
        }
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            let t_post = t_inv_start.elapsed().as_secs_f64();
            top_readers.sort_by_key(|a| std::cmp::Reverse(a.0));
            top_readers.truncate(5);
            eprintln!(
                "projector_invalidate cut={} reset={} invalid={} readers={} listings={} agreements={} terms_s={:.3} acct_s={:.3} changes_s={:.3} readers_s={:.3} post_s={:.3} top_readers={:?} acct_diff={:?} recourse_diff={:?} acct_terms_diff={:?} venue_terms_diff={:?} source_diff={:?}",
                view.cut_u64(),
                reset_full,
                invalid.len(),
                readers_hits,
                changed_listings_len,
                changed_agreements_len,
                t_terms,
                t_acct - t_terms,
                t_changes - t_acct,
                t_readers - t_changes,
                t_post - t_readers,
                top_readers,
                acct_diff_origins,
                recourse_diff_origins,
                acct_term_diff_origins,
                venue_term_diff_origins,
                source_diff_origins,
            );
        }
        self.accounts = accounts;
        self.recourse = recourse;
        self.terms = terms;
        self.account_terms = account_terms;
        Ok((invalid, holders_by_origin))
    }

    /// Resolve `name`'s courses from the view: what [`super::books::Courses`] read.
    #[allow(clippy::too_many_arguments)]
    fn resolve(
        resolver: &mut view::ListingResolver<'_>,
        view: &view::Folded,
        agreement: &exact::name::Agreement,
        origin: &str,
        bankroll: &BankrollState,
        at: &UtcInstant,
        term_cache: &mut TermCache,
        venues: &VenueInterner,
        holders: &[String],
    ) -> Result<Arc<Resolution>, String> {
        let (current, _) = reading::outcome::CurrentListing::from_batch(resolver, agreement)
            .ok_or("book: no listing declaration")?;
        let listing = current.into_listing();
        let eligible = bankroll.pools.iter().filter(|p| p.origin == origin).map(|p| p.account.as_str());
        let accounts = intake::clearing::clearing_accounts(view, origin, &listing, at, eligible)
            .map_err(|reason| format!("book: {reason}"));
        let accounts = accounts.map(|selected| {
            selected.into_iter().map(|a| (a.to_owned(), course_of(view, origin, &listing, a, at, venues))).collect::<Vec<_>>()
        });
        let claim = |course: &Result<Course, String>| matches!(course, Ok(c) if matches!(&*c.venue, Venue::Claim(_)));
        let compile = match &accounts {
            Ok(courses) if courses.iter().any(|(_, course)| claim(course)) => Some(CompileInput::of_cached(view, &listing, term_cache)),
            Ok(_) | Err(_) => None,
        };
        let mut readers: Vec<_> = view.agreement_lineage(agreement).iter().map(|a| scoped_key(a.id())).collect();
        readers.push(scoped_key(listing.constituting_source.id()));
        for param in &listing.params {
            if let super::ParamValue::Source { source } = &param.value {
                readers.push(scoped_key(source.id()));
            }
        }
        readers.sort();
        readers.dedup();
        // Fast exact path: when every account holder on `origin` is already resolved identically in
        // `accounts`, the account-agnostic price grid matches that shared resolution without
        // re-scanning `account_term_keys()` or re-running `resolve_venue_terms`.
        let shared_grid = if !holders.is_empty() {
            match &accounts {
                Ok(courses) => {
                    let mut shared: Option<&Course> = None;
                    let mut all_match = true;
                    for holder in holders {
                        let mut found = None;
                        for (a, res) in courses {
                            if a == holder {
                                if let Ok(course) = res {
                                    found = Some(course);
                                }
                                break;
                            }
                        }
                        let Some(course) = found else {
                            all_match = false;
                            break;
                        };
                        match shared {
                            Some(first) if first.venue.terms() != course.venue.terms() => {
                                all_match = false;
                                break;
                            }
                            Some(_) => {}
                            None => shared = Some(course),
                        }
                    }
                    if all_match {
                        shared.map(|c| {
                            Some((
                                c.tick.clone(),
                                crate::outcome::reward::reserve_step_for_terms(c.venue.terms()),
                            ))
                        })
                    } else {
                        None
                    }
                }
                Err(_) => None,
            }
        } else {
            None
        };
        let grid = match shared_grid {
            Some(grid) => grid,
            None => match Fold::venue_for(view, origin, &listing, None, at) {
                Ok((Ok(Venue::Claim(terms) | Venue::Delivery(terms, _)), _, tick, _, _)) => {
                    Some((tick, crate::outcome::reward::reserve_step_for_terms(&terms)))
                }
                Ok((Err(_), _, tick, _, _)) => Some((tick, None)),
                Err(_) => None,
            },
        };
        let payout_asset = match &compile {
            Some(Ok(input)) => match input.payout_asset(&listing) {
                Ok(asset) => Some(scoped_key(asset.id())),
                // A listing with no stated payout asset reaches no inventory term.
                Err(_) => None,
            },
            Some(Err(_)) | None => None,
        };
        Ok(Arc::new(Resolution {
            listing: Arc::new(listing),
            accounts,
            compile,
            readers,
            grid,
            payout_asset,
        }))
    }

    /// A settlement body the worker could not read may arrive outside the receipt stream:
    /// re-resolve `name` at the next step.
    pub fn retry(&mut self, name: Name) {
        self.retry.insert(name);
    }
}

/// Extract only the pricing-relevant subset of `view.market.stream_ticks()` (publisher fixing
/// streams, indicative bid/ask quote streams, and declared option IV/forward instrument streams),
/// skipping unrelated high-cardinality venue telemetry such as sports game-stat milestones.
fn filter_pricing_ticks(
    published: &BTreeMap<view::state::StreamTickKey, view::StreamTickState>,
) -> BTreeMap<view::state::StreamTickKey, view::StreamTickState> {
    let mut out = BTreeMap::new();
    let mut prev: Option<(&Key, &Key, bool)> = None;
    for (key, value) in published {
        let series_relevant = match prev {
            Some((p, q, ok)) if p == &key.0 && q == &key.1 => ok,
            _ => {
                let ok = crate::outcome::observation::is_pricing_relevant_series(&key.0, &key.1);
                prev = Some((&key.0, &key.1, ok));
                ok
            }
        };
        if series_relevant && crate::outcome::observation::is_pricing_relevant_tick(key, value) {
            out.insert(key.clone(), value.clone());
        }
    }
    out
}

/// The course `account` binds under on `listing` at `origin`, as the venue's terms state it.
fn course_of(
    view: &view::Folded,
    origin: &str,
    listing: &Listing,
    account: &str,
    at: &UtcInstant,
    venues: &VenueInterner,
) -> Result<Course, String> {
    let (venue, lot, tick, units, admits_sell) = Fold::venue_for(view, origin, listing, Some(account), at)
        .map_err(|e| format!("book: venue terms: {e}"))?;
    let venue = venue.map_err(|e| format!("book: venue terms: {e}"))?;
    Ok(Course { venue: venues.intern(origin, venue), lot, tick, units, admits_sell, plans: Arc::default() })
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::{
        name::{Party, Quantity, Scoped},
        num::{PosQ, Q},
        unit::{Denominator, Dimension, UnitSpec},
    };
    use view::StreamTickState;

    fn mk_tick(
        party_reg: &[u8],
        party_code: &[u8],
        qty_reg: &[u8],
        qty_code: &[u8],
        label: &str,
        cut: u64,
    ) -> (view::state::StreamTickKey, StreamTickState) {
        let party = Party::of(Scoped::of(party_reg, party_code));
        let quantity = Quantity::of(Scoped::of(qty_reg, qty_code));
        let key = (
            scoped_key(party.id()),
            scoped_key(quantity.id()),
            label.to_owned(),
        );
        let state = StreamTickState {
            party,
            quantity,
            stream_label: label.to_owned(),
            value: Q::one(),
            unit: UnitSpec::of(Dimension::Ratio, Denominator::One, PosQ::one()),
            valid_at: None,
            cut,
            stamp: Stamp {
                wall_ns: cut,
                monotonic_ns: cut,
            },
        };
        (key, state)
    }

    #[test]
    fn pricing_tick_filter_retains_publisher_and_quote_streams_and_excludes_unrelated_telemetry() {
        let mut published = BTreeMap::new();
        let (pub_key, pub_tick) = mk_tick(
            b"publisher",
            b"cfbenchmarks",
            b"cfbenchmarks",
            b"BRTI",
            "brti",
            1,
        );
        let (bid_key, bid_tick) = mk_tick(
            b"venue",
            b"deribit",
            b"deribit",
            b"BTC-PERP:bestBid",
            "BTC-PERP",
            2,
        );
        let (ask_key, ask_tick) = mk_tick(
            b"venue",
            b"deribit",
            b"deribit",
            b"BTC-PERP:ask",
            "BTC-PERP",
            3,
        );
        // Adversarial non-pricing telemetry (mimicking 400k+ sports game-stat milestones).
        let (stat_key, stat_tick) = mk_tick(
            b"venue",
            b"kalshi",
            b"live_data",
            b"milestone_stat_points",
            "uuid-1234",
            4,
        );
        // Adversarial mismatched quote label (`lhs != label`).
        let (bad_quote_key, bad_quote_tick) = mk_tick(
            b"venue",
            b"deribit",
            b"deribit",
            b"ETH-PERP:bestBid",
            "BTC-PERP",
            5,
        );
        for (k, v) in [
            (pub_key.clone(), pub_tick),
            (bid_key.clone(), bid_tick),
            (ask_key.clone(), ask_tick),
            (stat_key.clone(), stat_tick),
            (bad_quote_key.clone(), bad_quote_tick),
        ] {
            published.insert(k, v);
        }
        let filtered = filter_pricing_ticks(&published);
        assert!(filtered.contains_key(&pub_key), "publisher fixing tick must be retained");
        assert!(filtered.contains_key(&bid_key), "indicative :bestBid quote tick must be retained");
        assert!(filtered.contains_key(&ask_key), "indicative :ask quote tick must be retained");
        assert!(
            !filtered.contains_key(&stat_key),
            "unrelated venue telemetry tick must be excluded from Projector.ticks"
        );
        assert!(
            !filtered.contains_key(&bad_quote_key),
            "mismatched quote-label tick must be excluded from Projector.ticks"
        );
        assert_eq!(filtered.len(), 3);
    }
}
