//! The market overlay can move at a fixed ledger cut. Conversely, a new
//! declaration or a keeper correction can revalue an unchanged bid.
use super::{BankrollState, Compiler, Folded, Key, Q, scoped_key};
use exact::instant::UtcInstant;
use std::collections::{BTreeMap, BTreeSet};
use view::{Listing, Stamp, VenueTermRecord, VenueTermRule};
use view::market::MarketClocks;
use view::state::ScheduledTradingClose;
use super::super::menu;

type Unit = (String, Key);
// Slot order preserves the original market traversal, including promotion
// of the preceding bid when a later listing disappears.
type Bids = BTreeMap<Unit, BTreeMap<usize, Q>>;
pub(super) type Marks = BTreeMap<Unit, Q>;

#[derive(Default)]
struct Deadlines {
    monotonic: Option<u64>,
    utc: Option<u64>,
}

fn earliest(bound: &mut Option<u64>, ns: u64) {
    if bound.is_none_or(|old| ns < old) {
        *bound = Some(ns);
    }
}

impl Deadlines {
    fn boundary(&mut self, at: &UtcInstant, time: &UtcInstant) {
        use exact::num::{Int, Sign};
        if !at.starts_at_or_after(time) {
            if let Int::Of { sign: Sign::Pos, mag } = time.ticks_ns() {
                let ticks = mag.as_mag();
                if ticks.limb_len() == 1 {
                    earliest(&mut self.utc, ticks.limb_at(0));
                }
            }
        }
    }
}

#[derive(PartialEq, Eq)]
struct Rule {
    term: VenueTermRecord,
    records: Vec<exact::num::Mag>,
    publications: Vec<Option<u64>>,
}

/// The maximal interval containing the issuance instant on which the
/// active structural terms are unchanged. Both clock directions matter.
#[derive(Default)]
struct Schedule {
    from: Option<UtcInstant>,
    until: Option<UtcInstant>,
    sources: BTreeSet<Key>,
    rules: Vec<Rule>,
    exchange: bool,
}

impl Schedule {
    fn contains(&self, now: &UtcInstant) -> bool {
        self.from.as_ref().is_none_or(|t| now.starts_at_or_after(t))
            && self.until.as_ref().is_none_or(|t| !now.starts_at_or_after(t))
    }

    fn read(view: &Folded, origin: &str, now: &UtcInstant) -> Self {
        let mut schedule = Self::default();
        for term in view.structural_venue_terms_for(origin) {
            let contract = matches!(term.rule, VenueTermRule::ContractSpec(_) | VenueTermRule::TradingClose { .. });
            if !contract && !matches!(term.rule, VenueTermRule::CapitalEnvironment(_)) {
                continue;
            }
            for time in term.effective_from.iter().chain(&term.effective_until) {
                if now.starts_at_or_after(time) {
                    if schedule.from.as_ref().is_none_or(|past| time.starts_at_or_after(past)) {
                        schedule.from = Some(time.clone());
                    }
                } else if schedule.until.as_ref().is_none_or(|next| next.starts_at_or_after(time)) {
                    schedule.until = Some(time.clone());
                }
            }
            if contract && view::terms::is_term_active_at(term, now) {
                schedule.exchange |= matches!(&term.rule,
                    VenueTermRule::ContractSpec(spec) if spec.exchange.is_some());
                let publications = term.contract_citations().map(|citation| {
                    schedule.sources.insert(scoped_key(citation.version.source.id()));
                    view.term_publication(citation).map(|row| row.observed_cut)
                }).collect();
                schedule.rules.push(Rule {
                    records: view.venue_term_records(origin, &term.id).to_vec(),
                    publications,
                    term: term.clone(),
                });
            }
        }
        schedule
    }
}

struct Binding {
    dependencies: Vec<Key>,
    unit: Option<Unit>,
    book: (String, Key),
    close: ScheduledTradingClose,
}

/// Owned by one follower epoch. Discard on reattachment with the book index.
#[derive(Default)]
pub struct BankrollIndex {
    cut: Option<u64>,
    numeraire: Option<Key>,
    origins: BTreeSet<String>,
    schedules: BTreeMap<String, Schedule>,
    pending: BTreeSet<usize>,
    bindings: BTreeMap<usize, Binding>,
    readers: BTreeMap<Key, BTreeSet<usize>>,
    bids: Bids,
    marks: Marks,
    deadlines: Deadlines,
}

impl BankrollIndex {
    /// Keep changes even when preparation fails before the funding read.
    pub fn observe(&mut self, changed: &BTreeSet<usize>) {
        self.pending.extend(changed);
    }

    /// Earliest independent wakeups in monotonic and Unix nanoseconds.
    pub fn next_deadline(&self) -> (Option<u64>, Option<u64>) {
        (self.deadlines.monotonic, self.deadlines.utc)
    }

    pub fn freeze(
        &mut self,
        view: &Folded,
        compiler: &mut Compiler,
        numeraire: Key,
        issued: Stamp,
        clocks: &MarketClocks,
    ) -> Result<BankrollState, String> {
        let now = view::terms::utc_from_wall_ns(issued.wall_ns);
        self.freeze_at(view, compiler, numeraire, &now, issued.monotonic_ns, clocks)
    }

    pub(super) fn freeze_at(
        &mut self,
        view: &Folded,
        compiler: &mut Compiler,
        numeraire: Key,
        now: &UtcInstant,
        monotonic: u64,
        clocks: &MarketClocks,
    ) -> Result<BankrollState, String> {
        let origins = view.accounts().keys()
            .filter(|(_, _, asset)| *asset != numeraire)
            .map(|(origin, _, _)| origin.clone()).collect::<BTreeSet<_>>();
        let mut deadlines = Deadlines::default();
        let mut refresh = BTreeSet::new();
        let changes = self.cut.and_then(|first| view.changed_declarations_since(first));
        let rebase = changes.is_none() || self.numeraire.as_ref() != Some(&numeraire);
        let mut rebind = BTreeSet::<usize>::new();
        if rebase {
            *self = Self::default();
            refresh.extend(view.all_structural_venue_terms().map(|term| term.origin.clone()));
        } else if let Some(keys) = changes {
            let first = self.cut.expect("retained declaration frontier");
            refresh.extend(view.changed_contract_origins_since(first).expect("same frontier").cloned());
            for (origin, schedule) in &self.schedules {
                if !schedule.contains(now) {
                    refresh.insert(origin.clone());
                }
            }
            for key in keys {
                for (origin, schedule) in &self.schedules {
                    if schedule.sources.contains(key) {
                        refresh.insert(origin.clone());
                    }
                }
                if let Some(slots) = self.readers.get(key) {
                    rebind.extend(slots);
                }
            }
        }
        let mut changed = BTreeSet::new();
        for origin in refresh {
            let next = Schedule::read(view, &origin, now);
            if self.schedules.get(&origin).is_none_or(|old| old.rules != next.rules) {
                changed.insert(origin.clone());
            }
            self.schedules.insert(origin, next);
        }
        for end in self.schedules.values().filter_map(|schedule| schedule.until.as_ref()) {
            deadlines.boundary(now, end);
        }
        let exchanges: Vec<_> = self.schedules.iter().filter(|(_, schedule)| schedule.exchange)
            .map(|(origin, _)| origin).collect();
        let eligible = |slot: usize| {
            let cell = &view.market.cells()[slot];
            origins.contains(&cell.origin) && exchanges.iter().any(|origin|
                Listing::registry_belongs_to(cell.listing.id().registry(), origin))
        };
        for origin in origins.symmetric_difference(&self.origins) {
            for &slot in view.market.slots_at(origin) {
                if self.bindings.contains_key(&slot) || eligible(slot) {
                    rebind.insert(slot);
                }
            }
        }
        if !changed.is_empty() {
            for origin in origins.intersection(&self.origins) {
                for &slot in view.market.slots_at(origin) {
                    let registry = view.market.cells()[slot].listing.id().registry();
                    if (self.bindings.contains_key(&slot) || eligible(slot))
                        && changed.iter().any(|key| Listing::registry_belongs_to(registry, key))
                    {
                        rebind.insert(slot);
                    }
                }
            }
        }
        for &slot in &rebind {
            self.remove(slot);
        }
        self.pending.append(&mut rebind);
        for slot in std::mem::take(&mut self.pending) {
            if !eligible(slot) {
                continue;
            }
            let cell = &view.market.cells()[slot];
            let bid = cell.book.as_ref().and_then(|book| book.bids.first())
                .filter(|level| level.price.is_positive());
            let Some(level) = bid else {
                self.remove(slot);
                continue;
            };
            if !self.bindings.contains_key(&slot) {
                let book = (cell.origin.clone(), scoped_key(cell.listing.id()));
                let mut dependencies = Vec::new();
                let mut close = ScheduledTradingClose::Absent;
                let unit = view.listing_with_lineage_at(&cell.listing, now).and_then(|(listing, lineage)| {
                    dependencies = lineage;
                    close = listing.scheduled_trading_close();
                    for param in &listing.params {
                        if let exact::schema::ParamValue::Source { source } = &param.value {
                            dependencies.push(scoped_key(source.id()));
                        }
                    }
                    let Ok(Some(delivery)) = intake::forecast::delivery_at(view, &listing, now) else {
                        return None;
                    };
                    (scoped_key(delivery.exchange.quote.id()) == numeraire)
                        .then(|| (cell.origin.clone(), scoped_key(delivery.exchange.base.id())))
                });
                dependencies.push(book.1.clone());
                dependencies.sort_unstable();
                dependencies.dedup();
                for key in &dependencies {
                    self.readers.entry(key.clone()).or_default().insert(slot);
                }
                self.bindings.insert(slot, Binding { dependencies, unit, book, close });
            }
            if let Some(unit) = &self.bindings[&slot].unit {
                self.bids.entry(unit.clone()).or_default().insert(slot, level.price);
            }
        }
        self.origins = origins;
        self.cut = Some(view.cut_u64());
        self.numeraire = Some(numeraire.clone());
        self.marks.clear();
        // A socket heartbeat can refresh many books without a price change.
        // Probe only the collateral units held and stop at the first live bid.
        for (origin, _, asset) in view.accounts().keys() {
            let unit = (origin.clone(), asset.clone());
            let Some(rows) = self.bids.get(&unit) else { continue };
            if self.marks.contains_key(&unit) {
                continue;
            }
            for (slot, price) in rows.iter().rev() {
                let binding = &self.bindings[slot];
                let agreement = &view.market.cells()[*slot].listing;
                if !menu::listing_active(view, origin, agreement, now) {
                    continue;
                }
                match &binding.close {
                    ScheduledTradingClose::Declared(end) => {
                        if now.starts_at_or_after(end) {
                            continue;
                        }
                        deadlines.boundary(now, end);
                    }
                    ScheduledTradingClose::Conflicting(_) => continue,
                    ScheduledTradingClose::Absent => {}
                }
                if let Some(time) = view.lifecycle(origin, agreement).and_then(|r| r.effective_at.as_ref()) {
                    deadlines.boundary(now, time);
                }
                let Some(observed) = clocks.observed(&binding.book) else { continue };
                if observed > monotonic {
                    earliest(&mut deadlines.monotonic, observed);
                    continue;
                }
                if menu::current_at(observed, monotonic, true).is_err() {
                    continue;
                }
                earliest(&mut deadlines.monotonic, observed + menu::validity_ns(true));
                self.marks.insert(unit, price.clone());
                break;
            }
        }
        self.deadlines = deadlines;
        BankrollState::with_marks(view, compiler, numeraire, now, &self.marks)
    }

    fn remove(&mut self, slot: usize) {
        let Some(binding) = self.bindings.remove(&slot) else { return };
        for key in binding.dependencies {
            let slots = self.readers.get_mut(&key).expect("registered dependency");
            slots.remove(&slot);
            if slots.is_empty() {
                self.readers.remove(&key);
            }
        }
        if let Some(unit) = binding.unit {
            let bids = self.bids.get_mut(&unit).expect("registered bid");
            bids.remove(&slot);
            if bids.is_empty() {
                self.bids.remove(&unit);
            }
        }
    }
}

#[test]
fn recorded_exchange_bid_tracks_wallet_arrival_and_retirement() {
    let (mut fold, _) = crate::markout::tests::coinbase_book();
    let view = fold.folded_mut();
    let listing = view.resolved_listing_by_code("coinbase", "BTC-USD").unwrap();
    let delivery = intake::forecast::delivery(view, &listing).unwrap().unwrap();
    let usd = scoped_key(delivery.exchange.quote.id());
    let base = delivery.exchange.base;
    let key = ("coinbase".to_owned(), scoped_key(base.id()));
    let stamp = view.last_stamp().unwrap();
    let mut index = BankrollIndex::default();
    let mut compiler = Compiler::default();
    let mut check = |view: &mut Folded, issued: Stamp| {
        index.observe(&view.market.take_changed_slots());
        let clocks = MarketClocks::at(&view.market, view.cut_u64());
        let live = index.freeze(view, &mut compiler, usd.clone(), issued, &clocks).unwrap();
        let mut rebuilt = BankrollIndex::default();
        let cold = rebuilt.freeze(view, &mut compiler, usd.clone(), issued, &clocks).unwrap();
        assert!(index.marks == rebuilt.marks);
        assert_eq!(index.next_deadline(), rebuilt.next_deadline());
        assert!(live.same_funding(&cold) && live.excluded == cold.excluded);
        (index.marks.get(&key).cloned(), index.next_deadline().0)
    };
    let original = view.market.book("coinbase", &listing.agreement).unwrap().bids.first().unwrap();
    check(view, stamp);
    let cut = view.cut_u64();
    view.apply(cut, stamp, &view::Event::BalanceAttested {
        origin: "coinbase".into(), account: "account".into(), asset: base,
        total_cash: Some(Q::one()), available: Some(Q::one()), hold: Some(Q::zero()),
        net_liquidation: None, as_of: None, includes: None, params: Vec::new(),
    });
    assert!(check(view, stamp).0 == Some(original.price.clone()));
    let expiry = check(view, stamp).1.expect("live bid has an expiry");
    let before = Stamp { monotonic_ns: expiry - 1, ..stamp };
    let expired = Stamp { monotonic_ns: expiry, ..stamp };
    assert!(check(view, before).0 == Some(original.price.clone()));
    assert!(check(view, expired).0.is_none());
    assert!(check(view, expired).1.is_none());
    let snapshot = |price| view::Event::BookSnapshot {
        origin: "coinbase".into(), listing: listing.agreement.clone(),
        stream_id: 77, extent: exact::schema::BookExtent::Full, sequence: None,
        bids: vec![exact::schema::BookLevel { price, qty: original.qty.clone() }], asks: vec![],
    };
    view.market.retire_origin("coinbase");
    assert!(check(view, stamp).0.is_none());
    view.apply(cut + 1, stamp, &snapshot(Q::one()));
    assert!(check(view, stamp).0 == Some(Q::one()));
    view.apply(cut + 2, stamp, &snapshot(original.price.clone()));
    assert!(check(view, stamp).0 == Some(original.price.clone()));

    // A new governing dependency fences the mark until its body arrives.
    // Neither receipt publishes a new market cell.
    use exact::name::{Quantity, Scoped, Source};
    let source = Source::of(Scoped::of(b"url", b"exchange-control"));
    let body = view::RetainedSourceDocument::from_bytes(source.clone(), b"terms".to_vec());
    view.apply(cut + 3, stamp, &view::Event::ListingDeclared {
        listing: listing.agreement,
        constituting_source: listing.constituting_source,
        params: vec![exact::schema::Param {
            quantity: Quantity::of(Scoped::of(b"term", b"authority")),
            value: exact::schema::ParamValue::Source { source },
        }],
        legs: vec![],
    });
    assert!(check(view, stamp).0.is_none());
    view.apply(cut + 4, stamp, &body.into_event());
    assert!(check(view, stamp).0 == Some(original.price.clone()));

    let mut term = view.public_spec(&view.resolved_listing_by_code("coinbase", "BTC-USD").unwrap())
        .unwrap().unwrap().0.clone();
    let boundary = stamp.wall_ns + 1;
    term.effective_until = Some(view::terms::utc_from_wall_ns(boundary));
    view.apply(cut + 5, stamp, &view::Event::VenueTermDeclared(term));
    assert!(check(view, stamp).0 == Some(original.price.clone()));
    assert!(check(view, Stamp { wall_ns: boundary, ..stamp }).0.is_none());
    assert!(check(view, stamp).0 == Some(original.price));
}
