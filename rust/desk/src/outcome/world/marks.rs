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
/// Cross-pair asks keyed by `(origin, quote_asset)` -> `slot -> (base_asset, best_ask)` for
/// 1-hop executable liquidation marking (`bid(base/numeraire) / ask(base/quote)`) when a held
/// asset has no direct `asset/numeraire` orderbook on that venue.
type CrossAsks = BTreeMap<Unit, BTreeMap<usize, (Key, Q)>>;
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
    cross_quote: Option<Unit>,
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
    cross_asks: CrossAsks,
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
        self.freeze_with_shadow(view, compiler, numeraire, issued, clocks, false)
    }

    /// Freeze the live bankroll state, optionally admitting read-only C3 shadow pools whose
    /// sole non-fundable cause is missing custody inception (`Event::WordStated`).
    pub fn freeze_with_shadow(
        &mut self,
        view: &Folded,
        compiler: &mut Compiler,
        numeraire: Key,
        issued: Stamp,
        clocks: &MarketClocks,
        shadow_valuation: bool,
    ) -> Result<BankrollState, String> {
        let now = view::terms::utc_from_wall_ns(issued.wall_ns);
        self.freeze_at_mode(view, compiler, numeraire, &now, issued.monotonic_ns, clocks, shadow_valuation)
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
        self.freeze_at_mode(view, compiler, numeraire, now, monotonic, clocks, false)
    }

    #[allow(clippy::too_many_arguments)]
    fn freeze_at_mode(
        &mut self,
        view: &Folded,
        compiler: &mut Compiler,
        numeraire: Key,
        now: &UtcInstant,
        monotonic: u64,
        clocks: &MarketClocks,
        shadow_valuation: bool,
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
        let eligible = |slot: usize, schedules: &BTreeMap<String, Schedule>| {
            let cell = &view.market.cells()[slot];
            origins.contains(&cell.origin) && schedules.iter().any(|(origin, schedule)|
                schedule.exchange && Listing::registry_belongs_to(cell.listing.id().registry(), origin))
        };
        for origin in origins.symmetric_difference(&self.origins) {
            for &slot in view.market.slots_at(origin) {
                if self.bindings.contains_key(&slot) || eligible(slot, &self.schedules) {
                    rebind.insert(slot);
                }
            }
        }
        if !changed.is_empty() {
            for origin in origins.intersection(&self.origins) {
                for &slot in view.market.slots_at(origin) {
                    let registry = view.market.cells()[slot].listing.id().registry();
                    if (self.bindings.contains_key(&slot) || eligible(slot, &self.schedules))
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
            if !eligible(slot, &self.schedules) {
                continue;
            }
            let cell = &view.market.cells()[slot];
            let bid = cell.book.as_ref().and_then(|book| book.bids.first())
                .filter(|level| level.price.is_positive())
                .map(|level| level.price.clone());
            let ask = cell.book.as_ref().and_then(|book| book.asks.first())
                .filter(|level| level.price.is_positive())
                .map(|level| level.price.clone());
            if bid.is_none() && ask.is_none() {
                self.remove(slot);
                continue;
            }
            let mut cross_pair: Option<(Key, Key)> = None;
            if !self.bindings.contains_key(&slot) {
                let book = (cell.origin.clone(), scoped_key(cell.listing.id()));
                let mut dependencies = Vec::new();
                let mut close = ScheduledTradingClose::Absent;
                let pair = view.listing_with_lineage_at(&cell.listing, now).and_then(|(listing, lineage)| {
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
                    Some((
                        scoped_key(delivery.exchange.base.id()),
                        scoped_key(delivery.exchange.quote.id()),
                    ))
                });
                let (unit, cross_quote) = match pair {
                    Some((base, quote)) if quote == numeraire => {
                        (Some((cell.origin.clone(), base)), None)
                    }
                    Some((base, quote)) if base != numeraire && quote != numeraire => {
                        cross_pair = Some((base, quote.clone()));
                        (None, Some((cell.origin.clone(), quote)))
                    }
                    Some(_) | None => (None, None),
                };
                dependencies.push(book.1.clone());
                dependencies.sort_unstable();
                dependencies.dedup();
                for key in &dependencies {
                    self.readers.entry(key.clone()).or_default().insert(slot);
                }
                self.bindings.insert(slot, Binding { dependencies, unit, cross_quote, book, close });
            }
            if let Some(unit) = &self.bindings[&slot].unit {
                if let Some(price) = bid {
                    self.bids.entry(unit.clone()).or_default().insert(slot, price);
                } else if let Some(rows) = self.bids.get_mut(unit) {
                    rows.remove(&slot);
                    if rows.is_empty() {
                        self.bids.remove(unit);
                    }
                }
            }
            if let Some(quote_unit) = &self.bindings[&slot].cross_quote {
                if let Some(ask_price) = ask {
                    let base_key = match cross_pair {
                        Some((base, _)) => Some(base),
                        None => self
                            .cross_asks
                            .get(quote_unit)
                            .and_then(|rows| rows.get(&slot).map(|(b, _)| b.clone()))
                            .or_else(|| {
                                view.listing_with_lineage_at(&cell.listing, now).and_then(|(listing, _)| {
                                    match intake::forecast::delivery_at(view, &listing, now) {
                                        Ok(Some(d)) => Some(scoped_key(d.exchange.base.id())),
                                        Ok(None) | Err(_) => None,
                                    }
                                })
                            }),
                    };
                    if let Some(base) = base_key {
                        self.cross_asks
                            .entry(quote_unit.clone())
                            .or_default()
                            .insert(slot, (base, ask_price));
                    }
                } else if let Some(rows) = self.cross_asks.get_mut(quote_unit) {
                    rows.remove(&slot);
                    if rows.is_empty() {
                        self.cross_asks.remove(quote_unit);
                    }
                }
            }
        }
        self.origins = origins;
        self.cut = Some(view.cut_u64());
        self.numeraire = Some(numeraire.clone());
        self.marks.clear();
        let slot_live = |slot: usize,
                         origin: &str,
                         deadlines: &mut Deadlines|
         -> bool {
            let binding = &self.bindings[&slot];
            let agreement = &view.market.cells()[slot].listing;
            if !menu::listing_active(view, origin, agreement, now) {
                return false;
            }
            match &binding.close {
                ScheduledTradingClose::Declared(end) => {
                    if now.starts_at_or_after(end) {
                        return false;
                    }
                    deadlines.boundary(now, end);
                }
                ScheduledTradingClose::Conflicting(_) => return false,
                ScheduledTradingClose::Absent => {}
            }
            if let Some(time) = view.lifecycle(origin, agreement).and_then(|r| r.effective_at.as_ref()) {
                deadlines.boundary(now, time);
            }
            let Some(observed) = clocks.observed(&binding.book) else {
                return false;
            };
            if observed > monotonic {
                earliest(&mut deadlines.monotonic, observed);
                return false;
            }
            true
        };
        // Direct executable bid in the numeraire (`base/numeraire`), plus 1-hop executable
        // liquidation (`bid(bridge/numeraire) / ask(bridge/asset)`) when a held asset lacks a
        // direct numeraire orderbook on its origin (e.g. USDC via BTC-USDC -> BTC-USD).
        let mut missing_units: Vec<Unit> = Vec::new();
        for (origin, _, asset) in view.accounts().keys() {
            if *asset == numeraire {
                continue;
            }
            let unit = (origin.clone(), asset.clone());
            if self.marks.contains_key(&unit) {
                continue;
            }
            let mut found = false;
            if let Some(rows) = self.bids.get(&unit) {
                for (slot, price) in rows.iter().rev() {
                    if slot_live(*slot, origin, &mut deadlines) {
                        self.marks.insert(unit.clone(), price.clone());
                        found = true;
                        break;
                    }
                }
            }
            if !found && !missing_units.contains(&unit) {
                missing_units.push(unit);
            }
        }
        for unit in missing_units {
            let (origin, _) = &unit;
            let Some(bridges) = self.cross_asks.get(&unit) else {
                continue;
            };
            let mut best: Option<Q> = None;
            for (&ask_slot, (bridge_base, ask_price)) in bridges {
                if !ask_price.is_positive() || !slot_live(ask_slot, origin, &mut deadlines) {
                    continue;
                }
                let bridge_unit = (origin.clone(), bridge_base.clone());
                let Some(direct_rows) = self.bids.get(&bridge_unit) else {
                    continue;
                };
                let mut bridge_bid: Option<Q> = None;
                for (&bid_slot, bid_price) in direct_rows.iter().rev() {
                    if slot_live(bid_slot, origin, &mut deadlines) {
                        bridge_bid = Some(bid_price.clone());
                        break;
                    }
                }
                let Some(bid_price) = bridge_bid else {
                    continue;
                };
                if let Ok(implied) = proposer::qmath::q_div(&bid_price, ask_price) {
                    if implied.is_positive()
                        && best.as_ref().is_none_or(|prev| {
                            implied.compare(prev) == exact::num::Cmp::Greater
                        })
                    {
                        best = Some(implied);
                    }
                }
            }
            if let Some(rate) = best {
                self.marks.insert(unit, rate);
            }
        }
        self.deadlines = deadlines;
        BankrollState::with_marks_mode(
            view,
            compiler,
            numeraire,
            now,
            &self.marks,
            shadow_valuation,
        )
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
            if let Some(bids) = self.bids.get_mut(&unit) {
                bids.remove(&slot);
                if bids.is_empty() {
                    self.bids.remove(&unit);
                }
            }
        }
        if let Some(quote_unit) = binding.cross_quote {
            if let Some(asks) = self.cross_asks.get_mut(&quote_unit) {
                asks.remove(&slot);
                if asks.is_empty() {
                    self.cross_asks.remove(&quote_unit);
                }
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
    // Continuous-socket books remain valid past the retired 2 s window until retired,
    // closed, or superseded by a governing term boundary (never artificially expiring quiet books).
    let quiet_later = Stamp {
        monotonic_ns: stamp.monotonic_ns + 20_000_000_000,
        ..stamp
    };
    assert!(check(view, quiet_later).0 == Some(original.price.clone()));
    assert!(check(view, quiet_later).1.is_none());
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

#[test]
fn transitive_one_hop_book_marks_held_asset_without_direct_numeraire_pair() {
    use exact::name::{Asset, Agreement, Quantity, Scoped};
    use exact::schema::{Param, ParamValue};
    let (mut fold, _) = crate::markout::tests::coinbase_book();
    let view = fold.folded_mut();
    let btc_usd = view.resolved_listing_by_code("coinbase", "BTC-USD").unwrap();
    let delivery = intake::forecast::delivery(view, &btc_usd).unwrap().unwrap();
    let usd = scoped_key(delivery.exchange.quote.id());
    let btc_bid = view
        .market
        .book("coinbase", &btc_usd.agreement)
        .unwrap()
        .bids
        .first()
        .unwrap()
        .price
        .clone();
    let usdc = Asset::of(Scoped::of(b"asset", b"USDC"));
    let usdc_unit = ("coinbase".to_owned(), scoped_key(usdc.id()));
    let stamp = view.last_stamp().unwrap();
    let cut = view.cut_u64();

    // Hold USDC on Coinbase with NO direct USDC-USD orderbook, plus a live BTC-USDC book.
    view.apply(cut + 1, stamp, &view::Event::BalanceAttested {
        origin: "coinbase".into(),
        account: "spot".into(),
        asset: usdc.clone(),
        total_cash: Some(Q::from_u64(100)),
        available: Some(Q::from_u64(100)),
        hold: Some(Q::zero()),
        net_liquidation: None,
        as_of: None,
        includes: None,
        params: Vec::new(),
    });
    let btc_usdc_listing = Agreement::of(Scoped::of(b"coinbase product", b"BTC-USDC"));
    let mut params: Vec<Param> = btc_usd
        .params
        .iter()
        .filter(|p| p.quantity.id().code() != b"quote_currency")
        .cloned()
        .collect();
    params.push(Param {
        quantity: Quantity::of(Scoped::of(b"param", b"quote_currency")),
        value: ParamValue::Asset { asset: usdc },
    });
    view.apply(cut + 2, stamp, &view::Event::ListingDeclared {
        listing: btc_usdc_listing.clone(),
        constituting_source: btc_usd.constituting_source.clone(),
        params,
        legs: Vec::new(),
    });
    // Ask on BTC-USDC is `btc_bid * 1001 / 1000`, so 1-hop executable rate is `1000 / 1001`.
    let bridge_ask = btc_bid
        .mul(&Q::from_u64(1001))
        .over(exact::num::Sign::Pos, &exact::num::PosQ::whole(exact::num::PosMag::from_u64(1000).unwrap()));
    view.apply(cut + 3, stamp, &view::Event::BookSnapshot {
        origin: "coinbase".into(),
        stream_id: 88,
        listing: btc_usdc_listing,
        extent: exact::schema::BookExtent::Full,
        bids: vec![],
        asks: vec![exact::schema::BookLevel { price: bridge_ask, qty: Q::one() }],
        sequence: None,
    });

    let mut index = BankrollIndex::default();
    let mut compiler = Compiler::default();
    index.observe(&view.market.take_changed_slots());
    let clocks = MarketClocks::at(&view.market, view.cut_u64());
    let bankroll = index.freeze(view, &mut compiler, usd.clone(), stamp, &clocks).unwrap();
    let expected = Q::from_u64(1000)
        .over(exact::num::Sign::Pos, &exact::num::PosQ::whole(exact::num::PosMag::from_u64(1001).unwrap()));
    assert!(
        index.marks.get(&usdc_unit) == Some(&expected),
        "1-hop BTC-USDC -> BTC-USD must mark USDC at exact executable rate",
    );
    let mut cold_idx = BankrollIndex::default();
    let cold = cold_idx.freeze(view, &mut compiler, usd, stamp, &clocks).unwrap();
    assert!(index.marks == cold_idx.marks && bankroll.same_funding(&cold));
}
