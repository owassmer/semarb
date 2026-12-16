//! The market overlay can move at a fixed ledger cut. Conversely, a new
//! declaration or a keeper correction can revalue an unchanged bid.
use super::{BankrollState, Compiler, Folded, Key, Q, scoped_key};
use exact::instant::UtcInstant;
use std::collections::{BTreeMap, BTreeSet};
use view::{Listing, VenueTermRecord, VenueTermRule};

type Unit = (String, Key);
// Slot order preserves the original market traversal, including promotion
// of the preceding bid when a later listing disappears.
pub(super) type Bids = BTreeMap<Unit, BTreeMap<usize, Q>>;

#[derive(PartialEq, Eq)]
struct Rule {
    term: VenueTermRecord,
    records: Vec<exact::num::Mag>,
    publications: Vec<Option<u64>>,
}

fn active_rules(view: &Folded) -> BTreeMap<String, Vec<Rule>> {
    let mut rules = BTreeMap::<String, Vec<Rule>>::new();
    let Some(at) = view.current_utc() else { return rules };
    for term in view.all_structural_venue_terms() {
        if matches!(term.rule, VenueTermRule::ContractSpec(_) | VenueTermRule::TradingClose { .. })
            && view::terms::is_term_active_at(term, &at)
        {
            rules.entry(term.origin.clone()).or_default().push(Rule {
                records: view.venue_term_records(&term.origin, &term.id).to_vec(),
                publications: term.contract_citations().map(|c| {
                    view.term_publication(c).map(|r| r.observed_cut)
                }).collect(),
                term: term.clone(),
            });
        }
    }
    rules
}

struct Binding {
    dependencies: Vec<Key>,
    unit: Option<Unit>,
}

/// Owned by one follower epoch. Discard on reattachment with the book index.
#[derive(Default)]
pub struct BankrollIndex {
    cut: Option<u64>,
    numeraire: Option<Key>,
    origins: BTreeSet<String>,
    rules: BTreeMap<String, Vec<Rule>>,
    pending: BTreeSet<usize>,
    bindings: BTreeMap<usize, Binding>,
    readers: BTreeMap<Key, BTreeSet<usize>>,
    bids: Bids,
}

impl BankrollIndex {
    /// Keep changes even when preparation fails before the funding read.
    pub fn observe(&mut self, changed: &BTreeSet<usize>) {
        self.pending.extend(changed);
    }

    pub fn freeze(
        &mut self,
        view: &Folded,
        compiler: &mut Compiler,
        numeraire: Key,
        now: &UtcInstant,
    ) -> Result<BankrollState, String> {
        let origins = view.accounts().keys()
            .filter(|(_, _, asset)| *asset != numeraire)
            .map(|(origin, _, _)| origin.clone()).collect::<BTreeSet<_>>();
        let rules = active_rules(view);
        let changes = self.cut.and_then(|first| view.changed_declarations_since(first));
        let rebase = changes.is_none() || self.numeraire.as_ref() != Some(&numeraire);
        let mut rebind = BTreeSet::<usize>::new();
        if rebase {
            *self = Self::default();
        } else if let Some(keys) = changes {
            for key in keys {
                if let Some(slots) = self.readers.get(key) {
                    rebind.extend(slots);
                }
            }
        }
        let exchanges: Vec<_> = rules.iter().filter_map(|(origin, rules)| {
            rules.iter().any(|rule| matches!(&rule.term.rule,
                VenueTermRule::ContractSpec(spec) if spec.exchange.is_some()))
                .then_some(origin.clone())
        }).collect();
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
        if self.rules != rules {
            let changed: BTreeSet<_> = self.rules.keys().chain(rules.keys())
                .filter(|key| self.rules.get(*key) != rules.get(*key)).collect();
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
                let mut dependencies: Vec<_> = view.agreement_lineage(&cell.listing)
                    .iter().map(|a| scoped_key(a.id())).collect();
                let unit = view.listing(&cell.listing).and_then(|listing| {
                    for param in &listing.params {
                        if let exact::schema::ParamValue::Source { source } = &param.value {
                            dependencies.push(scoped_key(source.id()));
                        }
                    }
                    let Ok(Some(delivery)) = intake::forecast::delivery(view, &listing) else {
                        return None;
                    };
                    (scoped_key(delivery.exchange.quote.id()) == numeraire)
                        .then(|| (cell.origin.clone(), scoped_key(delivery.exchange.base.id())))
                });
                dependencies.sort_unstable();
                dependencies.dedup();
                for key in &dependencies {
                    self.readers.entry(key.clone()).or_default().insert(slot);
                }
                self.bindings.insert(slot, Binding { dependencies, unit });
            }
            if let Some(unit) = &self.bindings[&slot].unit {
                self.bids.entry(unit.clone()).or_default().insert(slot, level.price);
            }
        }
        self.origins = origins;
        self.rules = rules;
        self.cut = Some(view.cut_u64());
        self.numeraire = Some(numeraire.clone());
        BankrollState::with_marks(view, compiler, numeraire, now, &self.bids)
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
    let now = view.current_utc().unwrap();
    let mut index = BankrollIndex::default();
    let mut compiler = Compiler::default();
    let mut check = |view: &mut Folded| {
        index.observe(&view.market.take_changed_slots());
        let live = index.freeze(view, &mut compiler, usd.clone(), &now).unwrap();
        let cold = BankrollState::from_view(view, &mut compiler, usd.clone(), &now).unwrap();
        assert!(live.same_funding(&cold) && live.excluded == cold.excluded);
        index.bids.get(&key).and_then(|bids| bids.last_key_value()).map(|(_, q)| q.clone())
    };
    let original = view.market.book("coinbase", &listing.agreement).unwrap().bids.first().unwrap();
    check(view);
    let cut = view.cut_u64();
    view.apply(cut, stamp, &view::Event::BalanceAttested {
        origin: "coinbase".into(), account: "account".into(), asset: base,
        total_cash: Some(Q::one()), available: Some(Q::one()), hold: Some(Q::zero()),
        net_liquidation: None, as_of: None, includes: None, params: Vec::new(),
    });
    assert!(check(view) == Some(original.price.clone()));
    let snapshot = |price| view::Event::BookSnapshot {
        origin: "coinbase".into(), listing: listing.agreement.clone(),
        stream_id: 77, extent: exact::schema::BookExtent::Full, sequence: None,
        bids: vec![exact::schema::BookLevel { price, qty: original.qty.clone() }], asks: vec![],
    };
    view.market.retire_origin("coinbase");
    assert!(check(view).is_none());
    view.apply(cut + 1, stamp, &snapshot(Q::one()));
    assert!(check(view) == Some(Q::one()));
    view.apply(cut + 2, stamp, &snapshot(original.price.clone()));
    assert!(check(view) == Some(original.price.clone()));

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
    assert!(check(view).is_none());
    view.apply(cut + 4, stamp, &body.into_event());
    assert!(check(view) == Some(original.price));
}
