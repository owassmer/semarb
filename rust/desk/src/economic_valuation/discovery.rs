//! One public discovery population and one same-cut physical route inventory.
//! A dependency is a query, not a settlement constraint. An unquoted member
//! stays in its population; no depth is minted by a top or by a group edge.
use super::{Corpus, Cursor, Key, Valuation, View};
use crate::economic::shadow::{delivery, Delivery};
use latent::discovery::{Domain, Kind};
use reading::governing::Input;
use std::collections::{BTreeMap, BTreeSet};
use view::{liquidity::LiquidityInventory, scoped_key};

pub struct Frontier {
    pub cut: u64,
    pub domain: Domain,
    pub inventory: LiquidityInventory,
    /// Public delivery programs, whether quoted or not. Authoritative
    /// depth is indexed separately; a shared asset never creates a fill.
    pub exchanges: BTreeMap<Key, Delivery>,
    pub exchange_errors: BTreeMap<Key, String>,
    /// Offsets into inventory.route_bindings at this cut only. Resource
    /// identities, not these offsets, constrain simultaneous uses.
    pub by_claim: BTreeMap<Key, Vec<usize>>,
    /// Observed book origins. Includes tops; not execution permission.
    pub origins: BTreeMap<Key, BTreeSet<String>>,
    pub faults: BTreeMap<Key, String>,
}

impl Frontier {
    /// Cold read using the public documents retained in the View. A reader
    /// with an archive should call Valuation::frontier on its loaded state.
    pub fn at(view: &View) -> Result<Self, String> {
        let claims = view
            .resolved_listings()
            .map(|l| l.agreement)
            .collect::<Vec<_>>();
        let mut valuation = Valuation::default();
        valuation.refresh(view, &Corpus::from_view(view), &claims, &[])?;
        valuation.frontier(view)
    }
}

impl Frontier {
    /// Partitions are computational, not probabilistic. Two components need
    /// not be independent: no product probabilities are constructed here.
    /// A transitive shared input connects the entire joint program even if
    /// the two extremes have no direct shared port. Physical aliases also
    /// compete in the same solve. Never join solely on cash denomination.
    pub fn components(&self, members: &BTreeSet<Key>) -> Vec<Vec<Key>> {
        let mut parent: BTreeMap<Key, Key> =
            members.iter().map(|k| (k.clone(), k.clone())).collect();
        fn root(p: &mut BTreeMap<Key, Key>, k: &Key) -> Key {
            let mut node = k.clone();
            while p[&node] != node {
                let next = p[&p[&node]].clone();
                p.insert(node, next.clone());
                node = next;
            }
            node
        }
        let mut link = |a: &Key, b: &Key| {
            let x = root(&mut parent, a);
            let y = root(&mut parent, b);
            if x < y {
                parent.insert(y, x);
            } else if y < x {
                parent.insert(x, y);
            }
        };
        for (anchor, keys) in &self.domain.groups {
            if anchor.kind != Kind::Measurement {
                continue;
            }
            let mut present = keys.intersection(members);
            if let Some(first) = present.next() {
                for other in present {
                    link(first, other);
                }
            }
        }
        let mut owners = BTreeMap::new();
        for key in members {
            for &index in self.by_claim.get(key).into_iter().flatten() {
                let route = &self.inventory.route_bindings[index];
                let book = (
                    &route.key.origin,
                    scoped_key(route.authoritative.listing.id()),
                );
                if let Some(other) = owners.insert(book, key) {
                    link(other, key);
                }
            }
        }
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for key in members {
            groups
                .entry(root(&mut parent, key))
                .or_default()
                .push(key.clone());
        }
        groups.into_values().collect()
    }
}

impl Cursor {
    pub fn frontier(&self, view: &View) -> Result<Frontier, String> {
        self.valuation().frontier(view)
    }
}

impl Valuation {
    pub fn frontier(&self, view: &View) -> Result<Frontier, String> {
        if self.cut() != view.cut_u64() {
            return Err("public discovery cut mismatch".into());
        }
        let at = view.current_utc().ok_or("missing public clock")?;
        let mut domain = Domain::default();
        let mut exchanges = BTreeMap::new();
        let mut exchange_errors = BTreeMap::new();
        let scopes = view
            .venue_terms()
            .values()
            .filter(|t| {
                matches!(&t.rule, view::VenueTermRule::ContractSpec(s) if s.exchange.is_some())
                    && view::terms::is_term_active_at(t, &at)
            })
            .collect::<Vec<_>>();
        for listing in view.resolved_listings() {
            domain.revise(None, Some(&listing));
            if !scopes.iter().any(|term| listing.belongs_to(&term.origin)) {
                continue;
            }
            let key = scoped_key(listing.agreement.id());
            match delivery(view, &listing) {
                Ok(Some(program)) => {
                    exchanges.insert(key, program);
                }
                Ok(None) => {}
                Err(reason) => {
                    exchange_errors.insert(key, reason);
                }
            }
        }
        // Ports also include units, guards and exercise decisions. Only D's
        // measurement inputs name a measurement. Neither a matching port
        // nor an exploratory reading narrows hard support.
        for (key, basis) in &self.bases {
            for (port, input) in &basis.inputs {
                if matches!(input, Input::Measurement | Input::Proposition | Input::Participant { .. }) {
                    domain.measurement(key, port, true);
                }
            }
        }
        let inventory = view.liquidity_inventory(&at);
        let mut by_claim = BTreeMap::<Key, Vec<usize>>::new();
        let mut origins = BTreeMap::<Key, BTreeSet<String>>::new();
        for (origin, key) in view.books().keys().chain(view.top_quotes().keys()) {
            origins
                .entry(key.clone())
                .or_default()
                .insert(origin.clone());
        }
        for (index, route) in inventory.route_bindings.iter().enumerate() {
            let key = scoped_key(route.key.listing.id());
            by_claim.entry(key).or_default().push(index);
        }
        if domain
            .groups
            .keys()
            .filter(|a| a.kind == Kind::Listing)
            .count()
            != view.resolved_listings().len()
        {
            return Err("listing census mismatch".into());
        }
        Ok(Frontier {
            cut: self.cut(),
            domain,
            inventory,
            exchanges,
            exchange_errors,
            by_claim,
            origins,
            faults: self.faults().clone(),
        })
    }
}
