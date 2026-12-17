//! Reverse dependencies for transported indications and the exact world
//! relation. Transport consumes books. Projection consumes only direct and
//! transported marginals, so these two layers are acyclic.
use super::{block, laws, unlink, Cut, Market, Name, Publisher, Snapshot, Updates};
use crate::outcome::{
    credal::CredalSet,
    menu::claim_key,
    observation::{delta::Block, SegmentId},
    upstream::cross,
    world::WorldDomain,
};
use reading::semantic::egraph::{Allowed, JointFactor};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use view::Key;

#[derive(Default)]
pub(super) struct Links {
    factors: BTreeMap<Key, Vec<Arc<JointFactor>>>,
    by_source: BTreeMap<Key, BTreeSet<Key>>,
    by_label: BTreeMap<Vec<u8>, BTreeSet<Key>>,
    domains: BTreeMap<Name, Arc<WorldDomain>>,
    incident: BTreeMap<Name, BTreeSet<Name>>,
    projected: BTreeMap<Name, BTreeMap<Name, Vec<Name>>>,
}

impl Links {
    fn refresh_factors(
        &mut self,
        cut: &Cut<'_>,
        reset: bool,
        mut touched: BTreeSet<Key>,
    ) -> BTreeSet<Key> {
        if !reset && touched.is_empty() {
            return touched;
        }
        // A semantic publication includes every participant before and
        // after a factor mutation. Reindex all factors of a changed target.
        for target in &touched {
            if let Some(old) = self.factors.remove(target) {
                for factor in old {
                    for claim in &factor.claims {
                        let source = claim_key(claim);
                        unlink(&mut self.by_source, &source, target);
                        if !self.by_source.contains_key(&source) {
                            unlink(&mut self.by_label, &source.1, &source);
                        }
                    }
                }
            }
        }
        if let Some(changes) = cut.changes.filter(|_| !reset) {
            // All indexed rows borrow one immutable relation for this cut.
            // Pointer identity is local to this fold, never a published key.
            let mut shared = BTreeMap::new();
            for target in &touched {
                for factor in changes.semantic.factors(target) {
                    if matches!(factor.allowed, Allowed::Rows(_)) {
                        let row = shared
                            .entry(std::ptr::from_ref(factor))
                            .or_insert_with(|| Arc::new(factor.clone()));
                        self.attach(target, row.clone());
                    }
                }
            }
        } else {
            for factor in cut
                .lowered
                .factors
                .iter()
                .chain(&cut.lowered.credal_factors)
            {
                if !matches!(factor.allowed, Allowed::Rows(_)) {
                    continue;
                }
                let shared = Arc::new(factor.clone());
                for key in factor.claims.iter().map(claim_key).collect::<BTreeSet<_>>() {
                    self.attach(&key, shared.clone());
                    touched.insert(key);
                }
            }
        }
        touched
    }

    fn attach(&mut self, target: &Key, factor: Arc<JointFactor>) {
        for source in factor.claims.iter().map(claim_key) {
            self.by_source
                .entry(source.clone())
                .or_default()
                .insert(target.clone());
            self.by_label
                .entry(source.1.clone())
                .or_default()
                .insert(source);
        }
        self.factors.entry(target.clone()).or_default().push(factor);
    }

    fn refresh_domains(
        &mut self,
        cut: &Cut<'_>,
        reset: bool,
        changed: &mut BTreeSet<Name>,
    ) -> BTreeSet<Name> {
        let mut dirty = BTreeSet::new();
        let names = cut.changes.map(|c| c.names);
        if !reset && names.is_none_or(BTreeSet::is_empty) {
            return dirty;
        }
        if let Some(changed) = names {
            for name in changed {
                if let Some(ids) = self.incident.get(name) {
                    dirty.extend(ids.iter().cloned());
                }
            }
        }
        for id in &dirty {
            if let Some(old) = self.domains.remove(id) {
                for claim in &old.claims {
                    changed.insert((claim.origin.clone(), claim.listing.clone()));
                    unlink(
                        &mut self.incident,
                        &(claim.origin.clone(), claim.listing.clone()),
                        id,
                    );
                }
            }
        }
        let positions: BTreeSet<_> = cut
            .changes
            .into_iter()
            .filter(|_| !reset)
            .flat_map(|change| {
                change
                    .names
                    .iter()
                    .flat_map(|name| change.menu.positions(name))
            })
            .map(|&(scope, _)| scope)
            .collect();
        let all = cut
            .scoped
            .menus
            .iter()
            .take(if reset { cut.scoped.menus.len() } else { 0 });
        for menu in all.chain(positions.into_iter().map(|i| &cut.scoped.menus[i])) {
            let domain = &menu.domain;
            if domain.claims.len() <= 1 {
                continue;
            }
            let key = |c: &crate::outcome::world::ClaimEntry| (c.origin.clone(), c.listing.clone());
            let id = key(&domain.claims[0]);
            for claim in &domain.claims {
                self.incident
                    .entry(key(claim))
                    .or_default()
                    .insert(id.clone());
            }
            self.domains.insert(id.clone(), domain.clone());
            dirty.insert(id);
        }
        dirty
    }

    pub(super) fn advance(
        &mut self,
        cut: &Cut<'_>,
        snapshot: &Snapshot,
        market: &Market<'_>,
        inputs: (&BTreeSet<Key>, &BTreeSet<Vec<u8>>),
        reset: bool,
        publication: (&Publisher, &mut Updates),
    ) -> BTreeSet<Name> {
        let (market_keys, labels) = inputs;
        let (prior, updates) = publication;
        let mut targets = self.refresh_factors(cut, reset, snapshot.listings.clone());
        let mut changed = BTreeSet::new();
        let mut dirty = if snapshot.menu_changed {
            self.refresh_domains(cut, reset, &mut changed)
        } else {
            BTreeSet::new()
        };
        // A structural revision can alter a conditional projection even
        // when the current marginal happens to be unchanged.
        for id in &dirty {
            if let Some(domain) = self.domains.get(id) {
                changed.extend(
                    domain
                        .claims
                        .iter()
                        .map(|c| (c.origin.clone(), c.listing.clone())),
                );
            }
        }
        for name in &snapshot.touched {
            if self.factors.contains_key(&name.1) {
                targets.insert(name.1.clone());
            }
        }
        let streams = labels
            .iter()
            .filter_map(|label| self.by_label.get(label))
            .flatten();
        for key in market_keys.iter().chain(streams) {
            if let Some(users) = self.by_source.get(key) {
                targets.extend(users.iter().cloned());
            }
        }
        let mut affected = BTreeSet::new();
        for key in targets {
            let id = SegmentId::Transport(key.clone());
            if let Some(old) = prior.block(&id) {
                affected.extend(old.guards.keys().cloned());
            }
            let next = self
                .factors
                .get(&key)
                .filter(|_| snapshot.projection.members.contains_key(&key))
                .map(|factors| {
                    let mut output = Block::default();
                    market.transport(&key, factors, &snapshot.projection, &mut output);
                    affected.extend(output.guards.keys().cloned());
                    output
                });
            updates.insert(id, next);
        }
        for id in updates.keys() {
            if let SegmentId::Marginal(name) = id {
                affected.insert(name.clone());
            }
        }
        for name in affected {
            if let Some(ids) = self.incident.get(&name) {
                dirty.extend(ids.iter().cloned());
            }
        }
        for id in dirty {
            let output_id = SegmentId::Projection(id.clone());
            let old = self.projected.remove(&id);
            let Some(domain) = self.domains.get(&id) else {
                if let Some(previous) = old {
                    changed.extend(previous.into_keys());
                }
                updates.insert(output_id, None);
                continue;
            };
            let mut refs = Vec::new();
            let mut guards = BTreeMap::<Name, Vec<view::QuoteGuard>>::new();
            for claim in &domain.claims {
                let name = (claim.origin.clone(), claim.listing.clone());
                for input in [
                    SegmentId::Marginal(name.clone()),
                    SegmentId::Transport(name.1.clone()),
                ] {
                    for law in laws(prior, updates, &input) {
                        if matches!(law,crate::outcome::credal::Law::World {at,..}
                            if matches!(at.as_ref(),[(o,k,_)] if o == &name.0 && k == &name.1))
                        {
                            refs.push(law);
                        }
                    }
                    if let Some(deps) =
                        block(prior, updates, &input).and_then(|b| b.guards.get(&name))
                    {
                        guards
                            .entry(name.clone())
                            .or_default()
                            .extend_from_slice(deps);
                    }
                }
            }
            let mut output = Block::default();
            let (rows, links) = cross::project(
                domain,
                refs.into_iter(),
                &guards,
                &mut output.guards,
                |why| *output.refusals.entry(why.to_owned()).or_default() += 1,
            );
            output.laws = rows;
            if old.as_ref() != Some(&links) {
                if let Some(previous) = old {
                    changed.extend(previous.into_keys());
                }
                changed.extend(links.keys().cloned());
            }
            self.projected.insert(id, links);
            updates.insert(output_id, Some(output));
        }
        changed
    }

    pub(super) fn cover_batch(
        &self,
        templates: &mut [crate::outcome::upstream::conditional::Template],
        refusals: &mut BTreeMap<String, u64>,
    ) {
        let Some(first) = templates.first() else {
            return;
        };
        let shared = templates.iter().all(|t| t.claims == first.claims);
        if !shared {
            for template in templates {
                self.cover(&mut template.claims, &mut template.credal, refusals);
            }
            return;
        }
        let mut domains = BTreeSet::new();
        let mut base_covered = BTreeSet::new();
        for claim in &first.claims {
            base_covered.insert(claim.clone());
            for domain in self.incident.get(claim).into_iter().flatten() {
                domains.insert(domain);
                if let Some(targets) = self
                    .projected
                    .get(domain)
                    .and_then(|links| links.get(claim))
                {
                    base_covered.extend(targets.iter().cloned());
                }
            }
        }
        if domains.is_empty() {
            return;
        }
        let empty_guards = BTreeMap::new();
        let mut empty_out = BTreeMap::new();
        for template in templates {
            let mut covered = base_covered.clone();
            let mut projected = Vec::new();
            for &id in &domains {
                empty_out.clear();
                let (rows, links) = cross::project(
                    &self.domains[id],
                    template.credal.laws.iter(),
                    &empty_guards,
                    &mut empty_out,
                    |why| *refusals.entry(why.to_owned()).or_default() += 1,
                );
                covered.extend(links.into_values().flatten());
                projected.extend(rows);
            }
            template.credal.laws.extend(projected);
            template.claims = covered.into_iter().collect();
        }
    }

    pub(super) fn cover(
        &self,
        claims: &mut Vec<Name>,
        credal: &mut CredalSet,
        refusals: &mut BTreeMap<String, u64>,
    ) {
        let mut domains = BTreeSet::new();
        let mut covered = BTreeSet::new();
        for claim in claims.iter() {
            covered.insert(claim.clone());
            for domain in self.incident.get(claim).into_iter().flatten() {
                domains.insert(domain);
                if let Some(targets) = self
                    .projected
                    .get(domain)
                    .and_then(|links| links.get(claim))
                {
                    covered.extend(targets.iter().cloned());
                }
            }
        }
        // Only the replacement draw is valid under this publication guard.
        // Reproject it across every incident certified domain, including a
        // consequence that had no informative bound at the original cut.
        let mut projected = Vec::new();
        for id in domains {
            let (rows, links) = cross::project(
                &self.domains[id],
                credal.laws.iter(),
                &BTreeMap::new(),
                &mut BTreeMap::new(),
                |why| *refusals.entry(why.to_owned()).or_default() += 1,
            );
            covered.extend(links.into_values().flatten());
            projected.extend(rows);
        }
        credal.laws.extend(projected);
        *claims = covered.into_iter().collect();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::observation::ConditionalLaw;
    use crate::outcome::{
        credal::{CredalSet, Law},
        world::{ClaimEntry, ScopeFactor},
        Resolution,
    };
    use exact::num::Q;

    #[test]
    fn trigger_reprices_a_link_without_a_live_marginal_and_respects_independent_void() {
        let (_, listing, venue, settlement, ..) = crate::outcome::tests::eth_market();
        let claim = |origin: &str, void| ClaimEntry {
            origin: origin.to_owned(),
            listing: view::scoped_key(listing.id()),
            venue: venue.clone(),
            settlement: settlement.clone(),
            admits_void_refund: void,
            close: None,
        };
        let yes = Resolution::Determined(Q::one());
        let no = Resolution::Determined(Q::zero());
        let factor = ScopeFactor::Rows {
            claims: vec![0, 1],
            rows: vec![
                vec![Some(yes.clone()), Some(no.clone())],
                vec![Some(no.clone()), Some(yes.clone())],
            ],
            observation: true,
        };
        let source = (String::from("observed"), view::scoped_key(listing.id()));
        let target = (String::from("linked"), source.1.clone());
        let mut links = Links::default();
        links
            .incident
            .entry(source.clone())
            .or_default()
            .insert(source.clone());
        for void in [false, true] {
            let domain = WorldDomain::compile(
                vec![claim("observed", false), claim("linked", void)],
                std::slice::from_ref(&factor),
                &[],
            )
            .unwrap();
            links.domains.insert(source.clone(), Arc::new(domain));
            let mut branch = ConditionalLaw {
                claims: vec![source.clone()],
                guards: vec![],
                valid_until_ns: 1,
                credal: CredalSet {
                    laws: vec![Law::World {
                        at: std::sync::Arc::from([(source.0.clone(), source.1.clone(), yes.clone())]),
                        lower: Q::one(),
                        upper: Q::one(),
                    }],
                },
            };
            let mut out = Block::default();
            links.cover(&mut branch.claims, &mut branch.credal, &mut out.refusals);
            assert!(out.refusals.is_empty());
            assert!(branch.claims.contains(&target));
            let forced=branch.credal.laws.iter().any(|law|matches!(law,Law::World{at,lower,..}
                if matches!(at.as_ref(),[(o,k,r)] if o==&target.0 && k==&target.1 && r==&no) && lower==&Q::one()));
            assert_eq!(forced, !void);
        }
    }
}
