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

// classified(measured_machine): parallelize dirty domain cross-projections when enough domains are dirty to amortize scoped worker startup
const PARALLEL_PROJECT_DOMAINS: usize = 8;

#[derive(Default)]
pub(super) struct LinksTiming {
    pub factors_s: f64,
    pub domains_s: f64,
    pub transport_s: f64,
    pub project_s: f64,
    pub targets: usize,
    pub dirty_domains: usize,
}

struct FactorSlot {
    sources: Vec<Key>,
    targets: BTreeSet<Key>,
}

#[derive(Default)]
pub(super) struct Links {
    factors: BTreeMap<Key, Vec<Arc<JointFactor>>>,
    /// Bipartite factor-slot table (`O(K)` per factor instead of an `O(K^2)` clique).
    factor_slots: Vec<Option<FactorSlot>>,
    free_slots: Vec<usize>,
    target_slots: BTreeMap<Key, Vec<usize>>,
    by_source: BTreeMap<Key, BTreeSet<usize>>,
    by_label: BTreeMap<Vec<u8>, BTreeSet<Key>>,
    domains: BTreeMap<Name, (Arc<WorldDomain>, cross::DomainCache)>,
    incident: BTreeMap<Name, BTreeSet<Name>>,
    projected: BTreeMap<Name, BTreeMap<Name, Vec<Name>>>,
}

impl Links {
    fn alloc_slot(&mut self, sources: Vec<Key>) -> usize {
        let id = match self.free_slots.pop() {
            Some(id) => id,
            None => {
                let id = self.factor_slots.len();
                self.factor_slots.push(None);
                id
            }
        };
        for source in &sources {
            self.by_source.entry(source.clone()).or_default().insert(id);
            self.by_label
                .entry(source.1.clone())
                .or_default()
                .insert(source.clone());
        }
        self.factor_slots[id] = Some(FactorSlot {
            sources,
            targets: BTreeSet::new(),
        });
        id
    }

    fn detach_target(&mut self, target: &Key) {
        self.factors.remove(target);
        if let Some(slot_ids) = self.target_slots.remove(target) {
            for id in slot_ids {
                let empty = match self.factor_slots.get_mut(id).and_then(Option::as_mut) {
                    Some(slot) => {
                        slot.targets.remove(target);
                        slot.targets.is_empty()
                    }
                    None => false,
                };
                if empty {
                    if let Some(slot) = self.factor_slots[id].take() {
                        for source in &slot.sources {
                            unlink(&mut self.by_source, source, &id);
                            if !self.by_source.contains_key(source) {
                                unlink(&mut self.by_label, &source.1, source);
                            }
                        }
                        self.free_slots.push(id);
                    }
                }
            }
        }
    }

    fn attach_slot(&mut self, target: &Key, slot_id: usize, factor: Arc<JointFactor>) {
        if let Some(Some(slot)) = self.factor_slots.get_mut(slot_id) {
            slot.targets.insert(target.clone());
        }
        self.target_slots
            .entry(target.clone())
            .or_default()
            .push(slot_id);
        self.factors.entry(target.clone()).or_default().push(factor);
    }

    fn refresh_factors(
        &mut self,
        cut: &Cut<'_>,
        reset: bool,
        mut touched: BTreeSet<Key>,
    ) -> BTreeSet<Key> {
        if !reset && touched.is_empty() {
            return touched;
        }
        if reset {
            self.factors.clear();
            self.factor_slots.clear();
            self.free_slots.clear();
            self.target_slots.clear();
            self.by_source.clear();
            self.by_label.clear();
            for factor in cut
                .lowered
                .factors
                .iter()
                .chain(&cut.lowered.credal_factors)
            {
                if !matches!(factor.allowed, Allowed::Rows(_)) {
                    continue;
                }
                let unique: Vec<Key> = factor
                    .claims
                    .iter()
                    .map(claim_key)
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect();
                if unique.is_empty() {
                    continue;
                }
                let shared = Arc::new(factor.clone());
                let slot_id = self.alloc_slot(unique.clone());
                for key in unique {
                    self.attach_slot(&key, slot_id, shared.clone());
                    touched.insert(key);
                }
            }
            return touched;
        }
        // A semantic publication includes every participant before and
        // after a factor mutation. Reindex all factors of a changed target.
        for target in &touched {
            self.detach_target(target);
        }
        if let Some(changes) = cut.changes {
            // All indexed rows borrow one immutable relation for this cut.
            // Pointer identity is local to this fold, never a published key.
            let mut shared: BTreeMap<*const JointFactor, (usize, Arc<JointFactor>)> =
                BTreeMap::new();
            for target in &touched {
                for factor in changes.semantic.factors(target) {
                    if !matches!(factor.allowed, Allowed::Rows(_)) {
                        continue;
                    }
                    let ptr = std::ptr::from_ref(factor);
                    let (slot_id, row) = match shared.get(&ptr) {
                        Some((id, row)) => (*id, row.clone()),
                        None => {
                            let sources: Vec<Key> = factor
                                .claims
                                .iter()
                                .map(claim_key)
                                .collect::<BTreeSet<_>>()
                                .into_iter()
                                .collect();
                            let id = self.alloc_slot(sources);
                            let row = Arc::new(factor.clone());
                            shared.insert(ptr, (id, row.clone()));
                            (id, row)
                        }
                    };
                    self.attach_slot(target, slot_id, row);
                }
            }
        }
        touched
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
            if let Some((old, _)) = self.domains.remove(id) {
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
            let cache = cross::DomainCache::new(domain);
            self.domains.insert(id.clone(), (domain.clone(), cache));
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
    ) -> (BTreeSet<Name>, LinksTiming) {
        let t0 = std::time::Instant::now();
        let (market_keys, labels) = inputs;
        let (prior, updates) = publication;
        let mut targets = self.refresh_factors(cut, reset, snapshot.listings.clone());
        let t_factors = t0.elapsed().as_secs_f64();
        let mut changed = BTreeSet::new();
        let mut dirty = if snapshot.menu_changed {
            self.refresh_domains(cut, reset, &mut changed)
        } else {
            BTreeSet::new()
        };
        let t_domains = t0.elapsed().as_secs_f64();
        // A structural revision can alter a conditional projection even
        // when the current marginal happens to be unchanged.
        for id in &dirty {
            if let Some((domain, _)) = self.domains.get(id) {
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
        let mut seen_slots = BTreeSet::new();
        for key in market_keys.iter().chain(streams) {
            if let Some(slots) = self.by_source.get(key) {
                for &slot_id in slots {
                    if seen_slots.insert(slot_id) {
                        if let Some(Some(slot)) = self.factor_slots.get(slot_id) {
                            targets.extend(slot.targets.iter().cloned());
                        }
                    }
                }
            }
        }
        let target_count = targets.len();
        let mut affected = BTreeSet::new();
        let mut transported =
            market.transport_batch(&targets, &self.factors, &snapshot.projection);
        let t_transport = t0.elapsed().as_secs_f64();
        for key in targets {
            let id = SegmentId::Transport(key.clone());
            if let Some(old) = prior.block(&id) {
                affected.extend(old.guards.keys().cloned());
            }
            let next = transported.remove(&key).inspect(|output| {
                affected.extend(output.guards.keys().cloned());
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
        let dirty_list: Vec<Name> = dirty.into_iter().collect();
        let dirty_domains = dirty_list.len();
        type ProjectedDomain = Option<(Block, BTreeMap<Name, Vec<Name>>)>;
        let project_one = |id: &Name| -> ProjectedDomain {
            let (domain, cache) = self.domains.get(id)?;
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
            let (rows, links) = cross::project_cached(
                domain,
                cache,
                refs.into_iter(),
                &guards,
                &mut output.guards,
                true,
                |why| *output.refusals.entry(why.to_owned()).or_default() += 1,
            );
            output.laws = rows;
            Some((output, links))
        };
        let workers = crate::parallel::pool().current_num_threads();
        let projected_results: Vec<ProjectedDomain> =
            if workers > 1 && dirty_list.len() >= PARALLEL_PROJECT_DOMAINS {
                // Schedule largest coupled domains first under persistent work-stealing so 600+-claim
                // S1 domains start immediately at t=0 across all cores, then restore exact `dirty_list`
                // order for deterministic updates.
                let mut order: Vec<usize> = (0..dirty_list.len()).collect();
                order.sort_unstable_by_key(|&idx| {
                    let claims = match self.domains.get(&dirty_list[idx]) {
                        Some((domain, _)) => domain.claims.len(),
                        None => 0,
                    };
                    (std::cmp::Reverse(claims), idx)
                });
                let (steal_out, _) =
                    crate::parallel::map_steal(&order, |&idx| (idx, project_one(&dirty_list[idx])));
                let mut ordered: Vec<ProjectedDomain> = (0..dirty_list.len()).map(|_| None).collect();
                for (idx, res) in steal_out {
                    ordered[idx] = res;
                }
                ordered
            } else {
                dirty_list.iter().map(project_one).collect()
            };
        for (id, result) in dirty_list.into_iter().zip(projected_results) {
            let output_id = SegmentId::Projection(id.clone());
            let old = self.projected.remove(&id);
            let Some((output, links)) = result else {
                if let Some(previous) = old {
                    changed.extend(previous.into_keys());
                }
                updates.insert(output_id, None);
                continue;
            };
            if old.as_ref() != Some(&links) {
                if let Some(previous) = old {
                    changed.extend(previous.into_keys());
                }
                changed.extend(links.keys().cloned());
            }
            self.projected.insert(id, links);
            updates.insert(output_id, Some(output));
        }
        let t_project = t0.elapsed().as_secs_f64();
        let timing = LinksTiming {
            factors_s: t_factors,
            domains_s: t_domains - t_factors,
            transport_s: t_transport - t_domains,
            project_s: t_project - t_transport,
            targets: target_count,
            dirty_domains,
        };
        (changed, timing)
    }

    pub(super) fn cover_batch(
        &self,
        templates: &mut [crate::outcome::upstream::conditional::Template],
        refusals: &mut BTreeMap<String, u64>,
    ) {
        let Some(first) = templates.first() else {
            return;
        };
        let shared = templates
            .iter()
            .all(|t| std::sync::Arc::ptr_eq(&t.claims, &first.claims) || t.claims == first.claims);
        if !shared {
            for template in templates {
                self.cover(
                    std::sync::Arc::make_mut(&mut template.claims),
                    std::sync::Arc::make_mut(&mut template.credal),
                    refusals,
                );
            }
            return;
        }
        let mut domains = BTreeSet::new();
        let mut base_covered = BTreeSet::new();
        for claim in first.claims.iter() {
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
        let base_covered_arc = std::sync::Arc::new(base_covered.iter().cloned().collect::<Vec<_>>());
        let empty_guards = BTreeMap::new();
        let mut empty_out = BTreeMap::new();
        for template in templates {
            let mut extra_covered = false;
            let mut covered = BTreeSet::new();
            let mut projected = Vec::new();
            for &id in &domains {
                empty_out.clear();
                let (domain, cache) = &self.domains[id];
                let (rows, links) = cross::project_cached(
                    domain,
                    cache,
                    template.credal.laws.iter(),
                    &empty_guards,
                    &mut empty_out,
                    false,
                    |why| *refusals.entry(why.to_owned()).or_default() += 1,
                );
                for target in links.into_values().flatten() {
                    if !base_covered.contains(&target) {
                        if !extra_covered {
                            covered.clone_from(&base_covered);
                            extra_covered = true;
                        }
                        covered.insert(target);
                    }
                }
                projected.extend(rows);
            }
            if !projected.is_empty() {
                std::sync::Arc::make_mut(&mut template.credal).laws.extend(projected);
            }
            template.claims = if extra_covered {
                std::sync::Arc::new(covered.into_iter().collect())
            } else {
                std::sync::Arc::clone(&base_covered_arc)
            };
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
            let (domain, cache) = &self.domains[id];
            let (rows, links) = cross::project_cached(
                domain,
                cache,
                credal.laws.iter(),
                &BTreeMap::new(),
                &mut BTreeMap::new(),
                false,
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
            let domain = Arc::new(
                WorldDomain::compile(
                    vec![claim("observed", false), claim("linked", void)],
                    std::slice::from_ref(&factor),
                    &[],
                )
                .unwrap(),
            );
            let cache = cross::DomainCache::new(&domain);
            links.domains.insert(source.clone(), (domain, cache));
            let mut branch = ConditionalLaw {
                claims: std::sync::Arc::new(vec![source.clone()]),
                guards: std::sync::Arc::from([]),
                valid_until_ns: 1,
                credal: std::sync::Arc::new(CredalSet {
                    laws: vec![Law::World {
                        at: std::sync::Arc::from([(source.0.clone(), source.1.clone(), yes.clone())]),
                        lower: Q::one(),
                        upper: Q::one(),
                    }],
                }),
            };
            let mut out = Block::default();
            links.cover(
                std::sync::Arc::make_mut(&mut branch.claims),
                std::sync::Arc::make_mut(&mut branch.credal),
                &mut out.refusals,
            );
            assert!(out.refusals.is_empty());
            assert!(branch.claims.contains(&target));
            let forced=branch.credal.laws.iter().any(|law|matches!(law,Law::World{at,lower,..}
                if matches!(at.as_ref(),[(o,k,r)] if o==&target.0 && k==&target.1 && r==&no) && lower==&Q::one()));
            assert_eq!(forced, !void);
        }
    }

    #[test]
    fn bipartite_factor_index_is_linear_on_large_clique_and_cleans_up_incrementally() {
        use reading::semantic::egraph::{Allowed, ClaimKey, JointFactor, LoweredJointRelation};

        // Construct one K=256 claim factor: an O(K^2) clique would store 65,536 Key entries;
        // the bipartite factor-slot index must store exactly 256 single-slot entries (O(K)).
        let k = 256usize;
        let claims: Vec<ClaimKey> = (0..k)
            .map(|i| ClaimKey {
                registry: "kalshi/market".into(),
                code: format!("CLIQUE-{i:04}"),
            })
            .collect();
        let keys: Vec<Key> = claims.iter().map(claim_key).collect();
        let factor = JointFactor {
            declared_by: None,
            claims,
            observation: None,
            allowed: Allowed::Rows(Vec::new()),
            authorities: Vec::new(),
        };
        let lowered = LoweredJointRelation {
            factors: vec![factor],
            ..LoweredJointRelation::default()
        };
        let mut links = Links::default();
        // Reset path populates one factor slot shared by all 256 keys.
        links.factors.clear();
        let shared = Arc::new(lowered.factors[0].clone());
        let unique: Vec<Key> = keys.clone();
        let slot_id = links.alloc_slot(unique.clone());
        for key in &unique {
            links.attach_slot(key, slot_id, shared.clone());
        }
        assert_eq!(links.factor_slots.len(), 1);
        assert_eq!(links.by_source.len(), k);
        let total_source_entries: usize = links.by_source.values().map(BTreeSet::len).sum();
        assert_eq!(
            total_source_entries, k,
            "bipartite index must remain O(K)={k}, not O(K^2)={}",
            k * k
        );
        // Any single source key fans out to all 256 targets via its factor slot.
        let mut found = BTreeSet::new();
        for &id in &links.by_source[&keys[0]] {
            if let Some(Some(slot)) = links.factor_slots.get(id) {
                found.extend(slot.targets.iter().cloned());
            }
        }
        assert_eq!(found.len(), k);
        // Detaching all 256 targets frees the slot and empties `by_source` and `by_label` cleanly.
        for key in &keys {
            links.detach_target(key);
        }
        assert!(links.factors.is_empty());
        assert!(links.target_slots.is_empty());
        assert!(links.by_source.is_empty());
        assert!(links.by_label.is_empty());
        assert_eq!(links.free_slots, vec![0]);
    }
}
