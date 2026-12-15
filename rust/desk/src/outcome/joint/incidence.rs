//! Coordinates for world, combination and settlement laws. A repeated
//! listing also couples its scopes for adverse screening. Position edits
//! change both consumers together, including when a duplicate disappears.
use super::{Arc, BTreeMap, BTreeSet, Budget, BuildError, Key, Menu, WorldDomain};
use std::sync::Mutex;

#[derive(Clone, Default)]
pub(super) struct Index {
    pub positions: BTreeMap<Key, Vec<(usize, usize)>>,
    pub coupled: BTreeSet<Key>,
}

#[derive(Default)]
struct History {
    domains: Vec<Arc<WorldDomain>>,
    index: Arc<Index>,
}

#[derive(Default)]
pub(super) struct Cache(Mutex<History>);

impl Cache {
    pub fn bind(
        &self,
        menus: &[Menu],
        budget: &Budget<'_>,
    ) -> Result<(Arc<Index>, BTreeSet<usize>), BuildError> {
        // Do not wait for another cut to finish indexing. A concurrent
        // reader sees either an independent rebuild or a coherent snapshot.
        let mut history =
            std::mem::take(&mut *self.0.lock().map_err(|_| "claim history poisoned")?);
        let result = history.refresh(menus, budget);
        let mut shared = self.0.lock().map_err(|_| "claim history poisoned")?;
        std::mem::swap(&mut *shared, &mut history);
        drop(shared);
        result
    }
}

impl History {
    fn refresh(
        &mut self,
        menus: &[Menu],
        budget: &Budget<'_>,
    ) -> Result<(Arc<Index>, BTreeSet<usize>), BuildError> {
        let mut held = BTreeSet::new();
        // Finish each individual replacement before observing interruption.
        // The next cut can resume from any such coherent prefix.
        while self.domains.len() > menus.len() {
            budget.check()?;
            let old = self.domains.pop().expect("departing scope");
            Arc::make_mut(&mut self.index).remove(self.domains.len(), &old);
        }
        for (s, menu) in menus.iter().enumerate() {
            budget.check()?;
            if !menu.holdings.is_empty() {
                held.insert(s);
            }
            let domain = &menu.domain;
            if let Some(slot) = self.domains.get_mut(s) {
                if Arc::ptr_eq(slot, domain) {
                    continue;
                }
                let old = std::mem::replace(slot, domain.clone());
                if old
                    .claims
                    .iter()
                    .map(|c| &c.listing)
                    .eq(domain.claims.iter().map(|c| &c.listing))
                {
                    continue;
                }
                Arc::make_mut(&mut self.index).remove(s, &old);
            } else {
                self.domains.push(domain.clone());
            }
            if !domain.claims.is_empty() {
                Arc::make_mut(&mut self.index).insert(s, domain);
            }
        }
        Ok((self.index.clone(), held))
    }
}

impl Index {
    fn remove(&mut self, scope: usize, domain: &WorldDomain) {
        for (i, claim) in domain.claims.iter().enumerate() {
            let key = &claim.listing;
            let locations = self.positions.get_mut(key).expect("indexed claim");
            let at = locations
                .binary_search(&(scope, i))
                .expect("indexed position");
            locations.remove(at);
            if locations.len() == 1 {
                self.coupled.remove(key);
            } else if locations.is_empty() {
                self.positions.remove(key);
            }
        }
    }

    fn insert(&mut self, scope: usize, domain: &WorldDomain) {
        for (i, claim) in domain.claims.iter().enumerate() {
            let locations = self.positions.entry(claim.listing.clone()).or_default();
            let at = locations.partition_point(|&p| p < (scope, i));
            locations.insert(at, (scope, i));
            if locations.len() == 2 {
                self.coupled.insert(claim.listing.clone());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::tests::decision::one_take;

    #[test]
    fn shifts_duplicates_and_retirements_match_cold_incidence() {
        let (mut scoped, _, leg) = one_take(10);
        let cache = Cache::default();
        let bind = |cache: &Cache, menus: &[Menu]| {
            let Ok((index, _)) = cache.bind(menus, &Budget::default()) else {
                panic!("unbounded claim binding failed");
            };
            index
        };
        let menus = &mut scoped.menus;
        let first = bind(&cache, menus);
        assert!(Arc::ptr_eq(&first, &bind(&cache, menus)));
        menus.extend(one_take(5).0.menus);
        let duplicate = bind(&cache, menus);
        assert!(duplicate.coupled.contains(&leg.listing));
        assert_eq!(duplicate.positions[&leg.listing], [(0, 0), (1, 0)]);
        assert_eq!(first.positions[&leg.listing], [(0, 0)]);
        Arc::make_mut(&mut menus[0].domain).claims[0]
            .listing
            .1
            .push(1);
        for count in [2, 1, 0] {
            menus.truncate(count);
            let warm = bind(&cache, menus);
            let cold = bind(&Cache::default(), menus);
            assert!(warm.coupled.is_empty());
            assert_eq!(warm.positions, cold.positions);
            if count == 2 {
                menus.swap(0, 1);
            }
        }
    }
}
