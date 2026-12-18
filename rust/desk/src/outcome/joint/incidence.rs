//! Coordinates for world, combination and settlement laws. A repeated
//! listing also couples its scopes for adverse screening. Position edits
//! change both consumers together, including when a duplicate disappears.
use super::{Arc, BTreeSet, Budget, BuildError, Key, Menu, WorldDomain};
use std::collections::{HashMap, HashSet};
use std::sync::Mutex;

#[derive(Clone, Default)]
pub(super) struct Index {
    pub positions: HashMap<Key, Vec<(usize, usize)>>,
    pub coupled: HashSet<Key>,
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
        // If a scope insertion/deletion shifted most of the tail (e.g. `210,251 -> 209,960`),
        // rebuild the flat HashMap in one linear pass instead of cloning + removing/reinserting
        // 200k entries one by one.
        // classified(measured_machine): switch from per-slot incremental removal/insertion to a
        // linear HashMap rebuild when a scope insertion/deletion shifts thousands of slots at once.
        let shift_rebuild_threshold = 4096usize;
        let mut mismatches = 0usize;
        let sample_end = self.domains.len().min(menus.len());
        let mut s_check = 0usize;
        while s_check < sample_end {
            if !Arc::ptr_eq(&self.domains[s_check], &menus[s_check].domain) {
                mismatches += 1;
                if mismatches > shift_rebuild_threshold {
                    break;
                }
            }
            s_check += 1;
        }
        if mismatches > shift_rebuild_threshold {
            let mut positions: HashMap<Key, Vec<(usize, usize)>> =
                HashMap::with_capacity(menus.len());
            let mut coupled: HashSet<Key> = HashSet::new();
            let mut domains = Vec::with_capacity(menus.len());
            for (s, menu) in menus.iter().enumerate() {
                budget.check()?;
                if !menu.holdings.is_empty() {
                    held.insert(s);
                }
                let domain = &menu.domain;
                for (i, claim) in domain.claims.iter().enumerate() {
                    let locations = positions.entry(claim.listing.clone()).or_default();
                    locations.push((s, i));
                    if locations.len() == 2 {
                        coupled.insert(claim.listing.clone());
                    }
                }
                domains.push(domain.clone());
            }
            self.domains = domains;
            self.index = Arc::new(Index { positions, coupled });
            return Ok((self.index.clone(), held));
        }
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

/// Native spans are already ordered by scope. Add only the untraded
/// settlement and inventory coordinates reached on this branch.
pub(super) struct Scopes<'a> {
    native: &'a [usize],
    extra: BTreeSet<usize>,
}

impl<'a> Scopes<'a> {
    pub fn new(native: &'a [usize], held: &BTreeSet<usize>) -> Self {
        let mut scopes = Self { native, extra: BTreeSet::new() };
        for &scope in held {
            scopes.insert(scope);
        }
        scopes
    }

    pub fn insert(&mut self, scope: usize) -> bool {
        self.native.binary_search(&scope).is_err() && self.extra.insert(scope)
    }

    pub fn contains(&self, scope: &usize) -> bool {
        self.native.binary_search(scope).is_ok() || self.extra.contains(scope)
    }

    pub fn ordered(self) -> std::borrow::Cow<'a, [usize]> {
        if self.extra.is_empty() {
            return std::borrow::Cow::Borrowed(self.native);
        }
        let mut merged = Vec::with_capacity(self.native.len() + self.extra.len());
        let mut tail = self.native;
        for scope in self.extra {
            let (before, after) = tail.split_at(tail.partition_point(|&i| i < scope));
            merged.extend_from_slice(before);
            merged.push(scope);
            tail = after;
        }
        merged.extend_from_slice(tail);
        std::borrow::Cow::Owned(merged)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::tests::decision::one_take;

    #[test]
    fn evidence_extends_only_untraded_coordinates_in_canonical_order() {
        let native = [1, 3, 5];
        let mut scopes = Scopes::new(&native, &BTreeSet::from([3]));
        assert!(!scopes.insert(5));
        assert!(std::ptr::eq(scopes.ordered().as_ptr(), native.as_ptr()));
        let mut mixed = Scopes::new(&native, &BTreeSet::from([0, 3, 6]));
        assert!(mixed.insert(2));
        assert!(!mixed.insert(2));
        assert_eq!(mixed.ordered().as_ref(), [0, 1, 2, 3, 5, 6]);
    }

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
        use super::super::adverse::{Witness, Witnesses};
        let mut proofs = Witnesses::default();
        proofs.push(0, Witness { world: Some(0), columns: 1 });
        let original = proofs.bind(&first);
        assert!(Arc::ptr_eq(&first, &bind(&cache, menus)));
        menus.extend(one_take(5).0.menus);
        let duplicate = bind(&cache, menus);
        assert!(duplicate.coupled.contains(&leg.listing));
        assert_eq!(duplicate.positions[&leg.listing], [(0, 0), (1, 0)]);
        assert_eq!(first.positions[&leg.listing], [(0, 0)]);
        assert_eq!(original.world(&leg.listing), Some(0));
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
                let mut left = Witnesses::default();
                let mut right = Witnesses::default();
                left.push(0, Witness { world: Some(0), columns: 1 });
                right.push(1, Witness { world: Some(1), columns: 1 });
                left.append(right);
                let combined = left.bind(&warm);
                assert_eq!(combined.columns(), 2);
                assert_eq!(combined.world(&leg.listing), Some(1));
                menus.swap(0, 1);
                let moved = bind(&cache, menus);
                assert_eq!(moved.positions[&leg.listing], [(0, 0)]);
                assert_eq!(combined.world(&leg.listing), Some(1));
                assert_eq!(original.world(&leg.listing), Some(0));
            }
        }
    }
}
