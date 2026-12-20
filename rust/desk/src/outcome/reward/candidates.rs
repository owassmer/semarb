//! Join passive orders to their program declarations. Keep inactive positions
//! indexed so a new program can activate an unchanged order batch.
use super::{Cursor, Key, Rewards, Scoped};
use crate::outcome::{
    credal::{OrderRef, OrderedQ},
    menu::AdmissionDelta,
};
use std::collections::{BTreeMap, BTreeSet};

type Position = (usize, usize);

/// Owned equivalent of `OrderKey::sized` with identical ordering, stored per eligible
/// passive quote so incremental cuts deduplicate only changed slots in O(|changed| log N)
/// instead of rescanning all ~60k eligible quotes every cut.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct OwnedOrderKey {
    origin: String,
    account: Option<String>,
    solicitation: Option<String>,
    listing: Key,
    buy: bool,
    closing: bool,
    immediate: bool,
    post_only: bool,
    limit: OrderedQ<exact::num::Q>,
    quantity: OrderedQ<exact::num::Q>,
}

impl OwnedOrderKey {
    fn of(leg: &crate::outcome::Leg) -> Self {
        let r = OrderRef::of(leg);
        Self {
            origin: r.origin,
            account: r.account,
            solicitation: r.solicitation,
            listing: r.listing,
            buy: r.buy,
            closing: r.closing,
            immediate: r.immediate,
            post_only: r.post_only,
            limit: OrderedQ(r.limit),
            quantity: OrderedQ(r.quantity),
        }
    }
}

#[derive(Default)]
pub struct RewardIndex {
    admitted: Option<u64>,
    cursor: Cursor,
    batches: BTreeMap<usize, Vec<(usize, OwnedOrderKey)>>,
    owners: BTreeMap<OwnedOrderKey, BTreeSet<Position>>,
    winning: BTreeMap<usize, BTreeSet<usize>>,
    cached_jobs: Vec<(usize, Vec<usize>)>,
    jobs_dirty: bool,
    pub(super) counts: Option<std::sync::Arc<BTreeMap<super::Kind, super::Count>>>,
    pub(super) profiles: BTreeMap<String, super::OriginProfiles>,
    pub(super) retained_searches: usize,
    pub(super) scores: std::collections::HashMap<
        String,
        std::collections::HashMap<Key, Vec<std::sync::Arc<super::Scored>>>,
    >,
    pub(super) anchors: BTreeMap<(usize, Key), std::sync::Arc<super::AnchorPair>>,
    pub(super) anchor_state: Option<super::AnchorState>,
}

impl RewardIndex {
    fn win_insert(&mut self, slot: usize, alt: usize) {
        self.winning.entry(slot).or_default().insert(alt);
        self.jobs_dirty = true;
    }

    fn win_remove(&mut self, slot: usize, alt: usize) {
        if let Some(alts) = self.winning.get_mut(&slot) {
            alts.remove(&alt);
            if alts.is_empty() {
                self.winning.remove(&slot);
            }
            self.jobs_dirty = true;
        }
    }

    fn retire(&mut self, slot: usize) {
        let Some(entries) = self.batches.remove(&slot) else {
            return;
        };
        for (alt, key) in entries {
            let pos = (slot, alt);
            let (was_winner, replacement, empty) = {
                let Some(set) = self.owners.get_mut(&key) else {
                    continue;
                };
                let was_winner = set.first() == Some(&pos);
                set.remove(&pos);
                (was_winner, set.first().copied(), set.is_empty())
            };
            if was_winner {
                self.win_remove(slot, alt);
                if let Some((next_slot, next_alt)) = replacement {
                    self.win_insert(next_slot, next_alt);
                }
            }
            if empty {
                self.owners.remove(&key);
            }
        }
    }

    fn insert(&mut self, rewards: &Rewards, scoped: &Scoped, slot: usize) {
        if rewards.of_market.is_empty() {
            return;
        }
        let orders = &scoped.menus[slot].alternatives;
        let mut matched = Vec::new();
        for &alt in orders.passive_quotes() {
            let leg = &orders[alt].legs[0];
            if !rewards.of_market.contains_key(&leg.listing) {
                continue;
            }
            let key = OwnedOrderKey::of(leg);
            let pos = (slot, alt);
            let set = self.owners.entry(key.clone()).or_default();
            let prev_first = set.first().copied();
            set.insert(pos);
            let new_first = *set.first().expect("inserted owner");
            if Some(new_first) != prev_first {
                if let Some((ps, pa)) = prev_first {
                    self.win_remove(ps, pa);
                }
                self.win_insert(new_first.0, new_first.1);
            }
            matched.push((alt, key));
        }
        if !matched.is_empty() {
            self.batches.insert(slot, matched);
        }
    }

    fn remap_shifts(&mut self, admission: &AdmissionDelta) {
        let old_batches = std::mem::take(&mut self.batches);
        self.owners.clear();
        self.winning.clear();
        self.jobs_dirty = true;
        for (old_slot, entries) in old_batches {
            let Some(new_slot) = admission.old_to_new(old_slot) else {
                continue;
            };
            for &(alt, ref key) in &entries {
                let pos = (new_slot, alt);
                let set = self.owners.entry(key.clone()).or_default();
                let prev_first = set.first().copied();
                set.insert(pos);
                let new_first = *set.first().expect("remapped owner");
                if Some(new_first) != prev_first {
                    if let Some((ps, pa)) = prev_first {
                        if let Some(alts) = self.winning.get_mut(&ps) {
                            alts.remove(&pa);
                            if alts.is_empty() {
                                self.winning.remove(&ps);
                            }
                        }
                    }
                    self.winning.entry(new_first.0).or_default().insert(new_first.1);
                }
            }
            self.batches.insert(new_slot, entries);
        }
    }

    pub(super) fn jobs(
        &mut self,
        rewards: &Rewards,
        scoped: &Scoped,
        admission: &AdmissionDelta,
    ) -> &[(usize, Vec<usize>)] {
        assert_eq!(admission.len, scoped.menus.len());
        let edits = rewards.bindings.since(&mut self.cursor);
        let incremental = edits.is_some_and(|mut changes| changes.next().is_none())
            && self.admitted.is_some()
            && self.admitted == admission.parent
            && admission.changed.len() < admission.len / 2;
        if incremental {
            if admission.has_shifts() {
                self.remap_shifts(admission);
                for &slot in &admission.changed {
                    self.retire(slot);
                    self.insert(rewards, scoped, slot);
                }
            } else {
                let tail: Vec<usize> = self.batches.range(admission.len..).map(|(&s, _)| s).collect();
                for slot in tail {
                    self.retire(slot);
                }
                for &slot in &admission.changed {
                    self.retire(slot);
                    self.insert(rewards, scoped, slot);
                }
            }
        } else {
            self.batches.clear();
            self.owners.clear();
            self.winning.clear();
            self.jobs_dirty = true;
            if !rewards.of_market.is_empty() {
                for slot in 0..admission.len {
                    self.insert(rewards, scoped, slot);
                }
            }
        }
        self.admitted = Some(admission.revision);
        if self.jobs_dirty {
            self.cached_jobs.clear();
            for (&slot, alts) in &self.winning {
                for &alt in alts {
                    let leg = &scoped.menus[slot].alternatives[alt].legs[0];
                    if let Some((_, batch)) = self.cached_jobs.last_mut().filter(|(i, batch)| {
                        if *i != slot {
                            return false;
                        }
                        let first = &scoped.menus[slot].alternatives[batch[0]].legs[0];
                        first.origin == leg.origin && first.listing == leg.listing
                    }) {
                        batch.push(alt);
                    } else {
                        self.cached_jobs.push((slot, vec![alt]));
                    }
                }
            }
            self.jobs_dirty = false;
        }
        &self.cached_jobs
    }
}
