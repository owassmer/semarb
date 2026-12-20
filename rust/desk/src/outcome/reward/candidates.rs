//! Join passive orders to their program declarations. Keep inactive positions
//! indexed so a new program can activate an unchanged order batch.
use super::{Cursor, Key, Rewards, Scoped};
use crate::outcome::{
    credal::{OrderRef, OrderedQ},
    menu::AdmissionDelta,
};
use std::collections::{BTreeMap, BTreeSet, HashSet};

type Position = (usize, usize);

/// Compact owner set for one deduplicated passive quote key. Over 99.9% of market quotes appear
/// in a single menu scope (`One`), avoiding per-quote `BTreeSet` allocations and letting
/// `remap_shifts` update slot indices in place with zero key clones or tree rebuilds.
enum OwnerSet {
    One(Position),
    Many(BTreeSet<Position>),
}

impl OwnerSet {
    fn first(&self) -> Option<Position> {
        match self {
            Self::One(pos) => Some(*pos),
            Self::Many(set) => set.first().copied(),
        }
    }

    fn insert(&mut self, pos: Position) {
        match self {
            Self::One(existing) => {
                if *existing != pos {
                    let mut set = BTreeSet::new();
                    set.insert(*existing);
                    set.insert(pos);
                    *self = Self::Many(set);
                }
            }
            Self::Many(set) => {
                set.insert(pos);
            }
        }
    }

    /// Remove `pos`. Returns `true` when the set became empty.
    fn remove(&mut self, pos: &Position) -> bool {
        match self {
            Self::One(existing) => existing == pos,
            Self::Many(set) => {
                set.remove(pos);
                if set.len() == 1 {
                    let only = *set.first().expect("single remaining owner");
                    *self = Self::One(only);
                    false
                } else {
                    set.is_empty()
                }
            }
        }
    }

    /// Remap all slot indices via `admission.old_to_new` in place. Returns `true` when at least
    /// one owner survives.
    fn remap_in_place(&mut self, admission: &AdmissionDelta) -> bool {
        match self {
            Self::One((slot, _)) => match admission.old_to_new(*slot) {
                Some(new_slot) => {
                    *slot = new_slot;
                    true
                }
                None => false,
            },
            Self::Many(set) => {
                let mut next = BTreeSet::new();
                for &(old_slot, alt) in set.iter() {
                    if let Some(new_slot) = admission.old_to_new(old_slot) {
                        next.insert((new_slot, alt));
                    }
                }
                match next.len() {
                    0 => false,
                    1 => {
                        *self = Self::One(*next.first().expect("single remapped owner"));
                        true
                    }
                    _ => {
                        *set = next;
                        true
                    }
                }
            }
        }
    }
}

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
    market_cursor: Cursor,
    batches: BTreeMap<usize, Vec<(usize, OwnedOrderKey)>>,
    owners: BTreeMap<OwnedOrderKey, OwnerSet>,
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
    /// Lightweight collection-size counts for `SEMARB_DESK_PROFILE` memory audits:
    /// `(scored_listings, anchor_pairs, order_owners)`.
    pub fn audit_counts(&self) -> (usize, usize, usize) {
        let scores: usize = self.scores.values().map(std::collections::HashMap::len).sum();
        (scores, self.anchors.len(), self.owners.len())
    }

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
                let was_winner = set.first() == Some(pos);
                let empty = set.remove(&pos);
                (was_winner, (!empty).then(|| set.first()).flatten(), empty)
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
            let (prev_first, new_first) = match self.owners.get_mut(&key) {
                Some(set) => {
                    let prev = set.first();
                    set.insert(pos);
                    (prev, set.first().expect("inserted owner"))
                }
                None => {
                    self.owners.insert(key.clone(), OwnerSet::One(pos));
                    (None, pos)
                }
            };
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

    /// Update shifted slot indices in place without tearing down `self.owners` or cloning any
    /// `OwnedOrderKey` entries.
    fn remap_shifts(&mut self, admission: &AdmissionDelta) {
        let old_batches = std::mem::take(&mut self.batches);
        for (old_slot, entries) in old_batches {
            if let Some(new_slot) = admission.old_to_new(old_slot) {
                self.batches.insert(new_slot, entries);
            }
        }
        self.winning.clear();
        self.jobs_dirty = true;
        let winning = &mut self.winning;
        self.owners.retain(|_, set| {
            if !set.remap_in_place(admission) {
                return false;
            }
            if let Some((slot, alt)) = set.first() {
                winning.entry(slot).or_default().insert(alt);
            }
            true
        });
    }

    pub(super) fn jobs(
        &mut self,
        rewards: &Rewards,
        scoped: &Scoped,
        admission: &AdmissionDelta,
    ) -> &[(usize, Vec<usize>)] {
        assert_eq!(admission.len, scoped.menus.len());
        let prog_markets: Option<HashSet<Key>> = rewards
            .market_revisions
            .since(&mut self.market_cursor)
            .map(|iter| iter.cloned().collect());
        let incremental = prog_markets.is_some()
            && self.admitted.is_some()
            && self.admitted == admission.parent
            && admission.changed.len() < admission.len / 2;
        if incremental {
            let dirty_prog_markets = prog_markets.expect("checked incremental");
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
            if !dirty_prog_markets.is_empty() {
                // Re-index only menu slots whose passive quotes touch a market whose program
                // declaration changed (or previously held an indexed batch for that market).
                let mut touched: BTreeSet<usize> = BTreeSet::new();
                for (&slot, entries) in &self.batches {
                    if entries.iter().any(|(_, key)| dirty_prog_markets.contains(&key.listing)) {
                        touched.insert(slot);
                    }
                }
                for (slot, menu) in scoped.menus.iter().enumerate() {
                    if touched.contains(&slot) {
                        continue;
                    }
                    let orders = &menu.alternatives;
                    if orders
                        .passive_quotes()
                        .iter()
                        .any(|&alt| dirty_prog_markets.contains(&orders[alt].legs[0].listing))
                    {
                        touched.insert(slot);
                    }
                }
                for slot in touched {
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
