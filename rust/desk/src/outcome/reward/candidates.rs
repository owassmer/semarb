//! Join passive orders to their program declarations. Keep inactive positions
//! indexed so a new program can activate an unchanged order batch.
use super::{Cursor, Key, Rewards, Scoped};
use crate::outcome::{credal::OrderKey, menu::AdmissionDelta};
use std::collections::{BTreeMap, BTreeSet};

type Position = (usize, usize);

#[derive(Default)]
pub struct RewardIndex {
    admitted: Option<u64>,
    cursor: Cursor,
    programs: BTreeMap<Key, Key>,
    batches: BTreeMap<usize, Vec<(usize, Key)>>,
    quotes: BTreeMap<Key, BTreeSet<Position>>,
    eligible: BTreeSet<Position>,
    pub(super) counts: Option<std::sync::Arc<BTreeMap<super::Kind, super::Count>>>,
    pub(super) profiles: BTreeMap<String, super::OriginProfiles>,
    pub(super) retained_searches: usize,
    pub(super) scores: BTreeMap<(String, Key), Vec<super::Scored>>,
    pub(super) anchors: BTreeMap<(usize, Key), std::sync::Arc<super::AnchorPair>>,
}

impl RewardIndex {
    fn retire(&mut self, slot: usize) {
        if let Some(batch) = self.batches.remove(&slot) {
            for (alt, key) in batch {
                self.eligible.remove(&(slot, alt));
                let positions = self.quotes.get_mut(&key).expect("indexed quote");
                positions.remove(&(slot, alt));
                if positions.is_empty() {
                    self.quotes.remove(&key);
                }
            }
        }
    }

    fn insert(&mut self, rewards: &Rewards, scoped: &Scoped, slot: usize) {
        let orders = &scoped.menus[slot].alternatives;
        for &alt in orders.passive_quotes() {
            let key = &orders[alt].legs[0].listing;
            self.batches
                .entry(slot)
                .or_default()
                .push((alt, key.clone()));
            self.quotes
                .entry(key.clone())
                .or_default()
                .insert((slot, alt));
            if rewards.of_market.contains_key(key) {
                self.eligible.insert((slot, alt));
            }
        }
    }

    pub(super) fn jobs(
        &mut self,
        rewards: &Rewards,
        scoped: &Scoped,
        admission: &AdmissionDelta,
    ) -> Vec<(usize, Vec<usize>)> {
        assert_eq!(admission.len, scoped.menus.len());
        let edits = rewards.bindings.since(&mut self.cursor);
        if let Some(changes) =
            edits.filter(|_| self.admitted.is_some() && self.admitted == admission.parent)
        {
            while let Some((&slot, _)) = self.batches.range(admission.len..).next_back() {
                self.retire(slot);
            }
            for &slot in &admission.changed {
                self.retire(slot);
                self.insert(rewards, scoped, slot);
            }
            for id in changes {
                let market = &rewards.programs[id].market;
                if let Some(old) = self.programs.insert(id.clone(), market.clone()) {
                    if old == *market {
                        continue;
                    }
                    if !rewards.of_market.contains_key(&old) {
                        if let Some(positions) = self.quotes.get(&old) {
                            for position in positions {
                                self.eligible.remove(position);
                            }
                        }
                    }
                }
                if let Some(positions) = self.quotes.get(market) {
                    self.eligible.extend(positions);
                }
            }
        } else {
            self.programs = rewards
                .programs
                .iter()
                .map(|(id, p)| (id.clone(), p.market.clone()))
                .collect();
            self.batches.clear();
            self.quotes.clear();
            self.eligible.clear();
            for slot in 0..admission.len {
                self.insert(rewards, scoped, slot);
            }
        }
        self.admitted = Some(admission.revision);
        // Every eligible exposure reads the current clock, book, queue and
        // retention. Preserve first occurrence across overlapping bundles.
        let mut seen = BTreeSet::new();
        let mut jobs: Vec<(usize, Vec<usize>)> = Vec::new();
        for &(slot, alt) in &self.eligible {
            let leg = &scoped.menus[slot].alternatives[alt].legs[0];
            if seen.insert(OrderKey::sized(leg)) {
                // A coupled scope can contain many independent books. Every
                // contiguous run of quotes on one book shares its score walk.
                if let Some((_, batch)) = jobs.last_mut().filter(|(i, batch)| {
                    if *i != slot {
                        return false;
                    }
                    let first = &scoped.menus[slot].alternatives[batch[0]].legs[0];
                    first.origin == leg.origin && first.listing == leg.listing
                }) {
                    batch.push(alt);
                } else {
                    jobs.push((slot, vec![alt]));
                }
            }
        }
        jobs
    }
}
