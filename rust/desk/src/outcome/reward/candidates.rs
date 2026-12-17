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
    batches: BTreeMap<usize, Vec<usize>>,
    eligible: BTreeSet<Position>,
    pub(super) counts: Option<std::sync::Arc<BTreeMap<super::Kind, super::Count>>>,
    pub(super) profiles: BTreeMap<String, super::OriginProfiles>,
    pub(super) retained_searches: usize,
    pub(super) scores: std::collections::HashMap<String, std::collections::HashMap<Key, Vec<super::Scored>>>,
    pub(super) anchors: BTreeMap<(usize, Key), std::sync::Arc<super::AnchorPair>>,
}

impl RewardIndex {
    fn retire(&mut self, slot: usize) {
        if let Some(alts) = self.batches.remove(&slot) {
            for alt in alts {
                self.eligible.remove(&(slot, alt));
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
            let key = &orders[alt].legs[0].listing;
            if rewards.of_market.contains_key(key) {
                matched.push(alt);
                self.eligible.insert((slot, alt));
            }
        }
        if !matched.is_empty() {
            self.batches.insert(slot, matched);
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
        let incremental = edits.is_some_and(|mut changes| changes.next().is_none())
            && self.admitted.is_some()
            && self.admitted == admission.parent
            && admission.changed.len() < admission.len / 2;
        if incremental {
            if admission.has_shifts() {
                let old_batches = std::mem::take(&mut self.batches);
                self.eligible.clear();
                for (old_slot, alts) in old_batches {
                    if let Some(new_slot) = admission.old_to_new(old_slot) {
                        for &alt in &alts {
                            self.eligible.insert((new_slot, alt));
                        }
                        self.batches.insert(new_slot, alts);
                    }
                }
                for &slot in &admission.changed {
                    self.retire(slot);
                    self.insert(rewards, scoped, slot);
                }
            } else {
                while let Some((&slot, _)) = self.batches.range(admission.len..).next_back() {
                    self.retire(slot);
                }
                for &slot in &admission.changed {
                    self.retire(slot);
                    self.insert(rewards, scoped, slot);
                }
            }
        } else {
            self.batches.clear();
            self.eligible.clear();
            if !rewards.of_market.is_empty() {
                for slot in 0..admission.len {
                    self.insert(rewards, scoped, slot);
                }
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
