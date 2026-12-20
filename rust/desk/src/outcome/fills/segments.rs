//! Immutable per-claim fill rows. Only orders with no mutable queue
//! evidence can carry an arrival law through a clock change.
use super::{Key, Law, Q};
use crate::outcome::{
    joint::{ColdTemplate, FillBlock},
    menu::{BatchId, Menu},
};
use std::{
    collections::{BTreeMap, HashMap},
    sync::Arc,
};

type Name = (String, Key);
type Counts = BTreeMap<String, u64>;

pub(super) const REFUSAL_COLD_MISSING: &str = "fill law: cold IOC missing latency or depletion rate";
pub(super) const REFUSAL_ZERO_FLOOR: &str = "fill law: measured whole-fill floor is zero";
pub(super) const REFUSAL_NO_CONTACT: &str = "fill law: no contact evidence for resting order";

#[derive(Default)]
pub(super) struct RefusalTotals {
    fast: [u64; 3],
    other: Counts,
}

impl RefusalTotals {
    pub(super) fn into_map(mut self) -> Counts {
        for (idx, reason) in [REFUSAL_COLD_MISSING, REFUSAL_ZERO_FLOOR, REFUSAL_NO_CONTACT]
            .into_iter()
            .enumerate()
        {
            if self.fast[idx] != 0 {
                *self.other.entry(reason.to_owned()).or_default() += self.fast[idx];
            }
        }
        self.other
    }
}

fn split_refusals(refusals: &Counts) -> ([u64; 3], Counts) {
    let mut fast = [0u64; 3];
    let mut other = Counts::new();
    for (reason, &count) in refusals {
        if reason == REFUSAL_COLD_MISSING {
            fast[0] += count;
        } else if reason == REFUSAL_ZERO_FLOOR {
            fast[1] += count;
        } else if reason == REFUSAL_NO_CONTACT {
            fast[2] += count;
        } else {
            other.insert(reason.clone(), count);
        }
    }
    (fast, other)
}

pub(super) struct Segment {
    pub laws: FillBlock,
    fast_refusals: [u64; 3],
    other_refusals: Arc<Counts>,
}

impl Segment {
    pub(super) fn new(laws: FillBlock, refusals: Counts) -> Arc<Self> {
        let (fast_refusals, other) = split_refusals(&refusals);
        Arc::new(Self {
            laws,
            fast_refusals,
            other_refusals: Arc::new(other),
        })
    }
}

pub(super) fn cold_segment(
    template: &Arc<ColdTemplate>,
    floors: Option<(u64, u64, u64)>,
) -> Arc<Segment> {
    let count = u64::try_from(template.orders_len()).expect("cold order count fits u64");
    let (mut fast_refusals, other) = split_refusals(template.static_refusals());
    let other_refusals = Arc::new(other);
    match floors {
        Some((lo, fav, unfav)) if lo > 0 && count > 0 => Arc::new(Segment {
            laws: FillBlock::cold(Arc::clone(template), (lo, fav, unfav)),
            fast_refusals,
            other_refusals,
        }),
        Some(_) if count > 0 => {
            fast_refusals[1] += count;
            Arc::new(Segment {
                laws: FillBlock::new(Vec::new()),
                fast_refusals,
                other_refusals,
            })
        }
        None if count > 0 => {
            fast_refusals[0] += count;
            Arc::new(Segment {
                laws: FillBlock::new(Vec::new()),
                fast_refusals,
                other_refusals,
            })
        }
        Some(_) | None => Arc::new(Segment {
            laws: FillBlock::new(Vec::new()),
            fast_refusals,
            other_refusals,
        }),
    }
}

// classified(measured_machine): 256 CoW shards isolate FillLaws directory updates across concurrent SearchPool cuts without cloning 200k+ entries
const DIR_SHARDS: usize = 256;
// classified(measured_machine): 4096-slot CoW key chunks bound per-cut key-vector CoW copies to 32 KiB
const DIR_KEY_CHUNK: usize = 4096;

// The key directory survives repricing and changes in row counts. Offsets
// belong to the current publication alone, so an older search can finish
// against its own law order even as listing membership changes. Sharded CoW
// storage ensures concurrent SearchPool holds of an older cut never trigger
// a full 200k-entry directory clone on the next cut.
#[derive(Clone)]
pub(super) struct Directory {
    len: usize,
    keys: Vec<Arc<Vec<Arc<Key>>>>,
    positions: [Arc<HashMap<Arc<Key>, Vec<usize>>>; DIR_SHARDS],
}

impl Default for Directory {
    fn default() -> Self {
        Self {
            len: 0,
            keys: Vec::new(),
            positions: std::array::from_fn(|_| Arc::default()),
        }
    }
}

impl Directory {
    fn shard_idx(key: &Key) -> usize {
        use std::hash::{Hash as _, Hasher as _};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        key.hash(&mut h);
        let mask = u64::try_from(DIR_SHARDS - 1).expect("dir shard mask fits u64");
        usize::try_from(h.finish() & mask).expect("dir shard index fits usize")
    }

    fn key_at(&self, slot: usize) -> Option<&Arc<Key>> {
        self.keys
            .get(slot / DIR_KEY_CHUNK)
            .and_then(|chunk| chunk.get(slot % DIR_KEY_CHUNK))
    }

    fn positions(&self, key: &Key) -> Option<&Vec<usize>> {
        self.positions[Self::shard_idx(key)].get(key)
    }

    fn retire(&mut self, slot: usize) {
        let chunk = self.keys.last_mut().expect("retiring last native chunk");
        let key = Arc::make_mut(chunk)
            .pop()
            .expect("retiring last native slot");
        if chunk.is_empty() {
            self.keys.pop();
        }
        self.len -= 1;
        let shard = Arc::make_mut(&mut self.positions[Self::shard_idx(&key)]);
        let positions = shard.get_mut(&key).expect("published native key");
        assert_eq!(positions.pop(), Some(slot));
        if positions.is_empty() {
            shard.remove(&key);
        }
    }

    fn truncate(&mut self, len: usize) {
        while self.len > len {
            self.retire(self.len - 1);
        }
    }

    fn bind(&mut self, slot: usize, key: &Key) {
        if self.key_at(slot).is_some_and(|old| old.as_ref() == key) {
            return;
        }
        let new_key = Arc::new(key.clone());
        let chunk_idx = slot / DIR_KEY_CHUNK;
        let offset = slot % DIR_KEY_CHUNK;
        if slot < self.len {
            let old = {
                let chunk = Arc::make_mut(&mut self.keys[chunk_idx]);
                std::mem::replace(&mut chunk[offset], Arc::clone(&new_key))
            };
            let old_shard = Arc::make_mut(&mut self.positions[Self::shard_idx(&old)]);
            let positions = old_shard.get_mut(&old).expect("published native key");
            positions.remove(positions.binary_search(&slot).expect("native slot"));
            if positions.is_empty() {
                old_shard.remove(&old);
            }
        } else {
            debug_assert_eq!(slot, self.len);
            if offset == 0 {
                self.keys.push(Arc::new(Vec::with_capacity(DIR_KEY_CHUNK)));
            }
            Arc::make_mut(&mut self.keys[chunk_idx]).push(Arc::clone(&new_key));
            self.len += 1;
        }
        let shard = Arc::make_mut(&mut self.positions[Self::shard_idx(key)]);
        let positions = shard.entry(new_key).or_default();
        positions.insert(positions.partition_point(|&i| i < slot), slot);
    }

    #[cfg(test)]
    fn shared_position_shards(&self, other: &Self) -> usize {
        self.positions
            .iter()
            .zip(&other.positions)
            .filter(|(a, b)| Arc::ptr_eq(a, b))
            .count()
    }

    #[cfg(test)]
    fn is_empty(&self) -> bool {
        self.len == 0 && self.positions.iter().all(|s| s.is_empty())
    }
}

#[derive(Default)]
pub struct FillLaws {
    segments: Vec<(usize, Arc<Segment>)>,
    native: Vec<usize>,
    other: Vec<usize>,
    directory: Directory,
    count: usize,
}

impl FillLaws {
    pub(super) fn start(index: &mut super::FillIndex) -> Self {
        Self {
            directory: std::mem::take(&mut index.directory),
            ..Self::default()
        }
    }

    pub(super) fn publish(&mut self, index: &mut super::FillIndex) {
        if self.directory.len > self.native.len() {
            self.directory.truncate(self.native.len());
        }
        index.directory = self.directory.clone();
    }

    pub fn law_count(&self) -> usize {
        self.count
    }

    fn block(&self, i: usize) -> (usize, &FillBlock) {
        let (offset, segment) = &self.segments[i];
        (*offset, &segment.laws)
    }

    pub(in crate::outcome) fn native(
        &self,
        key: &Key,
    ) -> impl Iterator<Item = (usize, &FillBlock)> {
        self.directory
            .positions(key)
            .into_iter()
            .flatten()
            .map(|&slot| self.block(self.native[slot]))
    }

    pub(in crate::outcome) fn other(&self) -> impl Iterator<Item = (usize, &FillBlock)> {
        self.other.iter().map(|&i| self.block(i))
    }

    pub fn iter(&self) -> impl Iterator<Item = &Law> {
        self.segments
            .iter()
            .flat_map(|(_, segment)| segment.laws.rows().iter())
    }

    pub(super) fn push(&mut self, segment: &Arc<Segment>, totals: &mut RefusalTotals) {
        totals.fast[0] += segment.fast_refusals[0];
        totals.fast[1] += segment.fast_refusals[1];
        totals.fast[2] += segment.fast_refusals[2];
        if !segment.other_refusals.is_empty() {
            for (reason, &count) in segment.other_refusals.iter() {
                if let Some(total) = totals.other.get_mut(reason) {
                    *total += count;
                } else {
                    totals.other.insert(reason.clone(), count);
                }
            }
        }
        if segment.laws.is_empty() {
            return;
        }
        if let Some(key) = segment.laws.native_key() {
            self.directory.bind(self.native.len(), key);
            self.native.push(self.segments.len());
        } else {
            self.other.push(self.segments.len());
        }
        self.segments.push((self.count, segment.clone()));
        self.count += segment.laws.len();
    }
}

pub(super) struct Cached {
    pub seen: bool,
    pub(super) inputs: Inputs,
    support: super::Support,
    checked: std::sync::Weak<super::Statistics>,
    pub(super) orders: BatchId,
    template: Option<Arc<ColdTemplate>>,
    pub segment: Arc<Segment>,
}

impl Cached {
    pub(super) fn matches_statistics(&mut self, statistics: &Arc<super::Statistics>) -> bool {
        if !std::ptr::eq(self.checked.as_ptr(), Arc::as_ptr(statistics)) {
            if !self.support.current(statistics) {
                return false;
            }
            self.checked = Arc::downgrade(statistics);
        }
        true
    }

    pub(super) fn cold_key(&self) -> Option<&super::depth::ColdKey> {
        self.support.cold.as_ref()
    }

    /// Update a clock-only cold IOC segment in O(1) using its retained [`ColdTemplate`].
    /// Returns `true` iff the segment was refreshed without rebuilding legs/ladders.
    pub(super) fn refresh_cold(&mut self, floors: Option<(u64, u64, u64)>) -> bool {
        let Some(template) = &self.template else {
            return false;
        };
        if let Some(cold) = &mut self.support.cold {
            cold.set_floors(floors);
        }
        if template.orders_len() > 0 {
            self.segment = cold_segment(template, floors);
        }
        true
    }

    pub(super) fn matches_support(
        &mut self,
        statistics: &Arc<super::Statistics>,
        cold_matches: impl FnOnce(&super::depth::ColdKey) -> bool,
    ) -> bool {
        if self.support.cold.as_ref().is_some_and(|prior| !cold_matches(prior)) {
            return false;
        }
        self.matches_statistics(statistics)
    }

    pub(super) fn matches(
        &mut self,
        menu: &Menu,
        inputs: &Inputs,
        statistics: &Arc<super::Statistics>,
        cold_matches: impl FnOnce(&super::depth::ColdKey) -> bool,
    ) -> bool {
        if self.inputs != *inputs || !self.orders.ptr_eq(&menu.alternatives.identity()) {
            return false;
        }
        self.matches_support(statistics, cold_matches)
    }
}

#[derive(PartialEq, Eq)]
pub(super) struct Inputs {
    pub name: Name,
    pub(super) touch: Option<(Option<Q>, Option<Q>)>,
    pub(super) priced: bool,
}

impl Inputs {
    pub fn of(
        menu: &Menu,
        reads: &impl super::evidence::Reads,
        priced: &impl Fn(&str, &Key) -> bool,
        prior: &HashMap<String, HashMap<Key, Cached>>,
    ) -> Option<Self> {
        let [claim] = menu.domain.claims.as_slice() else {
            return None;
        };
        let origin = claim.origin.as_str();
        let listing = &claim.listing;
        let prints = reads.tracks(origin, listing);
        // A retained batch already established all legs have the same
        // native key. A newly tracked queue must still exclude passives.
        if prints
            || !prior
                .get(origin)
                .and_then(|by_listing| by_listing.get(listing))
                .is_some_and(|old| old.orders.ptr_eq(&menu.alternatives.identity()))
        {
            for alt in &menu.alternatives[1..] {
                let [leg] = alt.legs.as_slice() else {
                    return None;
                };
                if leg.origin != origin
                    || &leg.listing != listing
                    || leg.quote.is_some()
                    || leg.settlement().is_none()
                    || (prints && !leg.mode.immediate())
                {
                    return None;
                }
            }
        }
        Some(Self {
            touch: reads.touch(origin, listing),
            priced: priced(origin, listing),
            name: (claim.origin.clone(), claim.listing.clone()),
        })
    }

    pub(super) fn bind(
        self,
        menu: &Menu,
        segment: Arc<Segment>,
        seen: bool,
        support: super::Support,
        statistics: &Arc<super::Statistics>,
        template: Option<Arc<ColdTemplate>>,
    ) -> Cached {
        Cached {
            seen,
            inputs: self,
            support,
            checked: Arc::downgrade(statistics),
            orders: menu.alternatives.identity(),
            template,
            segment,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::{credal::OrderRef, tests::decision::one_take};

    #[test]
    fn native_offsets_follow_repricing_duplicates_replacement_and_retirement() {
        let (_, _, leg) = one_take(10);
        let order = OrderRef::of(&leg);
        let mut other = order.clone();
        other.listing.1.push(0);
        let contact = |order: &OrderRef| Law::Contact {
            order: Box::new(order.clone()),
            upper: Q::one(),
        };
        let group = |rows| Segment::new(FillBlock::new(rows), Counts::new());
        let a = group(vec![contact(&order)]);
        let b = group(vec![contact(&other)]);
        let pair = group(vec![contact(&order), contact(&other)]);
        let mut index = super::super::FillIndex::default();
        let mut publish = |blocks: &[&Arc<Segment>]| {
            let mut output = FillLaws::start(&mut index);
            for block in blocks {
                output.push(block, &mut RefusalTotals::default());
            }
            output.publish(&mut index);
            output
        };
        let offsets = |laws: &FillLaws, order: &OrderRef| {
            laws.native(&order.listing)
                .map(|(i, _)| i)
                .collect::<Vec<_>>()
        };
        let first = publish(&[&a, &b, &a]);
        let shifted = publish(&[&pair, &a, &b, &a]);
        assert_eq!(first.directory.shared_position_shards(&shifted.directory), DIR_SHARDS);
        assert_eq!(offsets(&shifted, &order), [2, 4]);
        assert_eq!(shifted.other().map(|(i, _)| i).collect::<Vec<_>>(), [0]);
        let revised = publish(&[&b, &a]);
        // Concurrent hold of `first` must CoW-copy only the 1-2 mutated shards, leaving >= 254 shared.
        assert!(
            first.directory.shared_position_shards(&revised.directory) >= DIR_SHARDS - 2,
            "mutating two keys under concurrent hold must leave untouched shards Arc-shared"
        );
        assert_eq!(offsets(&revised, &order), [1]);
        assert_eq!(offsets(&revised, &other), [0]);
        assert_eq!(offsets(&first, &order), [0, 2]);
        let empty = publish(&[]);
        assert!(empty.directory.is_empty());
        assert_eq!(offsets(&publish(&[&a]), &order), [0]);
    }
}
