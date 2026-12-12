//! Stable subscription ownership. A symbol's slot never moves while it has
//! any owner. Only the range containing a change needs another snapshot.
use super::{shard_of_symbol, WakeHandle, WsSlotAssignment};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, RwLock};

#[derive(Default)]
struct Catalog {
    slots: Vec<Option<String>>,
    free: BTreeSet<usize>,
    by_symbol: BTreeMap<String, usize>,
    references: BTreeMap<String, usize>,
    live: BTreeMap<String, Option<u64>>,
    expiry: BTreeSet<(u64, String)>,
    // One counter per range for each declared socket capacity, shared by
    // receivers of the same layout. Registering late still takes a full first read.
    ranges: BTreeMap<usize, Vec<Arc<AtomicU64>>>,
}

impl Catalog {
    fn changed(&self, index: usize) {
        for (&capacity, revisions) in &self.ranges {
            if let Some(revision) = revisions.get(index / capacity) {
                revision.fetch_add(1, Ordering::Release);
            }
        }
    }

    fn activate(&mut self, symbol: &str) -> bool {
        if self.by_symbol.contains_key(symbol) {
            return false;
        }
        let i = match self.free.pop_first() {
            Some(i) => i,
            None => {
                self.slots.push(None);
                self.slots.len() - 1
            }
        };
        self.slots[i] = Some(symbol.to_owned());
        self.by_symbol.insert(symbol.to_owned(), i);
        self.changed(i);
        true
    }

    fn retire_unowned(&mut self, symbol: &str) -> bool {
        if self.live.contains_key(symbol) || self.references.contains_key(symbol) {
            return false;
        }
        let Some(i) = self.by_symbol.remove(symbol) else {
            return false;
        };
        self.slots[i] = None;
        self.free.insert(i);
        self.changed(i);
        true
    }

    fn clear_live(&mut self, symbol: &str) {
        if let Some(Some(expiry)) = self.live.remove(symbol) {
            self.expiry.remove(&(expiry, symbol.to_owned()));
        }
    }

    fn members(&self, assignment: WsSlotAssignment) -> impl Iterator<Item = &String> {
        let (slice, shard) = match assignment {
            WsSlotAssignment::HashShard {
                shard_idx,
                shard_count,
            } => (self.slots.as_slice(), Some((shard_idx, shard_count))),
            WsSlotAssignment::RangeSlot { slot_idx, capacity } => {
                let first = match slot_idx.checked_mul(capacity) {
                    Some(i) => i.min(self.slots.len()),
                    None => self.slots.len(),
                };
                let end = first + capacity.min(self.slots.len() - first);
                (&self.slots[first..end], None)
            }
        };
        slice
            .iter()
            .flatten()
            .filter(move |s| shard.is_none_or(|(i, n)| shard_of_symbol(s, n) == i))
    }
}

#[derive(Default)]
pub struct SymbolBus {
    catalog: RwLock<Catalog>,
    // REST walks compare only with their own source. Never hold the catalog
    // while building or comparing a whole page sequence.
    sources: Mutex<BTreeMap<String, BTreeSet<String>>>,
    version: AtomicU64,
    wakes: Mutex<Vec<WakeHandle>>,
}

impl SymbolBus {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn version(&self) -> u64 {
        self.version.load(Ordering::Acquire)
    }
    pub fn len(&self) -> usize {
        self.catalog.read().expect("catalog").by_symbol.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub(super) fn span(&self) -> usize {
        self.catalog.read().expect("catalog").slots.len()
    }
    pub fn register_wake(&self, wake: WakeHandle) {
        self.wakes.lock().expect("wakes").push(wake);
    }

    pub(super) fn revision(&self, capacity: usize, slot: usize) -> Arc<AtomicU64> {
        assert!(capacity > 0);
        let mut c = self.catalog.write().expect("catalog");
        let ranges = c.ranges.entry(capacity).or_default();
        if ranges.len() <= slot {
            ranges.resize_with(slot + 1, || Arc::new(AtomicU64::new(0)));
        }
        Arc::clone(&ranges[slot])
    }

    fn update(&self, apply: impl FnOnce(&mut Catalog) -> bool) {
        let mut c = self.catalog.write().expect("catalog");
        if apply(&mut c) {
            self.version.fetch_add(1, Ordering::Release);
            drop(c);
            for h in self.wakes.lock().expect("wakes").iter() {
                let _ = h.wake();
            }
        }
    }

    /// Even a partial walk supplies positive observations. It cannot withdraw
    /// another source's observations or establish absence before its own EOF.
    pub(super) fn publish_page(&self, source: &str, page: &[String]) {
        let mut sources = self.sources.lock().expect("source sets");
        let held = sources.entry(source.to_owned()).or_default();
        let added: Vec<_> = page
            .iter()
            .filter(|s| !s.is_empty() && held.insert((*s).clone()))
            .collect();
        if added.is_empty() {
            return;
        }
        self.update(|c| {
            let mut changed = false;
            for s in added {
                *c.references.entry(s.clone()).or_default() += 1;
                changed |= c.activate(s);
            }
            changed
        });
    }

    pub fn publish_merge(&self, partial: &[String]) {
        self.publish_page("default", partial);
    }
    pub fn publish_complete(&self, complete: &[String]) {
        self.publish_source_complete("default", complete);
    }

    pub fn publish_source_complete(&self, source: &str, complete: &[String]) {
        let next: BTreeSet<_> = complete.iter().filter(|s| !s.is_empty()).cloned().collect();
        self.replace(source, next);
    }

    pub(super) fn replace(&self, source: &str, next: BTreeSet<String>) {
        let mut sources = self.sources.lock().expect("source sets");
        let held = sources.entry(source.to_owned()).or_default();
        let added: Vec<_> = next.difference(held).collect();
        let removed: Vec<_> = held.difference(&next).collect();
        if added.is_empty() && removed.is_empty() {
            return;
        }
        self.update(|c| {
            let mut changed = false;
            for s in removed {
                let n = c.references.get_mut(s).expect("source owns symbol");
                *n -= 1;
                if *n == 0 {
                    c.references.remove(s);
                    changed |= c.retire_unowned(s);
                }
            }
            for s in added {
                *c.references.entry(s.clone()).or_default() += 1;
                changed |= c.activate(s);
            }
            changed
        });
        *held = next;
    }

    pub fn publish_live_declared_with_expiry(&self, symbol: &str, close: Option<u64>) {
        if symbol.is_empty() {
            return;
        }
        self.update(|c| {
            if let Some(old) = c.live.get(symbol) {
                if close.is_none() || close == *old {
                    return false;
                }
            }
            c.clear_live(symbol);
            c.live.insert(symbol.to_owned(), close);
            if let Some(end) = close {
                c.expiry.insert((end, symbol.to_owned()));
            }
            c.activate(symbol)
        });
    }
    pub fn publish_live_declared(&self, symbol: &str) {
        self.publish_live_declared_with_expiry(symbol, None);
    }
    pub fn retire_live_declared(&self, symbol: &str) {
        self.update(|c| {
            c.clear_live(symbol);
            c.retire_unowned(symbol)
        });
    }
    pub fn prune_expired_live_declared(&self, now_secs: u64) -> usize {
        let mut retired = 0;
        self.update(|c| {
            while c.expiry.first().is_some_and(|(at, _)| *at < now_secs) {
                let (_, s) = c.expiry.pop_first().expect("expired symbol");
                c.live.remove(&s);
                retired += usize::from(c.retire_unowned(&s));
            }
            retired != 0
        });
        retired
    }

    pub(super) fn snapshot(
        &self,
        assignment: WsSlotAssignment,
        revision: &AtomicU64,
    ) -> (BTreeSet<String>, u64) {
        let c = self.catalog.read().expect("catalog");
        (
            c.members(assignment).cloned().collect(),
            revision.load(Ordering::Acquire),
        )
    }
    pub fn snapshot_for(&self, assignment: WsSlotAssignment) -> BTreeSet<String> {
        self.snapshot(assignment, &self.version).0
    }
    pub fn has_any_for(&self, assignment: WsSlotAssignment) -> bool {
        self.catalog
            .read()
            .expect("catalog")
            .members(assignment)
            .next()
            .is_some()
    }
    pub(super) fn global_snapshot(&self, assignment: WsSlotAssignment) -> (BTreeSet<String>, u64) {
        self.snapshot(assignment, &self.version)
    }
}
