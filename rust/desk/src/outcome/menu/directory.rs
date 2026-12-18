//! A heartbeat advances one clock regardless of the number of sibling books.
//! A clock's age never rebuilds its books: each leg carries its book's clock
//! and the valuation judges it. The clock's evidence deadlines only wake the
//! next valuation. Ledger time boundaries and monotonic evidence deadlines
//! are independent.
use super::{
    validity_ns, Arc, BTreeMap, BTreeSet, BookIndex, Key, LiveBook, Stamp,
};

type Name = (String, Key);
type Refusals = BTreeMap<String, u64>;

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
enum Clock {
    Stream(String, u64, u64),
    Receipt(usize),
}

impl Clock {
    fn selected(index: &BookIndex, key: &Name, slot: usize) -> Self {
        match index.clocks.continuity(key) {
            Some((stream, epoch)) => Self::Stream(key.0.clone(), stream, epoch),
            None => Self::Receipt(slot),
        }
    }
}

#[derive(Default)]
struct Group {
    members: BTreeSet<usize>,
    next: Option<u64>,
}

#[derive(Default)]
pub(super) struct Entry {
    pub books: Vec<Arc<LiveBook>>,
    pub refused: Refusals,
}

#[derive(Default)]
pub(super) struct Directory {
    last: Option<Stamp>,
    groups: BTreeMap<Clock, Group>,
    members: BTreeMap<usize, Clock>,
    deadlines: BTreeSet<(u64, Clock)>,
    lifecycle: BTreeSet<(u64, usize)>,
    scheduled: BTreeMap<usize, u64>,
    pub by_origin: BTreeMap<String, BTreeSet<usize>>,
    pub dirty: BTreeSet<usize>,
    admitted: BTreeMap<Name, Vec<Arc<LiveBook>>>,
    refusals: BTreeMap<Name, Refusals>,
    refresh: BTreeSet<Name>,
    ordered: Vec<Arc<LiveBook>>,
    generation: Arc<()>,
    pub rebased: bool,
    totals: Refusals,
}

impl Directory {
    pub(super) fn next_deadline(&self) -> (Option<u64>, Option<u64>) {
        (
            self.deadlines.first().map(|(ns, _)| *ns),
            self.lifecycle.first().map(|(ns, _)| *ns),
        )
    }

    /// Whether `name` currently has compiled books or a recorded refusal (skipping empty-ladder
    /// vacuous tail slots when pool headroom shifts).
    pub fn funding_sensitive(&self, name: &Name) -> bool {
        self.admitted.contains_key(name) || self.refusals.contains_key(name)
    }

    pub fn active(&self, name: &Name) -> impl Iterator<Item = &Arc<LiveBook>> + Clone {
        self.admitted
            .get(name)
            .into_iter()
            .flatten()
            .filter(|m| m.immediate)
    }

    fn remove(&mut self, name: &Name) {
        if self.admitted.remove(name).is_some() {
            self.refresh.insert(name.clone());
        }
        if let Some(refused) = self.refusals.remove(name) {
            for (reason, count) in refused {
                let total = self.totals.get_mut(&reason).expect("recorded refusal");
                *total -= count;
                if *total == 0 {
                    self.totals.remove(&reason);
                }
            }
        }
    }

    pub fn insert(&mut self, name: Name, entry: Entry) {
        self.remove(&name);
        for (reason, count) in &entry.refused {
            *self.totals.entry(reason.clone()).or_default() += count;
        }
        if !entry.refused.is_empty() {
            self.refusals.insert(name.clone(), entry.refused);
        }
        if !entry.books.is_empty() {
            self.refresh.insert(name.clone());
            self.admitted.insert(name, entry.books);
        }
    }

    pub fn clear_routes(&mut self, name: &Name) {
        if let Some(books) = self.admitted.get_mut(name) {
            self.refresh.insert(name.clone());
            for book in books {
                // An added route can make a previously refused column
                // executable even when neither ladder was populated.
                let book = Arc::make_mut(book);
                book.plans.invalidate();
                book.buy_routes.take();
                book.sell_routes.take();
            }
        }
    }

    pub fn materialize(&mut self) -> (Markets<'_>, Refusals) {
        // classified(measured_machine): splice small membership edits in place instead of rebuilding the full 200k-entry Vec
        const SPLICE_LIMIT: usize = 64;
        let refresh = std::mem::take(&mut self.refresh);
        let splice_allowed = refresh.len() <= SPLICE_LIMIT;
        let mut changed_indices = Vec::new();
        let mut membership_changed = false;
        for name in refresh {
            let target = (&name.0, &name.1);
            let first = self
                .ordered
                .partition_point(|m| (&m.origin, &m.key) < target);
            let end = self
                .ordered
                .partition_point(|m| (&m.origin, &m.key) <= target);
            let current: &[_] = match self.admitted.get(&name) {
                Some(books) => books,
                None => &[],
            };
            if end - first != current.len() {
                // A membership edit shifts dense menu coordinates.
                self.generation = Arc::default();
                membership_changed = true;
                if splice_allowed {
                    self.ordered.splice(first..end, current.iter().cloned());
                    continue;
                }
                self.ordered = self.admitted.values().flatten().cloned().collect();
                break;
            }
            for (offset, (old, new)) in self.ordered[first..end].iter_mut().zip(current).enumerate()
            {
                if old.account != new.account
                    || old.settlement.is_some() != new.settlement.is_some()
                    || (!Arc::ptr_eq(&old.venue, &new.venue)
                        && super::layout::delivery_assets(&old.venue)
                            != super::layout::delivery_assets(&new.venue))
                {
                    self.generation = Arc::default();
                    membership_changed = true;
                }
                *old = new.clone();
                if !membership_changed {
                    changed_indices.push(first + offset);
                }
            }
        }
        if membership_changed {
            changed_indices.clear();
        }
        let markets = Markets {
            public: self.ordered.len(),
            rows: &mut self.ordered,
            originals: BTreeMap::new(),
            generation: Arc::downgrade(&self.generation),
            changed_indices,
        };
        (markets, self.totals.clone())
    }

    pub fn advance(
        &mut self,
        snapshot: &super::PricingSnapshot,
        names: &[Option<Name>],
        pending: &BTreeSet<usize>,
        at: Stamp,
    ) -> BTreeSet<usize> {
        let index = &*snapshot.index;
        let name = |slot: usize| names[slot].clone().expect("a projected slot is named");
        let reset = self
            .last
            .is_none_or(|last| at.monotonic_ns < last.monotonic_ns || at.wall_ns < last.wall_ns);
        if reset {
            *self = Self::default();
            self.rebased = true;
            self.dirty
                .extend(index.books.values().map(|entry| entry.slot));
        }
        self.last = Some(at);
        let mut changed = BTreeSet::new();
        while self
            .deadlines
            .first()
            .is_some_and(|(time, _)| *time <= at.monotonic_ns)
        {
            changed.insert(self.deadlines.pop_first().expect("due clock").1);
        }
        while self
            .lifecycle
            .first()
            .is_some_and(|(time, _)| *time <= at.wall_ns)
        {
            let (_, slot) = self.lifecycle.pop_first().expect("due lifecycle");
            self.scheduled.remove(&slot);
            self.dirty.insert(slot);
        }
        // A price publication on an existing connection can move the
        // socket clock in either direction. Keep its membership and ledger
        // deadline unless the selected source or a ledger dependency moved.
        for &slot in pending {
            if self.dirty.contains(&slot) {
                continue;
            }
            let key = name(slot);
            if index.books.contains_key(&key) {
                let clock = Clock::selected(index, &key, slot);
                if self.members.get(&slot) == Some(&clock) {
                    changed.insert(clock);
                    continue;
                }
            }
            self.dirty.insert(slot);
        }
        let mut dirty = std::mem::take(&mut self.dirty);
        for &slot in &dirty {
            let key = name(slot);
            if let Some(time) = self.scheduled.remove(&slot) {
                self.lifecycle.remove(&(time, slot));
            }
            if let Some(clock) = self.members.remove(&slot) {
                self.groups
                    .get_mut(&clock)
                    .expect("clock membership")
                    .members
                    .remove(&slot);
                changed.insert(clock);
            }
            if !index.books.contains_key(&key) {
                self.remove(&key);
                if let Some(slots) = self.by_origin.get_mut(&key.0) {
                    slots.remove(&slot);
                    if slots.is_empty() {
                        self.by_origin.remove(&key.0);
                    }
                }
                continue;
            }
            self.by_origin.entry(key.0.clone()).or_default().insert(slot);
            let clock = Clock::selected(index, &key, slot);
            self.groups
                .entry(clock.clone())
                .or_default()
                .members
                .insert(slot);
            self.members.insert(slot, clock.clone());
            changed.insert(clock);
            if let Some(ns) = snapshot.books.get(&key).and_then(|p| p.standing.takes_effect_after(at.wall_ns)) {
                self.lifecycle.insert((ns, slot));
                self.scheduled.insert(slot, ns);
            }
        }
        // Every publication still rebinds economic depth and authority.
        dirty.extend(pending);
        for clock in changed {
            let group = self.groups.get_mut(&clock).expect("known deadline");
            if let Some(next) = group.next.take() {
                self.deadlines.remove(&(next, clock.clone()));
            }
            let Some(&first) = group.members.first() else {
                self.groups.remove(&clock);
                continue;
            };
            let observed = index.observed(&name(first)).expect("selected book clock");
            let next = [
                Some(observed),
                observed.checked_add(validity_ns(true)),
                observed.checked_add(validity_ns(false)),
            ]
            .into_iter()
            .flatten()
            .filter(|&ns| ns > at.monotonic_ns)
            .min();
            if let Some(ns) = next {
                group.next = Some(ns);
                self.deadlines.insert((ns, clock));
            }
        }
        dirty
    }
}

/// Only solicited public books are detached. Restore their public identities
/// and retire bilateral-only rows even on refusal or early return.
pub(super) struct Markets<'a> {
    pub generation: std::sync::Weak<()>,
    pub public: usize,
    pub changed_indices: Vec<usize>,
    rows: &'a mut Vec<Arc<LiveBook>>,
    originals: BTreeMap<usize, Arc<LiveBook>>,
}

impl std::ops::Deref for Markets<'_> {
    type Target = [Arc<LiveBook>];
    fn deref(&self) -> &Self::Target {
        self.rows
    }
}

impl Markets<'_> {
    pub fn push(&mut self, book: Arc<LiveBook>) {
        self.rows.push(book);
    }

    pub fn edit(&mut self, index: usize) -> &mut LiveBook {
        if index < self.public {
            self.originals
                .entry(index)
                .or_insert_with(|| self.rows[index].clone());
            self.changed_indices.push(index);
        }
        Arc::make_mut(&mut self.rows[index])
    }
}

impl Drop for Markets<'_> {
    fn drop(&mut self) {
        self.rows.truncate(self.public);
        for (index, original) in std::mem::take(&mut self.originals) {
            self.rows[index] = original;
        }
    }
}
