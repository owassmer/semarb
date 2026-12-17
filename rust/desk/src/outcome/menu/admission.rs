//! Ordered bundles share an admission result exactly when their legs use
//! the same clocks and maker touches. Every RFQ has its own evidence.
//! No check result survives a cut. Only the input incidence and the last
//! filtered membership are shared across immutable batch snapshots.
use super::{Alternative, Alternatives, Side};
use std::{
    collections::{BTreeSet, HashMap, VecDeque},
    sync::{Arc, Mutex, Weak},
};

struct Group {
    first: u32,
    count: u64,
}

#[derive(Clone, PartialEq, Eq)]
enum Rejected {
    Small(u64),
    Large(Vec<u32>),
}

impl Rejected {
    fn is_empty(&self) -> bool {
        match self {
            Self::Small(mask) => *mask == 0,
            Self::Large(ids) => ids.is_empty(),
        }
    }

    fn contains(&self, group: u32) -> bool {
        match self {
            Self::Small(mask) => (*mask & (1u64 << group)) != 0,
            Self::Large(ids) => ids.binary_search(&group).is_ok(),
        }
    }
}

pub(super) struct InputGroups {
    groups: Box<[Group]>,
    by_action: Box<[u32]>,
    filtered: Mutex<Option<(Rejected, Alternatives)>>,
}

impl InputGroups {
    fn compile(rows: &[Alternative]) -> Self {
        let mut groups = Vec::<Group>::new();
        let mut by_action = Vec::with_capacity(rows.len());
        let mut native = HashMap::new();
        let mut signature = Vec::new();
        for (index, row) in rows.iter().enumerate() {
            signature.clear();
            for (leg_index, leg) in row.legs.iter().enumerate() {
                if leg.quote.is_some() {
                    break;
                }
                let immediate = leg.mode.immediate();
                let joint = row.legs.len() > 1 && !(row.sequential && leg_index == 0);
                signature.push((
                    &leg.origin,
                    &leg.listing,
                    immediate,
                    !immediate && leg.side == Side::Buy,
                    joint,
                ));
            }
            let id = if signature.len() != row.legs.len() {
                groups.len()
            } else if let Some(&id) = native.get(signature.as_slice()) {
                id
            } else {
                native.insert(signature.clone(), groups.len());
                groups.len()
            };
            if id == groups.len() {
                groups.push(Group {
                    first: u32::try_from(index).expect("alternative index fits u32"),
                    count: 0,
                });
            }
            groups[id].count += 1;
            by_action.push(u32::try_from(id).expect("input group fits u32"));
        }
        Self {
            groups: groups.into_boxed_slice(),
            by_action: by_action.into_boxed_slice(),
            filtered: Mutex::default(),
        }
    }

    fn restrict(&self, rows: &[Alternative], rejected: Rejected) -> Alternatives {
        let mut cached = self.filtered.lock().expect("admission membership poisoned");
        if let Some((prior, subset)) = &*cached {
            if *prior == rejected {
                return subset.clone();
            }
        }
        let subset = Alternatives::from(
            rows.iter()
                .zip(self.by_action.iter())
                .filter(|(_, &group)| !rejected.contains(group))
                .map(|(row, _)| row.clone())
                .collect::<Vec<_>>(),
        );
        *cached = Some((rejected, subset.clone()));
        subset
    }
}

impl Alternatives {
    pub(super) fn admit(&mut self, mut allowed: impl FnMut(&Alternative, u64) -> bool) {
        if self.len() <= 1 {
            return;
        }
        let inputs = self.1.inputs.get_or_init(|| InputGroups::compile(self));
        let small_bits = usize::try_from(u64::BITS).expect("u64::BITS fits usize");
        let rejected = if inputs.groups.len() <= small_bits {
            let mut mask = 0u64;
            for (id, group) in inputs.groups.iter().enumerate() {
                let first = usize::try_from(group.first).expect("u32 fits usize");
                if !allowed(&self[first], group.count) {
                    mask |= 1u64 << id;
                }
            }
            Rejected::Small(mask)
        } else {
            let mut ids = Vec::new();
            for (id, group) in inputs.groups.iter().enumerate() {
                let first = usize::try_from(group.first).expect("u32 fits usize");
                if !allowed(&self[first], group.count) {
                    ids.push(u32::try_from(id).expect("group id fits u32"));
                }
            }
            Rejected::Large(ids)
        };
        if !rejected.is_empty() {
            *self = inputs.restrict(self, rejected);
        }
    }
}

/// Contiguous run of unchanged admitted batches whose dense menu slot shifted from
/// `old_start..old_start + len` to `new_start..new_start + len` without modifying their
/// `(alternatives, domain)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::outcome) struct SlotShift {
    pub old_start: usize,
    pub new_start: usize,
    pub len: usize,
}

/// Edits on the final ordered batches. Unchanged scopes that shifted dense menu slots due to an
/// earlier insertion or removal are recorded as contiguous [`SlotShift`] runs rather than being
/// marked replaced, keeping downstream consumers `O(|eligible| + |changed|)`.
/// A missed parent or a reset requires consuming the complete snapshot.
#[derive(Default)]
pub struct AdmissionDelta {
    pub parent: Option<u64>,
    pub revision: u64,
    pub changed: BTreeSet<usize>,
    pub len: usize,
    pub(in crate::outcome) shifts_by_old: Vec<SlotShift>,
    pub(in crate::outcome) shifts_by_new: Vec<SlotShift>,
}

impl AdmissionDelta {
    /// Whether any unchanged batch shifted dense menu positions on this cut.
    pub(in crate::outcome) fn has_shifts(&self) -> bool {
        !self.shifts_by_old.is_empty()
    }

    /// Map an unchanged previous-cut dense menu slot to its current-cut slot, or `None` if that
    /// slot was retired, replaced, or overwritten by a shifted batch.
    pub(in crate::outcome) fn old_to_new(&self, old_slot: usize) -> Option<usize> {
        let idx = self
            .shifts_by_old
            .partition_point(|s| s.old_start <= old_slot);
        if let Some(prev) = idx.checked_sub(1) {
            let s = self.shifts_by_old[prev];
            if old_slot < s.old_start + s.len {
                return Some(s.new_start + (old_slot - s.old_start));
            }
        }
        if old_slot >= self.len || self.changed.contains(&old_slot) {
            return None;
        }
        let dest_idx = self
            .shifts_by_new
            .partition_point(|s| s.new_start <= old_slot);
        if let Some(prev) = dest_idx.checked_sub(1) {
            let s = self.shifts_by_new[prev];
            if old_slot < s.new_start + s.len {
                return None;
            }
        }
        Some(old_slot)
    }
}

type BatchSlot = (super::BatchId, Weak<super::WorldDomain>);
type PtrFallback = (HashMap<(usize, usize), VecDeque<usize>>, Vec<bool>);

fn matches_slot(slot: &BatchSlot, menu: &super::Menu) -> bool {
    std::ptr::eq(slot.0.as_ptr(), Arc::as_ptr(&menu.alternatives.0))
        && std::ptr::eq(slot.1.as_ptr(), Arc::as_ptr(&menu.domain))
}

fn slot_addr(menu: &super::Menu) -> (usize, usize) {
    (
        Arc::as_ptr(&menu.alternatives.0).addr(),
        Arc::as_ptr(&menu.domain).addr(),
    )
}

fn push_shift(shifts: &mut Vec<SlotShift>, old_slot: usize, new_slot: usize) {
    if let Some(last) = shifts.last_mut() {
        if last.old_start + last.len == old_slot && last.new_start + last.len == new_slot {
            last.len += 1;
            return;
        }
    }
    shifts.push(SlotShift {
        old_start: old_slot,
        new_start: new_slot,
        len: 1,
    });
}

#[derive(Default)]
pub(super) struct History {
    batches: Vec<BatchSlot>,
    delta: AdmissionDelta,
}

impl History {
    pub(super) fn publish_all<M: std::borrow::Borrow<super::Menu>>(
        &mut self,
        revision: u64,
        continuous: bool,
        menus: &[M],
    ) {
        let previous = self.delta.revision;
        let linked = continuous && previous != 0 && previous.checked_add(1) == Some(revision);
        let len = menus.len();
        let make_slot = |menu: &super::Menu| -> BatchSlot {
            (menu.alternatives.identity(), Arc::downgrade(&menu.domain))
        };
        if !linked {
            self.batches = menus.iter().map(|m| make_slot(m.borrow())).collect();
            self.delta = AdmissionDelta {
                parent: None,
                revision,
                changed: (0..len).collect(),
                len,
                shifts_by_old: Vec::new(),
                shifts_by_new: Vec::new(),
            };
            return;
        }

        let prev_len = self.batches.len();
        let mut next_batches: Vec<BatchSlot> = Vec::with_capacity(len);
        let mut changed = BTreeSet::new();
        let mut shifts_by_new: Vec<SlotShift> = Vec::new();

        // Fast path: linear cursor with O(1) insertion/deletion/in-place lookahead.
        // Only builds a pointer-identity lookup table if non-local reordering occurs.
        let mut cursor = 0usize;
        let mut skipped: Vec<usize> = Vec::new();
        let mut fallback: Option<PtrFallback> = None;

        for (new_idx, menu_ref) in menus.iter().enumerate() {
            let menu = menu_ref.borrow();
            if let Some((by_ptr, claimed)) = fallback.as_mut() {
                while cursor < prev_len && claimed[cursor] {
                    cursor += 1;
                }
                if cursor < prev_len && matches_slot(&self.batches[cursor], menu) {
                    claimed[cursor] = true;
                    if cursor != new_idx {
                        push_shift(&mut shifts_by_new, cursor, new_idx);
                    }
                    cursor += 1;
                    next_batches.push(make_slot(menu));
                    continue;
                }
                let addr = slot_addr(menu);
                let mut matched = None;
                if let Some(queue) = by_ptr.get_mut(&addr) {
                    while let Some(old_idx) = queue.pop_front() {
                        if !claimed[old_idx] && matches_slot(&self.batches[old_idx], menu) {
                            claimed[old_idx] = true;
                            matched = Some(old_idx);
                            break;
                        }
                    }
                }
                if let Some(old_idx) = matched {
                    if old_idx != new_idx {
                        push_shift(&mut shifts_by_new, old_idx, new_idx);
                    }
                    cursor = old_idx + 1;
                } else {
                    changed.insert(new_idx);
                }
                next_batches.push(make_slot(menu));
                continue;
            }

            // Fast cursor match (zero allocations).
            if self.batches.get(cursor).is_some_and(|slot| matches_slot(slot, menu)) {
                if cursor != new_idx {
                    push_shift(&mut shifts_by_new, cursor, new_idx);
                }
                cursor += 1;
                next_batches.push(make_slot(menu));
                continue;
            }

            // Single-element deletion (or adjacent swap) lookahead: `batches[cursor + 1]` matches `menus[new_idx]`.
            if self
                .batches
                .get(cursor + 1)
                .is_some_and(|slot| matches_slot(slot, menu))
            {
                skipped.push(cursor);
                let old_idx = cursor + 1;
                if old_idx != new_idx {
                    push_shift(&mut shifts_by_new, old_idx, new_idx);
                }
                cursor = old_idx + 1;
                next_batches.push(make_slot(menu));
                continue;
            }

            // Single-element insertion lookahead: current `cursor` matches `menus[new_idx + 1]`.
            if self.batches.get(cursor).is_some_and(|slot| {
                menus
                    .get(new_idx + 1)
                    .is_some_and(|next_menu| matches_slot(slot, next_menu.borrow()))
            }) {
                changed.insert(new_idx);
                next_batches.push(make_slot(menu));
                continue;
            }

            // Single-element in-place edit lookahead: `batches[cursor + 1]` matches `menus[new_idx + 1]`.
            if self.batches.get(cursor + 1).is_some_and(|slot| {
                menus
                    .get(new_idx + 1)
                    .is_some_and(|next_menu| matches_slot(slot, next_menu.borrow()))
            }) {
                skipped.push(cursor);
                cursor += 1;
                changed.insert(new_idx);
                next_batches.push(make_slot(menu));
                continue;
            }

            // General fallback for multi-element insertions, deletions, or swaps.
            let mut claimed = vec![true; prev_len];
            let tail = self.batches[cursor.min(prev_len)..].len();
            let mut by_ptr: HashMap<(usize, usize), VecDeque<usize>> =
                HashMap::with_capacity(skipped.len() + tail);
            for &old_idx in skipped.iter() {
                claimed[old_idx] = false;
                let slot = &self.batches[old_idx];
                let addr = (slot.0.as_ptr().addr(), slot.1.as_ptr().addr());
                by_ptr.entry(addr).or_default().push_back(old_idx);
            }
            for (old_idx, slot) in self.batches.iter().enumerate().skip(cursor) {
                claimed[old_idx] = false;
                let addr = (slot.0.as_ptr().addr(), slot.1.as_ptr().addr());
                by_ptr.entry(addr).or_default().push_back(old_idx);
            }
            skipped.clear();
            let addr = slot_addr(menu);
            let mut matched = None;
            if let Some(queue) = by_ptr.get_mut(&addr) {
                while let Some(old_idx) = queue.pop_front() {
                    if !claimed[old_idx] && matches_slot(&self.batches[old_idx], menu) {
                        claimed[old_idx] = true;
                        matched = Some(old_idx);
                        break;
                    }
                }
            }
            if let Some(old_idx) = matched {
                if old_idx != new_idx {
                    push_shift(&mut shifts_by_new, old_idx, new_idx);
                }
                cursor = old_idx + 1;
            } else {
                changed.insert(new_idx);
            }
            fallback = Some((by_ptr, claimed));
            next_batches.push(make_slot(menu));
        }

        // `shifts_by_new` is already sorted by `new_start`. Build `shifts_by_old` sorted by `old_start`.
        let mut shifts_by_old = shifts_by_new.clone();
        shifts_by_old.sort_unstable_by_key(|s| s.old_start);

        // Replace `self.batches` ONLY after all pointer comparisons finish so Weak allocations
        // remain pinned during matching (zero address-reuse aliasing).
        self.batches = next_batches;
        self.delta = AdmissionDelta {
            parent: Some(previous),
            revision,
            changed,
            len,
            shifts_by_old,
            shifts_by_new,
        };
    }
}

impl super::MenuState {
    pub fn admission(&self) -> &AdmissionDelta {
        &self.admitted.delta
    }

    pub fn require_inputs(
        &mut self,
        scoped: &mut super::Scoped,
        check: impl FnMut(&super::Leg, bool) -> Result<usize, String>,
        admit: impl FnMut(&super::Leg),
    ) {
        let revision = self.delta().revision;
        let continuous = self.delta().parent.is_some();
        scoped.filter_inputs(check, admit);
        self.admitted.publish_all(revision, continuous, &scoped.menus);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::tests::decision::one_take;

    #[test]
    fn edits_follow_filtered_membership_order_and_publication_gaps() {
        let (mut filtered, _, _) = one_take(10);
        let full_batch = one_take(10).0.menus.remove(0);
        let full = &full_batch;
        filtered.require_inputs(|_, _| Err("stale".into()), |_| {});
        let empty = &filtered.menus[0];
        assert_eq!(empty.alternatives.len(), 1);
        let mut state = History::default();
        let publish = |state: &mut History, revision, continuous, batches: &[&super::super::Menu]| {
            state.publish_all(revision, continuous, batches);
            let d = &state.delta;
            (
                d.parent,
                d.len,
                d.changed.iter().copied().collect::<Vec<_>>(),
                d.shifts_by_old.clone(),
            )
        };
        assert_eq!(publish(&mut state, 1, false, &[full, empty]), (None, 2, vec![0, 1], vec![]));
        assert_eq!(publish(&mut state, 2, true, &[full, empty]), (Some(1), 2, vec![], vec![]));
        // Swapping [full, empty] -> [empty, full] records shifts with zero false replacements.
        let (parent, len, changed, shifts) = publish(&mut state, 3, true, &[empty, full]);
        assert_eq!((parent, len, changed), (Some(2), 2, vec![]));
        assert_eq!(
            shifts,
            vec![
                SlotShift { old_start: 0, new_start: 1, len: 1 },
                SlotShift { old_start: 1, new_start: 0, len: 1 },
            ]
        );
        assert_eq!(state.delta.old_to_new(0), Some(1));
        assert_eq!(state.delta.old_to_new(1), Some(0));
        // Dropping the tail leaves slot 0 intact in place.
        assert_eq!(publish(&mut state, 4, true, &[empty]), (Some(3), 1, vec![], vec![]));
        assert_eq!(state.delta.old_to_new(0), Some(0));
        assert_eq!(state.delta.old_to_new(1), None);
        // Replacing slot 0 marks slot 0 changed.
        assert_eq!(publish(&mut state, 5, true, &[full]), (Some(4), 1, vec![0], vec![]));
        assert_eq!(state.delta.old_to_new(0), None);
        // Revision gap and non-continuous cut force full replacement.
        assert_eq!(publish(&mut state, 7, true, &[full]), (None, 1, vec![0], vec![]));
        assert_eq!(publish(&mut state, 8, false, &[full]), (None, 1, vec![0], vec![]));
        // Same alternatives but fresh WorldDomain marks changed.
        let mut revised = one_take(10).0.menus.remove(0);
        revised.alternatives = full.alternatives.clone();
        assert_eq!(publish(&mut state, 9, true, &[&revised]), (Some(8), 1, vec![0], vec![]));
    }

    #[test]
    fn insertion_and_deletion_shift_unchanged_batches_in_one_run() {
        let a = one_take(10).0.menus.remove(0);
        let b = one_take(20).0.menus.remove(0);
        let c = one_take(30).0.menus.remove(0);
        let x = one_take(40).0.menus.remove(0);
        let mut state = History::default();
        // Cut 1: [a, b, c]
        state.publish_all(1, false, &[&a, &b, &c]);
        assert_eq!(state.delta.changed.len(), 3);
        // Cut 2: insert x at front -> [x, a, b, c]: only slot 0 changed, a..c shift as one run!
        state.publish_all(2, true, &[&x, &a, &b, &c]);
        assert_eq!(state.delta.changed.iter().copied().collect::<Vec<_>>(), vec![0]);
        assert_eq!(
            state.delta.shifts_by_old,
            vec![SlotShift { old_start: 0, new_start: 1, len: 3 }]
        );
        assert_eq!(state.delta.old_to_new(0), Some(1));
        assert_eq!(state.delta.old_to_new(1), Some(2));
        assert_eq!(state.delta.old_to_new(2), Some(3));
        // Cut 3: delete a at slot 1 -> [x, b, c]: zero changed, x stays at 0, b..c shift 2..4 -> 1..3!
        state.publish_all(3, true, &[&x, &b, &c]);
        assert!(state.delta.changed.is_empty());
        assert_eq!(
            state.delta.shifts_by_old,
            vec![SlotShift { old_start: 2, new_start: 1, len: 2 }]
        );
        assert_eq!(state.delta.old_to_new(0), Some(0));
        assert_eq!(state.delta.old_to_new(1), None);
        assert_eq!(state.delta.old_to_new(2), Some(1));
        assert_eq!(state.delta.old_to_new(3), Some(2));
    }
}
