//! Ordered bundles share an admission result exactly when their legs use
//! the same clocks and maker touches. Every RFQ has its own evidence.
//! No check result survives a cut. Only the input incidence and the last
//! filtered membership are shared across immutable batch snapshots.
use super::{Alternative, Alternatives, Side};
use std::{collections::HashMap, sync::Mutex};

struct Group {
    first: usize,
    count: u64,
}

pub(super) struct InputGroups {
    groups: Vec<Group>,
    by_action: Vec<usize>,
    filtered: Mutex<Option<(Vec<usize>, Alternatives)>>,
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
                    first: index,
                    count: 0,
                });
            }
            groups[id].count += 1;
            by_action.push(id);
        }
        Self {
            groups,
            by_action,
            filtered: Mutex::default(),
        }
    }

    fn restrict(&self, rows: &[Alternative], rejected: Vec<usize>) -> Alternatives {
        let mut cached = self.filtered.lock().expect("admission membership poisoned");
        if let Some((prior, subset)) = &*cached {
            if *prior == rejected {
                return subset.clone();
            }
        }
        let mut allowed = vec![true; self.groups.len()];
        for &id in &rejected {
            allowed[id] = false;
        }
        let subset = Alternatives::from(
            rows.iter()
                .zip(&self.by_action)
                .filter(|(_, group)| allowed[**group])
                .map(|(row, _)| row.clone())
                .collect::<Vec<_>>(),
        );
        *cached = Some((rejected, subset.clone()));
        subset
    }
}

impl Alternatives {
    pub(super) fn admit(&mut self, mut allowed: impl FnMut(&Alternative, u64) -> bool) {
        let inputs = self.1.inputs.get_or_init(|| InputGroups::compile(self));
        let mut rejected = Vec::new();
        for (id, group) in inputs.groups.iter().enumerate() {
            if !allowed(&self[group.first], group.count) {
                rejected.push(id);
            }
        }
        if !rejected.is_empty() {
            *self = inputs.restrict(self, rejected);
        }
    }
}

/// Edits on the final ordered batches. Discard positions at or beyond
/// len and replace each changed position from the current Scoped menu.
/// A missed parent or a reset requires consuming the complete snapshot.
#[derive(Default)]
pub struct AdmissionDelta {
    pub parent: Option<u64>,
    pub revision: u64,
    pub changed: std::collections::BTreeSet<usize>,
    pub len: usize,
}

#[derive(Default)]
pub(super) struct History {
    batches: Vec<(super::BatchId, std::sync::Weak<super::WorldDomain>)>,
    delta: AdmissionDelta,
}

impl History {
    fn begin(&mut self, revision: u64, continuous: bool, len: usize) {
        let previous = self.delta.revision;
        let linked = continuous && previous != 0 && previous.checked_add(1) == Some(revision);
        self.delta = AdmissionDelta {
            parent: linked.then_some(previous),
            revision,
            changed: Default::default(),
            len,
        };
        self.batches.truncate(len);
    }

    fn publish(&mut self, index: usize, menu: &super::Menu) {
        use std::sync::Arc;
        let batch = &menu.alternatives;
        let current = || (batch.identity(), Arc::downgrade(&menu.domain));
        if let Some((orders, domain)) = self.batches.get_mut(index) {
            // Weak references prevent address reuse, including in-place
            // edits through Arc::make_mut. Membership changes matter even
            // when a hold-only batch is shared by unrelated claims.
            if self.delta.parent.is_some()
                && std::ptr::eq(orders.as_ptr(), Arc::as_ptr(&batch.0))
                && std::ptr::eq(domain.as_ptr(), Arc::as_ptr(&menu.domain))
            {
                return;
            }
            (*orders, *domain) = current();
        } else {
            self.batches.push(current());
        }
        self.delta.changed.insert(index);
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
        self.admitted.begin(revision, continuous, scoped.menus.len());
        scoped.filter_inputs(check, admit, |index, menu| {
            self.admitted.publish(index, menu);
        });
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
        let mut publish = |revision, continuous, batches: &[&super::super::Menu]| {
            state.begin(revision, continuous, batches.len());
            for (i, batch) in batches.iter().enumerate() {
                state.publish(i, batch);
            }
            let d = &state.delta;
            (d.parent, d.len, d.changed.iter().copied().collect::<Vec<_>>())
        };
        assert_eq!(publish(1, false, &[full, empty]), (None, 2, vec![0, 1]));
        assert_eq!(publish(2, true, &[full, empty]), (Some(1), 2, vec![]));
        assert_eq!(publish(3, true, &[empty, full]), (Some(2), 2, vec![0, 1]));
        assert_eq!(publish(4, true, &[empty]), (Some(3), 1, vec![]));
        assert_eq!(publish(5, true, &[full]), (Some(4), 1, vec![0]));
        assert_eq!(publish(7, true, &[full]), (None, 1, vec![0]));
        assert_eq!(publish(8, false, &[full]), (None, 1, vec![0]));
        let mut revised = one_take(10).0.menus.remove(0);
        revised.alternatives = full.alternatives.clone();
        assert_eq!(publish(9, true, &[&revised]), (Some(8), 1, vec![0]));
    }
}
