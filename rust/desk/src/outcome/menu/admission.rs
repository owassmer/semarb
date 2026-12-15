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
            for leg in &row.legs {
                if leg.quote.is_some() {
                    break;
                }
                let immediate = leg.mode.immediate();
                signature.push((
                    &leg.origin,
                    &leg.listing,
                    immediate,
                    !immediate && leg.side == Side::Buy,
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
