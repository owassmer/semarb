//! Reverse incidence for the decision snapshot. The vectors remain dense for
//! consumers. Removing a row moves at most one survivor and fixes its indices.
use super::{
    egraph::{
        Allowed, ClaimKey, ClauseId, CoordSpan, JointFactor, LoweredJointRelation, LoweredReading,
    },
    live::SystemOne,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

type Rows<K> = BTreeMap<K, BTreeSet<usize>>;

fn remove<K: Ord, V: Ord>(map: &mut BTreeMap<K, BTreeSet<V>>, key: &K, value: &V) {
    if let Some(set) = map.get_mut(key) {
        set.remove(value);
        if set.is_empty() {
            map.remove(key);
        }
    }
}

fn patch<T, K: Ord>(
    index: &mut Rows<K>,
    rows: &mut Vec<T>,
    keys: &BTreeSet<K>,
    incoming: Vec<T>,
    owners: impl Fn(&T) -> Vec<K>,
    mut count: impl FnMut(&T, bool),
) {
    let gone: BTreeSet<_> = keys
        .iter()
        .flat_map(|k| index.get(k).into_iter().flatten().copied())
        .collect();
    for slot in gone.into_iter().rev() {
        let old = rows.swap_remove(slot);
        count(&old, false);
        for key in owners(&old) {
            remove(index, &key, &slot);
        }
        if let Some(moved) = rows.get(slot) {
            for key in owners(moved) {
                remove(index, &key, &rows.len());
                index.entry(key).or_default().insert(slot);
            }
        }
    }
    for row in incoming {
        count(&row, true);
        for key in owners(&row) {
            index.entry(key).or_default().insert(rows.len());
        }
        rows.push(row);
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Owner {
    Declaration(ClauseId),
    Claim(ClaimKey),
}

fn factor_owners(factor: &JointFactor) -> Vec<Owner> {
    match &factor.declared_by {
        Some(id) => vec![Owner::Declaration(id.clone())],
        None => factor.claims.iter().cloned().map(Owner::Claim).collect(),
    }
}

#[derive(Default, Clone)]
pub struct Totals {
    pub competing: usize,
    pub factor_rows: usize,
    pub credal_factor_rows: usize,
    pub unlowered: BTreeMap<String, usize>,
}

fn adjust(total: &mut usize, amount: usize, add: bool) {
    if add {
        *total += amount;
    } else {
        *total -= amount;
    }
}

fn count_rows(total: &mut usize, factor: &JointFactor, add: bool) {
    if let Allowed::Rows(rows) = &factor.allowed {
        adjust(total, rows.len(), add);
    }
}

/// The most recent semantic revision. An unchanged revision reuses the
/// snapshot. Consumers that skipped the parent refresh from the full relation.
#[derive(Default, Clone)]
pub struct Delta {
    pub parent: Option<u64>,
    pub revision: u64,
    pub changed_claims: BTreeSet<ClaimKey>,
}

/// A single writer publishes immutable cuts to concurrent readers.
#[derive(Default)]
pub struct Publication {
    relation: Arc<LoweredJointRelation>,
    totals: Totals,
    delta: Arc<Delta>,
    claims: Rows<ClauseId>,
    factors: Rows<Owner>,
    credal_factors: Rows<Owner>,
    walls: Rows<ClauseId>,
    credal_walls: Rows<ClauseId>,
    programs: Rows<ClauseId>,
    unlowered: Rows<String>,
    classes: BTreeMap<String, BTreeSet<CoordSpan>>,
}

impl Publication {
    pub fn start(one: &mut SystemOne) -> Result<Self, String> {
        let mut publication = Self::default();
        publication.replace(&BTreeSet::new(), one.lowered()?);
        one.track_changes();
        Ok(publication)
    }

    pub fn delta(&self) -> &Arc<Delta> {
        &self.delta
    }

    pub fn totals(&self) -> &Totals {
        &self.totals
    }

    pub fn snapshot(&self) -> &Arc<LoweredJointRelation> {
        &self.relation
    }

    pub fn update(&mut self, one: &mut SystemOne) -> Result<BTreeSet<ClauseId>, String> {
        let parent = self.delta.revision;
        let revision = parent.checked_add(1).ok_or("semantic revision overflow")?;
        let (scope, changed) = one.take_changed()?;
        if !scope.is_empty() {
            self.delta = Arc::new(Delta {
                parent: Some(parent),
                revision,
                changed_claims: BTreeSet::new(),
            });
            self.replace(&scope, changed);
        }
        Ok(scope)
    }

    fn replace(&mut self, scope: &BTreeSet<ClauseId>, incoming: LoweredJointRelation) {
        let kept = Arc::make_mut(&mut self.relation);
        let changed = &mut Arc::make_mut(&mut self.delta).changed_claims;
        let mut owners: BTreeSet<_> = scope.iter().cloned().map(Owner::Declaration).collect();
        for clause in scope {
            for slot in self.claims.get(clause).into_iter().flatten() {
                owners.insert(Owner::Claim(kept.claims[*slot].claim.clone()));
            }
        }
        owners.extend(
            incoming
                .claims
                .iter()
                .map(|c| Owner::Claim(c.claim.clone())),
        );
        patch(
            &mut self.claims,
            &mut kept.claims,
            scope,
            incoming.claims,
            |c| vec![c.clause.clone()],
            |claim, add| {
                changed.insert(claim.claim.clone());
                if matches!(claim.reading, LoweredReading::Competing { .. }) {
                    adjust(&mut self.totals.competing, 1, add);
                }
            },
        );
        patch(
            &mut self.factors,
            &mut kept.factors,
            &owners,
            incoming.factors,
            factor_owners,
            |factor, add| {
                changed.extend(factor.claims.iter().cloned());
                count_rows(&mut self.totals.factor_rows, factor, add);
            },
        );
        patch(
            &mut self.credal_factors,
            &mut kept.credal_factors,
            &owners,
            incoming.credal_factors,
            factor_owners,
            |factor, add| {
                changed.extend(factor.claims.iter().cloned());
                count_rows(&mut self.totals.credal_factor_rows, factor, add);
            },
        );
        patch(
            &mut self.walls,
            &mut kept.walls,
            scope,
            incoming.walls,
            |w| vec![w.clause.clone()],
            |_, _| {},
        );
        patch(
            &mut self.credal_walls,
            &mut kept.credal_walls,
            scope,
            incoming.credal_walls,
            |w| vec![w.clause.clone()],
            |_, _| {},
        );
        patch(
            &mut self.programs,
            &mut kept.normative_programs,
            scope,
            incoming.normative_programs,
            |(id, _, _)| vec![id.clone()],
            |_, _| {},
        );
        let layers = scope.iter().map(|c| c.layer.clone()).collect();
        patch(
            &mut self.unlowered,
            &mut kept.unlowered,
            &layers,
            incoming.unlowered,
            |(span, _)| vec![span.layer.clone()],
            |(_, why), add| {
                let key = format!("{why:?}");
                let count = self.totals.unlowered.entry(key.clone()).or_default();
                adjust(count, 1, add);
                if *count == 0 {
                    self.totals.unlowered.remove(&key);
                }
            },
        );
        for layer in layers {
            for root in self.classes.remove(&layer).into_iter().flatten() {
                if let Some(members) = kept.coordinate_classes.remove(&root) {
                    for member in members {
                        remove(&mut self.classes, &member.layer, &root);
                    }
                }
            }
        }
        for (root, members) in incoming.coordinate_classes {
            for member in &members {
                self.classes
                    .entry(member.layer.clone())
                    .or_default()
                    .insert(root.clone());
            }
            kept.coordinate_classes.insert(root, members);
        }
    }
}
