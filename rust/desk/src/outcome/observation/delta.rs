//! Replacement incidence for dense forecast vectors. A shifted row changes
//! every participant's index even when its probability interval is identical.
use super::{
    plans::{Changes, Revision},
    ConditionalLaw, CredalLaw, Fixings, Forecast, Refusal,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, Mutex},
};
use view::{Key, QuoteGuard};

type Claim = (String, Key);
type Incidence = BTreeMap<Claim, ForecastOutput>;
type Dependencies = BTreeMap<Claim, Vec<QuoteGuard>>;

#[derive(Clone, Default, PartialEq, Eq)]
pub struct ForecastOutput {
    /// Complete current membership. Replace the old vectors, including
    /// when one of the new vectors is empty.
    pub laws: Vec<usize>,
    pub conditional: Vec<usize>,
    pub dependencies_changed: bool,
    pub regions_changed: bool,
}

pub struct ForecastDelta {
    pub parent: Option<u64>,
    pub revision: u64,
    pub changed: Incidence,
    pub withdrawn: BTreeSet<Claim>,
    incidence: Arc<Incidence>,
}

impl ForecastDelta {
    /// Full reset after a skipped publication. Flags denote present inputs.
    pub fn incidence(&self) -> &BTreeMap<Claim, ForecastOutput> {
        &self.incidence
    }
}

impl Forecast {
    pub fn incidence(&self) -> &BTreeMap<Claim, ForecastOutput> {
        self.delta.incidence()
    }
}

#[derive(Default, Clone)]
pub(super) struct Publisher(Arc<Mutex<Previous>>);

#[derive(Default)]
struct Previous {
    inputs: Option<Revision>,
    revision: u64,
    incidence: Arc<Incidence>,
    laws: Vec<CredalLaw>,
    branches: Vec<ConditionalLaw>,
    guards: Dependencies,
    regions: Fixings,
}

fn same_world(left: &CredalLaw, right: &CredalLaw) -> bool {
    let CredalLaw::World { at, lower, upper } = left else {
        return false;
    };
    matches!(right, CredalLaw::World { at: a, lower: l, upper: u }
        if at == a && lower == l && upper == u)
}

fn same_branch(left: &ConditionalLaw, right: &ConditionalLaw) -> bool {
    left.valid_until_ns == right.valid_until_ns
        && left.claims == right.claims
        && left.guards == right.guards
        && left.credal.laws.len() == right.credal.laws.len()
        && left
            .credal
            .laws
            .iter()
            .zip(&right.credal.laws)
            .all(|(l, r)| same_world(l, r))
}

// Retain a single exact copy per row. Compare each joint row once,
// independent of the number of incident claims.
fn replace<T: Clone>(old: &mut Vec<T>, new: &[T], same: fn(&T, &T) -> bool) -> Vec<bool> {
    old.truncate(new.len());
    new.iter()
        .enumerate()
        .map(|(i, item)| {
            match old.get_mut(i) {
                Some(prior) if same(prior, item) => return false,
                Some(prior) => prior.clone_from(item),
                None => old.push(item.clone()),
            }
            true
        })
        .collect()
}

fn incidence(
    laws: &[CredalLaw],
    branches: &[ConditionalLaw],
    guards: &Dependencies,
    regions: &Fixings,
) -> Result<Incidence, Refusal> {
    let mut rows = Incidence::new();
    for (i, law) in laws.iter().enumerate() {
        let CredalLaw::World { at, .. } = law else {
            return Err("observation: non-settlement law in forecast");
        };
        if at.is_empty() {
            return Err("observation: empty settlement event");
        }
        for (origin, listing, _) in at {
            let indices = &mut rows
                .entry((origin.clone(), listing.clone()))
                .or_default()
                .laws;
            if indices.last() != Some(&i) {
                indices.push(i);
            }
        }
    }
    for (i, branch) in branches.iter().enumerate() {
        // Include every withdrawal even where the triggered bound is vacuous.
        for claim in &branch.claims {
            let indices = &mut rows.entry(claim.clone()).or_default().conditional;
            if indices.last() != Some(&i) {
                indices.push(i);
            }
        }
    }
    for claim in guards.keys() {
        rows.entry(claim.clone()).or_default().dependencies_changed = true;
    }
    for claim in regions.keys() {
        rows.entry(claim.clone()).or_default().regions_changed = true;
    }
    Ok(rows)
}

impl Publisher {
    pub(super) fn publish(
        &self,
        inputs: Option<&Changes<'_>>,
        laws: &[CredalLaw],
        branches: &[ConditionalLaw],
        guards: &Dependencies,
        regions: &Fixings,
    ) -> Result<ForecastDelta, Refusal> {
        let incidence = Arc::new(incidence(laws, branches, guards, regions)?);
        let mut prior = self
            .0
            .lock()
            .map_err(|_| "observation publication interrupted")?;
        let revision = prior
            .revision
            .checked_add(1)
            .ok_or("forecast revision overflow")?;
        let parent = match (inputs, prior.inputs) {
            (Some(next), Some(last)) if next.follows(last) => Some(prior.revision),
            _ => None,
        };
        let prices = replace(&mut prior.laws, laws, same_world);
        let triggers = replace(&mut prior.branches, branches, same_branch);
        let mut changed = Incidence::new();
        let mut withdrawn = BTreeSet::new();
        if parent.is_some() {
            withdrawn.extend(
                prior
                    .incidence
                    .keys()
                    .filter(|k| !incidence.contains_key(*k))
                    .cloned(),
            );
        }
        for (claim, row) in incidence.iter() {
            let Some(old) = parent.and_then(|_| prior.incidence.get(claim)) else {
                changed.insert(claim.clone(), row.clone());
                continue;
            };
            let dependencies_changed = prior.guards.get(claim) != guards.get(claim);
            let regions_changed = prior.regions.get(claim) != regions.get(claim);
            if dependencies_changed
                || regions_changed
                || old != row
                || row.laws.iter().any(|&i| prices[i])
                || row.conditional.iter().any(|&i| triggers[i])
            {
                changed.insert(
                    claim.clone(),
                    ForecastOutput {
                        dependencies_changed,
                        regions_changed,
                        ..row.clone()
                    },
                );
            }
        }
        if prior.guards != *guards {
            prior.guards.clone_from(guards);
        }
        if prior.regions != *regions {
            prior.regions.clone_from(regions);
        }
        prior.inputs = inputs.map(|c| c.current);
        prior.revision = revision;
        prior.incidence = incidence.clone();
        Ok(ForecastDelta {
            parent,
            revision,
            changed,
            withdrawn,
            incidence,
        })
    }
}
