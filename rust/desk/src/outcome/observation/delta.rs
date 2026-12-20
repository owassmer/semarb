//! Stable membership in ordered forecast segments. Conditional exercise
//! retains a contiguous slice for the policy compiler.
use super::{ConditionalLaw, CredalLaw, Fixings, Forecast, Refusal};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use view::{Key, QuoteGuard};

type Claim = (String, Key);
type Incidence = BTreeMap<Claim, ForecastOutput>;
type Dependencies = BTreeMap<Claim, Vec<QuoteGuard>>;

#[derive(Clone, Default, PartialEq, Eq)]
pub struct ForecastOutput {
    /// Complete current membership. Replace the old vectors, including
    /// when one of the new vectors is empty.
    pub laws: BTreeMap<SegmentId, Vec<usize>>,
    pub conditional: Vec<usize>,
    pub dependencies_changed: bool,
    pub regions_changed: bool,
}

pub struct ForecastDelta {
    deadlines: (Option<u64>, Option<u64>),
    pub replacements: BTreeMap<SegmentId, Arc<[CredalLaw]>>,
    pub removed: BTreeSet<SegmentId>,
    segments: Arc<Segments>,
    law_count: usize,
    pub parent: Option<u64>,
    pub revision: u64,
    pub changed: Incidence,
    pub withdrawn: BTreeSet<Claim>,
    incidence: Arc<Incidence>,
    guards: Arc<Dependencies>,
}

impl ForecastDelta {
    /// Earliest monotonic guard withdrawal and UTC price change, both
    /// in nanoseconds. The owning cut must be reissued at either boundary.
    pub fn next_deadline(&self) -> (Option<u64>, Option<u64>) {
        self.deadlines
    }

    pub fn law_count(&self) -> usize {
        self.law_count
    }

    pub fn segments(&self) -> &BTreeMap<SegmentId, Arc<[CredalLaw]>> {
        &self.segments
    }

    /// Full reset after a skipped publication. Flags denote present inputs.
    pub fn incidence(&self) -> &BTreeMap<Claim, ForecastOutput> {
        &self.incidence
    }

    pub fn guards(&self) -> &BTreeMap<Claim, Vec<QuoteGuard>> {
        &self.guards
    }

    /// Publisher streams referenced by `claim`'s forecast guards or joint/trigger segments.
    pub(crate) fn streams_for(&self, claim: &Claim) -> Vec<(Key, Key)> {
        let mut out = Vec::new();
        if let Some(guards) = self.guards.get(claim) {
            for guard in guards {
                if let view::GuardSource::Stream { party, quantity } = &guard.source {
                    out.push((view::scoped_key(party.id()), view::scoped_key(quantity.id())));
                }
            }
        }
        if let Some(output) = self.incidence.get(claim) {
            for seg in output.laws.keys() {
                let series = match seg {
                    SegmentId::Joint(series, _) | SegmentId::Triggers(series) => series,
                    SegmentId::Marginal(_) | SegmentId::Transport(_) | SegmentId::Projection(_) => {
                        continue
                    }
                };
                out.push((
                    series.publisher.clone(),
                    (series.publisher.1.clone(), series.id.clone()),
                ));
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }
}

impl Forecast {
    pub fn incidence(&self) -> &BTreeMap<Claim, ForecastOutput> {
        self.delta.incidence()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SegmentId {
    Marginal(Claim),
    Joint(super::Series, super::Program),
    Transport(Key),
    Projection(Claim),
    Triggers(super::Series),
}

type Segments = BTreeMap<SegmentId, Arc<[CredalLaw]>>;
type Counts = BTreeMap<String, u64>;

#[derive(Default)]
pub(super) struct Block {
    pub laws: Vec<CredalLaw>,
    pub branches: Vec<ConditionalLaw>,
    pub guards: Dependencies,
    pub regions: Fixings,
    pub engines: Counts,
    pub refusals: Counts,
}

impl Block {
    pub fn refuse(&mut self, reason: &str) {
        *self.refusals.entry(reason.to_owned()).or_default() += 1;
    }
}

#[derive(Default)]
struct Location {
    trigger: usize,
    rows: BTreeMap<Claim, LocalRows>,
    block: Block,
}

#[derive(Default)]
pub(super) struct Publisher {
    revision: u64,
    locations: BTreeMap<SegmentId, Location>,
    owners: BTreeMap<Claim, BTreeSet<SegmentId>>,
    incidence: Arc<Incidence>,
    segments: Arc<Segments>,
    law_count: usize,
    guards: Arc<Dependencies>,
    regions: Arc<Fixings>,
    engines: Counts,
    refusals: Counts,
    conditional: super::regions::Branches,
}

fn count(total: &mut Counts, counts: &Counts, add: bool) {
    for (why, n) in counts {
        if add {
            *total.entry(why.clone()).or_default() += n;
        } else {
            let value = total.get_mut(why).expect("published count");
            *value -= n;
            if *value == 0 {
                total.remove(why);
            }
        }
    }
}
pub(super) fn same_world(left: &CredalLaw, right: &CredalLaw) -> bool {
    match left {
        CredalLaw::World { at, lower, upper } => {
            matches!(
                right,
                CredalLaw::World { at: a, lower: l, upper: u }
                    if lower == l && upper == u && (Arc::ptr_eq(at, a) || at == a)
            )
        }
        CredalLaw::Rows {
            claims,
            rows,
            lower,
        } => {
            matches!(
                right,
                CredalLaw::Rows { claims: c, rows: r, lower: l }
                    if lower == l && claims == c && rows == r
            )
        }
        CredalLaw::Combination { .. }
        | CredalLaw::Event { .. }
        | CredalLaw::Contact { .. }
        | CredalLaw::ConditionalFill { .. }
        | CredalLaw::SequentialFill { .. }
        | CredalLaw::SequentialConditionalFill { .. }
        | CredalLaw::Accrual(_) => false,
    }
}

pub(super) fn same_branch(left: &ConditionalLaw, right: &ConditionalLaw) -> bool {
    left.valid_until_ns == right.valid_until_ns
        && (Arc::ptr_eq(&left.claims, &right.claims) || left.claims == right.claims)
        && (Arc::ptr_eq(&left.guards, &right.guards) || left.guards == right.guards)
        && (Arc::ptr_eq(&left.credal, &right.credal)
            || (left.credal.laws.len() == right.credal.laws.len()
                && left
                    .credal
                    .laws
                    .iter()
                    .zip(&right.credal.laws)
                    .all(|(l, r)| same_world(l, r))))
}

#[derive(Default)]
struct LocalRows {
    laws: Vec<usize>,
    conditional: Vec<usize>,
}

fn incidence(
    segment_id: &SegmentId,
    laws: &[CredalLaw],
    branches: &[ConditionalLaw],
    guards: &Dependencies,
    regions: &Fixings,
) -> Result<BTreeMap<Claim, LocalRows>, Refusal> {
    let mut rows = BTreeMap::<Claim, LocalRows>::new();
    for (i, law) in laws.iter().enumerate() {
        match law {
            CredalLaw::World { at, .. } => {
                if at.is_empty() {
                    return Err("observation: empty settlement event");
                }
                for (origin, listing, _) in at.iter() {
                    let indices = &mut rows
                        .entry((origin.clone(), listing.clone()))
                        .or_default()
                        .laws;
                    if indices.last() != Some(&i) {
                        indices.push(i);
                    }
                }
            }
            CredalLaw::Rows { claims, .. } => {
                if claims.is_empty() {
                    return Err("observation: empty settlement rows law");
                }
                let SegmentId::Marginal(claim) = segment_id else {
                    return Err("observation: non-marginal rows law in forecast");
                };
                if claims.as_slice() != std::slice::from_ref(&claim.1) {
                    return Err("observation: marginal rows law targets foreign claim");
                }
                let indices = &mut rows.entry(claim.clone()).or_default().laws;
                if indices.last() != Some(&i) {
                    indices.push(i);
                }
            }
            CredalLaw::Combination { .. }
            | CredalLaw::Event { .. }
            | CredalLaw::Contact { .. }
            | CredalLaw::ConditionalFill { .. }
            | CredalLaw::SequentialFill { .. }
            | CredalLaw::SequentialConditionalFill { .. }
            | CredalLaw::Accrual(_) => {
                return Err("observation: non-settlement law in forecast");
            }
        }
    }
    for (i, branch) in branches.iter().enumerate() {
        // Include every withdrawal even where the triggered bound is vacuous.
        for claim in branch.claims.iter() {
            let indices = &mut rows.entry(claim.clone()).or_default().conditional;
            if indices.last() != Some(&i) {
                indices.push(i);
            }
        }
    }
    for claim in guards.keys().chain(regions.keys()) {
        rows.entry(claim.clone()).or_default();
    }
    Ok(rows)
}

impl Publisher {
    pub fn reset(&mut self) {
        *self = Self {
            revision: self.revision,
            ..Self::default()
        };
    }

    pub fn block(&self, id: &SegmentId) -> Option<&Block> {
        self.locations.get(id).map(|loc| &loc.block)
    }

    pub fn laws(&self, id: &SegmentId) -> &[CredalLaw] {
        match self.segments.get(id) {
            Some(rows) => rows,
            None => &[],
        }
    }

    // A revision owns disjoint segments. Only cardinality changes can shift
    // subsequent dense indices. Stable segment clients never need the suffix.
    pub fn publish(
        &mut self,
        updates: BTreeMap<SegmentId, Option<Block>>,
        reset: bool,
        mut refusals: Counts,
        deadlines: (Option<u64>, Option<u64>),
    ) -> Result<Forecast, Refusal> {
        let parent = (!reset).then_some(self.revision);
        self.revision = self
            .revision
            .checked_add(1)
            .ok_or("forecast revision overflow")?;
        let mut affected = BTreeSet::new();
        let mut replacements = Segments::new();
        let mut removed = BTreeSet::new();
        let mut shift = None;
        let mut branch_edits = Vec::new();
        for (id, update) in updates {
            let old = self.locations.remove(&id);
            let mut loc = Location::default();
            if let Some(old) = &old {
                loc.trigger = old.trigger;
                count(&mut self.refusals, &old.block.refusals, false);
                count(&mut self.engines, &old.block.engines, false);
                for claim in old.rows.keys() {
                    let owners = self.owners.get_mut(claim).expect("published owner");
                    owners.remove(&id);
                    if owners.is_empty() {
                        self.owners.remove(claim);
                    }
                }
            }
            let existed = update.is_some();
            if old.is_none() && existed && matches!(id, SegmentId::Triggers(_)) {
                if let Some((_, prior)) = self.locations.range(..id.clone()).next_back() {
                    loc.trigger = prior.trigger + prior.block.branches.len();
                }
            }
            if let Some(block) = update {
                loc.block = block;
            }
            let old_laws = self.laws(&id);
            let old_branches = match &old {
                Some(prior) => prior.block.branches.as_slice(),
                None => &[],
            };
            let next = &loc.block;
            let old_len = old_laws.len();
            let moved = old_branches.len() != next.branches.len();
            if moved && shift.is_none() {
                shift = Some(id.clone());
            }
            let price_change = old_laws.len() != next.laws.len()
                || !old_laws
                    .iter()
                    .zip(&next.laws)
                    .all(|(a, b)| same_world(a, b));
            let branch_change = old_branches.len() != next.branches.len()
                || !old_branches
                    .iter()
                    .zip(&next.branches)
                    .all(|(a, b)| same_branch(a, b));
            if branch_change {
                let start = match &old {
                    Some(prior) => prior.trigger,
                    None => match self.locations.range(id.clone()..).next() {
                        Some((_, following)) => following.trigger,
                        None => self.conditional.len(),
                    },
                };
                branch_edits.push((start, old_branches.len(), next.branches.clone()));
            }
            let changed = price_change || branch_change;
            // A dependency edit does not reprice siblings in a joint segment.
            if !changed {
                if let Some(prior) = &old {
                    for claim in prior.block.guards.keys().chain(next.guards.keys()) {
                        if prior.block.guards.get(claim) != next.guards.get(claim) {
                            affected.insert(claim.clone());
                        }
                    }
                    for claim in prior.block.regions.keys().chain(next.regions.keys()) {
                        if prior.block.regions.get(claim) != next.regions.get(claim) {
                            affected.insert(claim.clone());
                        }
                    }
                } else {
                    affected.extend(next.guards.keys().chain(next.regions.keys()).cloned());
                }
            }
            if let Some(old) = old.filter(|_| changed || !existed) {
                affected.extend(old.rows.into_keys());
            }
            if existed {
                loc.rows = incidence(&id, &next.laws, &next.branches, &next.guards, &next.regions)?;
                count(&mut self.refusals, &next.refusals, true);
                count(&mut self.engines, &next.engines, true);
                for claim in loc.rows.keys() {
                    self.owners
                        .entry(claim.clone())
                        .or_default()
                        .insert(id.clone());
                    if changed {
                        affected.insert(claim.clone());
                    }
                }
            }
            if price_change {
                self.law_count = self.law_count - old_len + next.laws.len();
                if next.laws.is_empty() {
                    Arc::make_mut(&mut self.segments).remove(&id);
                    removed.insert(id.clone());
                } else {
                    let rows: Arc<[CredalLaw]> = std::mem::take(&mut loc.block.laws).into();
                    Arc::make_mut(&mut self.segments).insert(id.clone(), rows.clone());
                    replacements.insert(id.clone(), rows);
                }
            } else {
                loc.block.laws.clear();
            }
            if existed {
                self.locations.insert(id, loc);
            }
        }

        // All offsets refer to the parent. Apply edits back to front so
        // insertions and withdrawals never move a pending edit.
        for (start, len, rows) in branch_edits.into_iter().rev() {
            Arc::make_mut(&mut self.conditional.0).splice(start..start + len, rows);
        }
        if let Some(start) = shift {
            let mut trigger = match self.locations.range(..start.clone()).next_back() {
                Some((_, prior)) => prior.trigger + prior.block.branches.len(),
                None => 0,
            };
            for (_, loc) in self.locations.range_mut(start..) {
                if loc.trigger != trigger {
                    affected.extend(loc.rows.keys().cloned());
                    loc.trigger = trigger;
                }
                trigger += loc.block.branches.len();
            }
            debug_assert_eq!(self.conditional.len(), trigger);
        }
        let mut changed = Incidence::new();
        let mut withdrawn = BTreeSet::new();
        for claim in affected {
            let Some(owners) = self.owners.get(&claim) else {
                Arc::make_mut(&mut self.incidence).remove(&claim);
                Arc::make_mut(&mut self.guards).remove(&claim);
                Arc::make_mut(&mut self.regions).remove(&claim);
                withdrawn.insert(claim);
                continue;
            };
            let mut row = ForecastOutput::default();
            let mut guards = Vec::new();
            let mut regions = Vec::new();
            for id in owners {
                let loc = &self.locations[id];
                let local = &loc.rows[&claim];
                if !local.laws.is_empty() {
                    row.laws.insert(id.clone(), local.laws.clone());
                }
                row.conditional
                    .extend(local.conditional.iter().map(|i| i + loc.trigger));
                if let Some(inputs) = loc.block.guards.get(&claim) {
                    for input in inputs {
                        if !guards.contains(input) {
                            guards.push(input.clone());
                        }
                    }
                }
                if let Some(cells) = loc.block.regions.get(&claim) {
                    regions.extend_from_slice(cells);
                }
            }
            row.dependencies_changed = !guards.is_empty();
            row.regions_changed = !regions.is_empty();
            if self.incidence.get(&claim) != Some(&row) {
                Arc::make_mut(&mut self.incidence).insert(claim.clone(), row.clone());
            }
            row.dependencies_changed = replace_list(&mut self.guards, &claim, guards);
            row.regions_changed = replace_list(&mut self.regions, &claim, regions);
            changed.insert(claim, row);
        }
        count(&mut refusals, &self.refusals, true);
        let delta = ForecastDelta {
            deadlines,
            parent,
            revision: self.revision,
            changed,
            withdrawn,
            replacements,
            removed,
            incidence: self.incidence.clone(),
            guards: self.guards.clone(),
            segments: self.segments.clone(),
            law_count: self.law_count,
        };
        Ok(Forecast {
            delta,
            conditional: self.conditional.clone(),
            regions: self.regions.clone(),
            dependencies: self.guards.clone(),
            refusals,
            by_engine: self.engines.clone(),
        })
    }
}

fn replace_list<T: Clone + Eq>(
    map: &mut Arc<BTreeMap<Claim, Vec<T>>>,
    claim: &Claim,
    values: Vec<T>,
) -> bool {
    if map.get(claim).map(Vec::as_slice) == Some(&values) {
        return false;
    }
    if values.is_empty() {
        if !map.contains_key(claim) {
            return false;
        }
        Arc::make_mut(map).remove(claim);
    } else {
        Arc::make_mut(map).insert(claim.clone(), values);
    }
    true
}
