//! Reverse incidence for the decision snapshot. The vectors remain dense for
//! consumers. Removing a row moves at most one survivor and fixes its indices.
use super::{
    egraph::{WallAuthority, Work},
    egraph::{
        Allowed, ClaimKey, ClauseId, CoordSpan, JointFactor, LoweredClaim, LoweredJointRelation,
        LoweredReading,
    },
    live::SystemOne,
    semgen::{claim_semgen, factor_digest, semgen_key_hash, wall_digest},
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    hash::{DefaultHasher, Hasher},
    sync::Arc,
};
use view::encoding::Encoded;

type Rows<K> = BTreeMap<K, BTreeSet<usize>>;

fn select<T: Clone, K: Ord>(index: &Rows<K>, rows: &[T], keys: &BTreeSet<K>) -> Vec<T> {
    let slots: BTreeSet<_> = keys
        .iter()
        .filter_map(|key| index.get(key))
        .flatten()
        .copied()
        .collect();
    slots.into_iter().map(|slot| rows[slot].clone()).collect()
}

fn remove<K: Ord, V: Ord>(map: &mut BTreeMap<K, BTreeSet<V>>, key: &K, value: &V) {
    if let Some(set) = map.get_mut(key) {
        set.remove(value);
        if set.is_empty() {
            map.remove(key);
        }
    }
}

fn row_hash<T: Encoded>(row: &T, buf: &mut Vec<u8>) -> u64 {
    buf.clear();
    row.encode(buf);
    let mut hasher = DefaultHasher::new();
    hasher.write(buf);
    hasher.finish()
}

fn patch<T: PartialEq + Encoded, K: Ord>(
    index: &mut Rows<K>,
    rows: &mut Vec<T>,
    keys: &BTreeSet<K>,
    mut incoming: Vec<T>,
    owners: impl Fn(&T) -> Vec<K>,
    mut count: impl FnMut(&T, bool),
    work: &mut Work,
) {
    let mut gone: BTreeSet<_> = keys
        .iter()
        .flat_map(|k| index.get(k).into_iter().flatten().copied())
        .collect();
    // One affected component may contain many identical surviving rows.
    // Keep those slots and their incidence lists. Match at most one old
    // row per occurrence, preserving multiplicity as well as every field.
    let before = gone.len();
    if !gone.is_empty() && !incoming.is_empty() {
        let mut buf = Vec::new();
        let mut by_hash: HashMap<u64, Vec<usize>> = HashMap::with_capacity(gone.len());
        for &slot in &gone {
            let hash = row_hash(&rows[slot], &mut buf);
            by_hash.entry(hash).or_default().push(slot);
        }
        incoming.retain(|row| {
            let hash = row_hash(row, &mut buf);
            if let Some(slots) = by_hash.get_mut(&hash) {
                if let Some(pos) = slots.iter().position(|&slot| rows[slot] == *row) {
                    let slot = slots.remove(pos);
                    gone.remove(&slot);
                    return false;
                }
            }
            true
        });
    }
    let reused = before - gone.len();
    work.visited += before + incoming.len();
    work.reused += reused;
    work.unchanged += reused;
    work.invalidated += gone.len();
    work.recomputed += incoming.len();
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

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Owner {
    Declaration(ClauseId),
    Claim(view::Key),
    Listing(view::Key),
    Authority(String),
}

fn listing_key(claim: &ClaimKey) -> view::Key {
    (
        claim.registry.as_bytes().to_vec(),
        claim.code.as_bytes().to_vec(),
    )
}

fn factor_owners(factor: &JointFactor) -> Vec<Owner> {
    // A declared combination is replaced only by its declaring clause.
    // Its legs still participate in pricing incidence.
    let mut owners = Vec::new();
    if let Some(id) = &factor.declared_by {
        owners.push(Owner::Declaration(id.clone()));
        owners.extend(
            factor
                .claims
                .iter()
                .map(|claim| Owner::Listing(listing_key(claim))),
        );
    } else {
        owners.extend(
            factor
                .claims
                .iter()
                .map(|claim| Owner::Claim(listing_key(claim))),
        );
    }
    for authority in &factor.authorities {
        if let WallAuthority::Inferred { kind, .. } = authority {
            owners.push(Owner::Authority(kind.clone()));
        }
    }
    owners
}

pub(super) struct Patch {
    pub scope: BTreeSet<ClauseId>,
    pub replacement: LoweredJointRelation,
    pub counts: BTreeMap<String, (u64, u64)>,
}

impl Work {
    fn reweight(&mut self, moved: bool) {
        self.visited += 1;
        self.invalidated += usize::from(moved);
        self.recomputed += usize::from(moved);
        self.reused += usize::from(!moved);
        self.unchanged += usize::from(!moved);
    }
}

fn refresh(authority: &mut WallAuthority, counts: &BTreeMap<String, (u64, u64)>) -> bool {
    let WallAuthority::Inferred {
        kind,
        pairs,
        disagreements,
        ..
    } = authority
    else {
        return false;
    };
    let Some(&current) = counts.get(kind) else {
        return false;
    };
    if current == (*pairs, *disagreements) {
        return false;
    }
    (*pairs, *disagreements) = current;
    true
}

#[derive(Default, Clone, Debug, PartialEq, Eq)]
pub struct Totals {
    pub competing: usize,
    pub factor_rows: usize,
    pub credal_factor_rows: usize,
    pub unlowered: BTreeMap<String, usize>,
}

pub(super) fn adjust(total: &mut usize, amount: usize, add: bool) {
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
    pub lowered_claims: usize,
    relation: Arc<LoweredJointRelation>,
    claims: Arc<Rows<Owner>>,
    factors: Arc<Rows<Owner>>,
    credal_factors: Arc<Rows<Owner>>,
}

fn incident<'a>(
    index: &'a Rows<Owner>,
    rows: &'a [JointFactor],
    key: &view::Key,
) -> impl Iterator<Item = &'a JointFactor> {
    static EMPTY: BTreeSet<usize> = BTreeSet::new();
    let direct = match index.get(&Owner::Claim(key.clone())) {
        Some(slots) => slots,
        None => &EMPTY,
    };
    let declared = match index.get(&Owner::Listing(key.clone())) {
        Some(slots) => slots,
        None => &EMPTY,
    };
    direct.union(declared).map(|&slot| &rows[slot])
}

impl Delta {
    /// Zero-copy view of this delta at the same revision with empty `changed_claims`, for
    /// consumers invoking incremental passes on a non-semantic cut.
    pub fn unchanged(&self) -> Self {
        Self {
            parent: Some(self.revision),
            revision: self.revision,
            changed_claims: BTreeSet::new(),
            lowered_claims: self.lowered_claims,
            relation: Arc::clone(&self.relation),
            claims: Arc::clone(&self.claims),
            factors: Arc::clone(&self.factors),
            credal_factors: Arc::clone(&self.credal_factors),
        }
    }

    /// Every incident factor in the same order as a full valuation.
    pub fn factors(&self, key: &view::Key) -> impl Iterator<Item = &JointFactor> {
        incident(&self.factors, &self.relation.factors, key).chain(incident(
            &self.credal_factors,
            &self.relation.credal_factors,
            key,
        ))
    }

    /// Current candidates for any market identity, including when only the
    /// market moved. The row index and its immutable relation share a revision.
    pub fn readings(&self, key: &view::Key) -> impl Iterator<Item = &LoweredClaim> {
        self.claims
            .get(&Owner::Listing(key.clone()))
            .into_iter()
            .flatten()
            .map(|&slot| &self.relation.claims[slot])
    }
}

/// A single writer publishes immutable cuts to concurrent readers.
#[derive(Default)]
pub struct Publication {
    producer: Option<Production>,
    rows: Work,
    // Receipt coverage advances even when semantic identity does not.
    through: u64,
    totals: Totals,
    delta: Arc<Delta>,
    clauses: Arc<BTreeMap<ClaimKey, ClauseId>>,
    walls: Arc<Rows<ClauseId>>,
    credal_walls: Arc<Rows<ClauseId>>,
    programs: Arc<Rows<ClauseId>>,
    unlowered: Arc<Rows<String>>,
    classes: Arc<BTreeMap<String, BTreeSet<CoordSpan>>>,
}

struct Production {
    receipts: usize,
    declarations: Work,
    documents: Work,
    coverage: [usize; 6],
    missing: Arc<BTreeSet<[u8;32]>>,
    constructions: Work,
    text_keys: Work,
    mentions: Work,
    clauses: Work,
    factors: Work,
}

impl Production {
    fn at(one: &SystemOne) -> Self {
        Self {
            receipts: one.receipts,
            declarations: one.declarations,
            documents: one.documents.work,
            missing: one.documents.missing.clone(),
            coverage: [one.documents.bound.len(), one.documents.missing.len(), one.documents.abstained, one.documents.proposed, one.documents.spans, one.documents.windows],
            constructions: one.construction_search,
            text_keys: one.text_keys,
            mentions: one.observed.mention_work,
            clauses: one.graph().clause_work,
            factors: one.graph().factor_work.get(),
        }
    }
}

impl Publication {
    /// Cumulative work through the last successful publication. Difference
    /// consecutive samples on the same writer for the work between cuts.
    /// A wire subscriber reports its own projection only. Diagnostics never
    /// enter evidence, the decision census, or the publication digest.
    pub fn profile(&self) -> serde_json::Value {
        let producer = self.producer.as_ref().map(|p| serde_json::json!({
            "receipts": p.receipts,
            "declarations": p.declarations.report(),
            "document_bindings": p.documents.report(),
            "sources": {
                "verified":p.coverage[0], "missing":p.coverage[1], "abstained":p.coverage[2],
                "proposals":p.coverage[3], "spans":p.coverage[4], "additional_window_candidates":p.coverage[5],
                "missing_digests":p.missing.iter().map(crate::safetensors::hex).collect::<Vec<_>>(),
            },
            "construction_rebuilds": p.constructions.report(),
            "text_keys": p.text_keys.report(),
            "token_mentions": p.mentions.report(),
            "clauses": p.clauses.report(),
            "factor_rows": p.factors.report(),
        }));
        serde_json::json!({ "producer": producer, "projection_rows": self.rows.report() })
    }

    pub fn start(one: &mut SystemOne) -> Result<Self, String> {
        let mut publication = Self::attach(0, 0, one.lowered()?)?;
        publication.producer = Some(Production::at(one));
        one.track_changes();
        Ok(publication)
    }

    /// Install a complete Factors snapshot at its verified source prefix.
    /// The last factor edit can precede coverage by many unrelated receipts.
    pub fn attach(through: u64, revision: u64, initial: LoweredJointRelation) -> Result<Self, String> {
        if revision > through {
            return Err("semantic revision beyond its source prefix".into());
        }
        let mut publication = Self { through, ..Self::default() };
        let delta = Arc::make_mut(&mut publication.delta);
        delta.revision = revision;
        delta.lowered_claims = initial.claims.len();
        publication.replace(&BTreeSet::new(), initial);
        Ok(publication)
    }

    pub fn through(&self) -> u64 {
        self.through
    }

    /// Apply a verified FactorsSince reply. Reject discontinuities before
    /// moving either the indexes or the subscriber cursor.
    pub fn advance(
        &mut self,
        from: u64,
        to: u64,
        revision: u64,
        removed: &BTreeSet<ClauseId>,
        replaced: LoweredJointRelation,
    ) -> Result<(), String> {
        if from != self.through || to < from {
            return Err(format!("semantic cursor {} cannot accept {from}..{to}", self.through));
        }
        if removed.is_empty() {
            if revision != self.delta.revision {
                return Err("semantic revision without a factor edit".into());
            }
        } else if revision <= from || revision > to {
            return Err("factor edit outside its source interval".into());
        }
        self.check_scope(removed, &replaced)?;
        if !removed.is_empty() {
            self.begin_revision(revision, replaced.claims.len());
            self.replace(removed, replaced);
        }
        self.through = to;
        Ok(())
    }

    // Mirror the ownership keys used by replace. An out-of-scope insertion
    // would retain the old row beside its successor.
    fn check_scope(&self, scope: &BTreeSet<ClauseId>, rows: &LoweredJointRelation) -> Result<(), String> {
        let mut claims = BTreeSet::new();
        let mut edges = BTreeSet::new();
        for row in &rows.claims {
            claims.insert(&row.claim);
            if !scope.contains(&row.clause)
                || self.clauses.get(&row.claim).is_some_and(|old| !scope.contains(old))
                || !edges.insert((&row.claim, &row.clause, &row.edge))
            {
                return Err("conflicting semantic claim or incomplete withdrawal".into());
            }
        }
        for factor in rows.factors.iter().chain(&rows.credal_factors) {
            let owned = match &factor.declared_by {
                Some(clause) => scope.contains(clause),
                None => factor.claims.iter().any(|key| claims.contains(key)),
            };
            if !owned {
                return Err("factor outside semantic replacement".into());
            }
        }
        let layers: BTreeSet<_> = scope.iter().map(|c| &c.layer).collect();
        if rows.walls.iter().chain(&rows.credal_walls).any(|wall| !scope.contains(&wall.clause))
            || rows.normative_programs.iter().any(|(id, _, _)| !scope.contains(id))
            || rows.unlowered.iter().any(|(span, _)| !layers.contains(&span.layer))
            || rows.coordinate_classes.values().any(|members| {
                !members.iter().any(|span| layers.contains(&span.layer))
            })
        {
            return Err("clause evidence outside semantic replacement".into());
        }
        Ok(())
    }

    fn begin_revision(&mut self, revision: u64, lowered_claims: usize) {
        let delta = Arc::make_mut(&mut self.delta);
        delta.parent = Some(delta.revision);
        delta.revision = revision;
        delta.changed_claims.clear();
        delta.lowered_claims = lowered_claims;
    }

    pub fn delta(&self) -> &Arc<Delta> {
        &self.delta
    }

    pub fn totals(&self) -> &Totals {
        &self.totals
    }

    pub fn snapshot(&self) -> &Arc<LoweredJointRelation> {
        &self.delta.relation
    }

    /// Share this publication's immutable relation and row indexes at `(through, revision)` with
    /// zero deep cloning of `LoweredJointRelation` or incidence maps. Later edits copy-on-write.
    pub fn share_at(&self, through: u64, revision: u64) -> Result<Self, String> {
        if revision > through {
            return Err("semantic revision beyond its source prefix".into());
        }
        let delta = Arc::new(Delta {
            parent: None,
            revision,
            changed_claims: BTreeSet::new(),
            lowered_claims: self.delta.relation.claims.len(),
            relation: Arc::clone(&self.delta.relation),
            claims: Arc::clone(&self.delta.claims),
            factors: Arc::clone(&self.delta.factors),
            credal_factors: Arc::clone(&self.delta.credal_factors),
        });
        Ok(Self {
            producer: None,
            rows: Work::default(),
            through,
            totals: self.totals.clone(),
            delta,
            clauses: Arc::clone(&self.clauses),
            walls: Arc::clone(&self.walls),
            credal_walls: Arc::clone(&self.credal_walls),
            programs: Arc::clone(&self.programs),
            unlowered: Arc::clone(&self.unlowered),
            classes: Arc::clone(&self.classes),
        })
    }

    /// Share this publication's immutable relation and row indexes as an incremental successor
    /// to `parent` at `(through, revision)` carrying `changed_claims` and `lowered_claims`,
    /// avoiding any deep clone of `LoweredJointRelation` or incidence maps even while concurrent
    /// workers hold `parent`.
    pub fn share_rebased(
        &self,
        through: u64,
        parent: u64,
        revision: u64,
        changed_claims: BTreeSet<ClaimKey>,
        lowered_claims: usize,
    ) -> Result<Self, String> {
        if revision > through {
            return Err("semantic revision beyond its source prefix".into());
        }
        let delta = Arc::new(Delta {
            parent: Some(parent),
            revision,
            changed_claims,
            lowered_claims,
            relation: Arc::clone(&self.delta.relation),
            claims: Arc::clone(&self.delta.claims),
            factors: Arc::clone(&self.delta.factors),
            credal_factors: Arc::clone(&self.delta.credal_factors),
        });
        Ok(Self {
            producer: None,
            rows: Work::default(),
            through,
            totals: self.totals.clone(),
            delta,
            clauses: Arc::clone(&self.clauses),
            walls: Arc::clone(&self.walls),
            credal_walls: Arc::clone(&self.credal_walls),
            programs: Arc::clone(&self.programs),
            unlowered: Arc::clone(&self.unlowered),
            classes: Arc::clone(&self.classes),
        })
    }

    /// Collect every claim touched by `scope` (directly via its clauses or via factors owned by
    /// those clauses/claims) into `out` without cloning the relation, returning how many claim
    /// rows belong directly to `scope`.
    pub fn claims_for_scope(&self, scope: &BTreeSet<ClauseId>, out: &mut BTreeSet<ClaimKey>) -> usize {
        if scope.is_empty() {
            return 0;
        }
        let kept = self.snapshot();
        let mut owners: BTreeSet<Owner> = scope.iter().cloned().map(Owner::Declaration).collect();
        let mut claim_slots = BTreeSet::new();
        for clause in scope {
            for &slot in self
                .delta
                .claims
                .get(&Owner::Declaration(clause.clone()))
                .into_iter()
                .flatten()
            {
                if claim_slots.insert(slot) {
                    let claim = &kept.claims[slot].claim;
                    out.insert(claim.clone());
                    owners.insert(Owner::Claim(listing_key(claim)));
                }
            }
        }
        for owner in &owners {
            for &slot in self.delta.factors.get(owner).into_iter().flatten() {
                out.extend(kept.factors[slot].claims.iter().cloned());
            }
            for &slot in self.delta.credal_factors.get(owner).into_iter().flatten() {
                out.extend(kept.credal_factors[slot].claims.iter().cloned());
            }
        }
        claim_slots.len()
    }

    /// Compute `(key_hash, state_digest)` for one claim strictly from the reverse incidence
    /// indexes in `O(degree(claim))`, producing bit-identical results to `semgen_for_claims`.
    pub fn semgen_for_claim(&self, claim: &ClaimKey) -> Option<(u64, u64)> {
        let kept = self.snapshot();
        let key = listing_key(claim);
        let row = self
            .delta
            .claims
            .get(&Owner::Listing(key.clone()))?
            .iter()
            .rev()
            .map(|&slot| &kept.claims[slot])
            .find(|row| &row.claim == claim)?;
        let mut scratch = Vec::new();
        let mut factor_digests = Vec::new();
        for factor in incident(&self.delta.factors, &kept.factors, &key) {
            if factor.claims.contains(claim) {
                factor_digests.push(factor_digest(false, factor, &mut scratch));
            }
        }
        for factor in incident(&self.delta.credal_factors, &kept.credal_factors, &key) {
            if factor.claims.contains(claim) {
                factor_digests.push(factor_digest(true, factor, &mut scratch));
            }
        }
        let mut wall_digests = Vec::new();
        for &slot in self.walls.get(&row.clause).into_iter().flatten() {
            wall_digests.push(wall_digest(false, &kept.walls[slot], &mut scratch));
        }
        for &slot in self.credal_walls.get(&row.clause).into_iter().flatten() {
            wall_digests.push(wall_digest(true, &kept.credal_walls[slot], &mut scratch));
        }
        Some(claim_semgen(
            row,
            &mut factor_digests,
            &mut wall_digests,
            &mut scratch,
        ))
    }

    /// Compute incremental `(upserts, removals)` `SemGen` digest updates strictly over `claims` in
    /// `O(|claims| * degree)`.
    pub fn semgens_for_changed(
        &self,
        claims: &BTreeSet<ClaimKey>,
    ) -> (Vec<(u64, u64)>, Vec<u64>) {
        let mut upserts = Vec::new();
        let mut removals = Vec::new();
        for claim in claims {
            match self.semgen_for_claim(claim) {
                Some(pair) => upserts.push(pair),
                None => removals.push(semgen_key_hash(&claim.registry, &claim.code)),
            }
        }
        (upserts, removals)
    }

    /// Project a closed component directly from the publication. A joint row
    /// can be indexed by several members and must be emitted exactly once.
    pub fn project(&self, scope: &BTreeSet<ClauseId>) -> LoweredJointRelation {
        let kept = self.snapshot();
        let mut owners: BTreeSet<_> = scope.iter().cloned().map(Owner::Declaration).collect();
        let claims = select(&self.delta.claims, &kept.claims, &owners);
        owners.extend(
            claims
                .iter()
                .map(|claim| Owner::Claim(listing_key(&claim.claim))),
        );
        let layers: BTreeSet<String> = scope.iter().map(|clause| String::from(&clause.layer)).collect();
        let roots: BTreeSet<_> = layers
            .iter()
            .filter_map(|layer| self.classes.get(layer))
            .flatten()
            .collect();
        let coordinate_classes = roots
            .into_iter()
            .map(|root| (root.clone(), kept.coordinate_classes[root].clone()))
            .collect();
        LoweredJointRelation {
            coordinate_classes,
            claims,
            factors: select(&self.delta.factors, &kept.factors, &owners),
            credal_factors: select(&self.delta.credal_factors, &kept.credal_factors, &owners),
            walls: select(&self.walls, &kept.walls, scope),
            credal_walls: select(&self.credal_walls, &kept.credal_walls, scope),
            normative_programs: select(&self.programs, &kept.normative_programs, scope),
            unlowered: select(&self.unlowered, &kept.unlowered, &layers),
        }
    }

    pub fn update(&mut self, one: &mut SystemOne) -> Result<BTreeSet<ClauseId>, String> {
        let parent = self.delta.revision;
        let revision = parent.checked_add(1).ok_or("semantic revision overflow")?;
        let Patch {
            mut scope,
            replacement,
            counts,
        } = one.take_publication(&self.delta)?;
        if !scope.is_empty()
            || counts.keys().any(|kind| {
                let owner = Owner::Authority(kind.clone());
                self.delta.claims.contains_key(&owner)
                    || self.delta.factors.contains_key(&owner)
                    || self.delta.credal_factors.contains_key(&owner)
            })
        {
            self.begin_revision(revision, replacement.claims.len());
            if !scope.is_empty() {
                self.replace(&scope, replacement);
            }
            if !counts.is_empty() {
                self.reweight(&mut scope, &counts);
            }
        }
        self.producer = Some(Production::at(one));
        Ok(scope)
    }

    fn reweight(&mut self, scope: &mut BTreeSet<ClauseId>, counts: &BTreeMap<String, (u64, u64)>) {
        let delta = Arc::make_mut(&mut self.delta);
        let kept = Arc::make_mut(&mut delta.relation);
        let changed = &mut delta.changed_claims;
        for kind in counts.keys() {
            let key = Owner::Authority(kind.clone());
            for &slot in delta.claims.get(&key).into_iter().flatten() {
                let claim = &mut kept.claims[slot];
                let moved = claim
                    .basis
                    .as_mut()
                    .is_some_and(|basis| refresh(basis, counts));
                self.rows.reweight(moved);
                if moved {
                    scope.insert(claim.clause.clone());
                    changed.insert(claim.claim.clone());
                }
            }
            for (index, rows) in [
                (&delta.factors, &mut kept.factors),
                (&delta.credal_factors, &mut kept.credal_factors),
            ] {
                for &slot in index.get(&key).into_iter().flatten() {
                    let factor = &mut rows[slot];
                    let mut moved = false;
                    for authority in &mut factor.authorities {
                        moved |= refresh(authority, counts);
                    }
                    self.rows.reweight(moved);
                    if moved {
                        changed.extend(factor.claims.iter().cloned());
                        scope.extend(factor.declared_by.iter().cloned());
                        scope.extend(
                            factor
                                .claims
                                .iter()
                                .filter_map(|claim| self.clauses.get(claim).cloned()),
                        );
                    }
                }
            }
        }
    }

    fn replace(&mut self, scope: &BTreeSet<ClauseId>, incoming: LoweredJointRelation) {
        let delta = Arc::make_mut(&mut self.delta);
        let kept = Arc::make_mut(&mut delta.relation);
        let claims_index = Arc::make_mut(&mut delta.claims);
        let factors_index = Arc::make_mut(&mut delta.factors);
        let credal_factors_index = Arc::make_mut(&mut delta.credal_factors);
        let clauses_map = Arc::make_mut(&mut self.clauses);
        let walls_index = Arc::make_mut(&mut self.walls);
        let credal_walls_index = Arc::make_mut(&mut self.credal_walls);
        let programs_index = Arc::make_mut(&mut self.programs);
        let unlowered_index = Arc::make_mut(&mut self.unlowered);
        let classes_map = Arc::make_mut(&mut self.classes);
        let changed = &mut delta.changed_claims;
        let mut owners: BTreeSet<_> = scope.iter().cloned().map(Owner::Declaration).collect();
        for clause in scope {
            for slot in claims_index
                .get(&Owner::Declaration(clause.clone()))
                .into_iter()
                .flatten()
            {
                owners.insert(Owner::Claim(listing_key(&kept.claims[*slot].claim)));
            }
        }
        owners.extend(
            incoming
                .claims
                .iter()
                .map(|c| Owner::Claim(listing_key(&c.claim))),
        );
        patch(
            claims_index,
            &mut kept.claims,
            &owners,
            incoming.claims,
            |claim| {
                let mut keys = vec![
                    Owner::Declaration(claim.clause.clone()),
                    Owner::Listing(listing_key(&claim.claim)),
                ];
                if let Some(WallAuthority::Inferred { kind, .. }) = &claim.basis {
                    keys.push(Owner::Authority(kind.clone()));
                }
                keys
            },
            |claim, add| {
                if add {
                    clauses_map.insert(claim.claim.clone(), claim.clause.clone());
                } else {
                    clauses_map.remove(&claim.claim);
                }
                changed.insert(claim.claim.clone());
                if matches!(claim.reading, LoweredReading::Competing { .. }) {
                    adjust(&mut self.totals.competing, 1, add);
                }
            },
            &mut self.rows,
        );
        // Removing one reading can leave another for the same claim in
        // its original slot, with no insertion to refresh this lookup.
        for key in changed.iter() {
            if !clauses_map.contains_key(key) {
                if let Some(slot) = claims_index.get(&Owner::Listing(listing_key(key))).and_then(|slots| slots.iter().find(|slot| &kept.claims[**slot].claim == key)) {
                    clauses_map.insert(key.clone(), kept.claims[*slot].clause.clone());
                }
            }
        }
        patch(
            factors_index,
            &mut kept.factors,
            &owners,
            incoming.factors,
            factor_owners,
            |factor, add| {
                changed.extend(factor.claims.iter().cloned());
                count_rows(&mut self.totals.factor_rows, factor, add);
            },
            &mut self.rows,
        );
        patch(
            credal_factors_index,
            &mut kept.credal_factors,
            &owners,
            incoming.credal_factors,
            factor_owners,
            |factor, add| {
                changed.extend(factor.claims.iter().cloned());
                count_rows(&mut self.totals.credal_factor_rows, factor, add);
            },
            &mut self.rows,
        );
        patch(
            walls_index,
            &mut kept.walls,
            scope,
            incoming.walls,
            |w| vec![w.clause.clone()],
            |w, _| {
                for &slot in claims_index
                    .get(&Owner::Declaration(w.clause.clone()))
                    .into_iter()
                    .flatten()
                {
                    changed.insert(kept.claims[slot].claim.clone());
                }
            },
            &mut self.rows,
        );
        patch(
            credal_walls_index,
            &mut kept.credal_walls,
            scope,
            incoming.credal_walls,
            |w| vec![w.clause.clone()],
            |w, _| {
                for &slot in claims_index
                    .get(&Owner::Declaration(w.clause.clone()))
                    .into_iter()
                    .flatten()
                {
                    changed.insert(kept.claims[slot].claim.clone());
                }
            },
            &mut self.rows,
        );
        patch(
            programs_index,
            &mut kept.normative_programs,
            scope,
            incoming.normative_programs,
            |(id, _, _)| vec![id.clone()],
            |_, _| {},
            &mut self.rows,
        );
        let layers = scope.iter().map(|c| String::from(&c.layer)).collect();
        patch(
            unlowered_index,
            &mut kept.unlowered,
            &layers,
            incoming.unlowered,
            |(span, _)| vec![String::from(&span.layer)],
            |(_, why), add| {
                let key = format!("{why:?}");
                let count = self.totals.unlowered.entry(key.clone()).or_default();
                adjust(count, 1, add);
                if *count == 0 {
                    self.totals.unlowered.remove(&key);
                }
            },
            &mut self.rows,
        );
        for layer in layers {
            for root in classes_map.remove(&layer).into_iter().flatten() {
                if let Some(members) = kept.coordinate_classes.remove(&root) {
                    for member in members {
                        remove(classes_map, &String::from(&member.layer), &root);
                    }
                }
            }
        }
        for (root, members) in incoming.coordinate_classes {
            for member in &members {
                classes_map
                    .entry(String::from(&member.layer))
                    .or_default()
                    .insert(root.clone());
            }
            kept.coordinate_classes.insert(root, members);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn patch_preserves_multiplicity_and_runs_linearly_on_large_single_owner_scopes() {
        let mut index: Rows<u32> = BTreeMap::new();
        let mut rows: Vec<u64> = Vec::new();
        let mut work = Work::default();
        // Seed 2,000 rows under one shared owner, including duplicate values (0 repeated twice).
        let mut initial: Vec<u64> = vec![0, 0];
        initial.extend(1..1_999u64);
        let keys = BTreeSet::from([1u32]);
        patch(&mut index, &mut rows, &keys, initial, |_| vec![1], |_, _| {}, &mut work);
        assert_eq!(rows.len(), 2_000);

        // Replace with: one surviving duplicate (0 once, so the second 0 is removed),
        // 1,000 surviving unique values, and 2,000 brand-new values under the same owner.
        let mut incoming: Vec<u64> = vec![0];
        incoming.extend(1..1_001u64);
        incoming.extend(10_000..12_000u64);
        let mut added = 0usize;
        let mut removed = 0usize;
        let mut work = Work::default();
        patch(
            &mut index,
            &mut rows,
            &keys,
            incoming,
            |_| vec![1],
            |_, add| {
                if add {
                    added += 1;
                } else {
                    removed += 1;
                }
            },
            &mut work,
        );
        assert_eq!(work.reused, 1_001, "exact 1 surviving duplicate + 1,000 unique rows reused");
        assert_eq!(removed, 999, "1 duplicate + 998 dropped rows removed");
        assert_eq!(added, 2_000, "2,000 brand-new rows inserted");
        assert_eq!(rows.len(), 3_001);
        assert_eq!(rows.iter().filter(|&&v| v == 0).count(), 1, "multiplicity must drop from 2 to 1");
        assert_eq!(index[&1].len(), 3_001);
    }

    #[test]
    fn share_at_and_share_rebased_avoid_cloning_and_copy_on_write_on_advance() {
        let layer = crate::semantic::egraph::Layer::new("pub-share-layer");
        let clause = ClauseId::new(layer.clone(), crate::semantic::graph::ByteSpan::new(0, 4).unwrap()).unwrap();
        let obs = CoordSpan::new(layer, crate::semantic::graph::ByteSpan::new(0, 4).unwrap()).unwrap();
        let claim_key = ClaimKey { registry: "kalshi/market".into(), code: "SHARE-1".into() };
        let prog = crate::formula::Program::new(crate::formula::Graph {
            requirements: Vec::new(),
            flows: Vec::new(),
        });
        let initial = LoweredJointRelation {
            claims: vec![LoweredClaim {
                claim: claim_key.clone(),
                clause: clause.clone(),
                edge: "e".into(),
                construction: None,
                basis: None,
                observation: obs,
                fixed: crate::formula::Bindings::new(),
                slots: 0,
                programs: vec![prog.clone()],
                reading: LoweredReading::Collapsed { program: prog },
                observation_term: None,
                depends: crate::semantic::depends::Depends::default(),
            }],
            ..LoweredJointRelation::default()
        };
        let base = Publication::attach(10, 10, initial).unwrap();
        let mut shared = base.share_at(20, 20).unwrap();
        assert!(Arc::ptr_eq(base.snapshot(), shared.snapshot()));
        assert!(Arc::ptr_eq(&base.delta().claims, &shared.delta().claims));
        assert!(Arc::ptr_eq(&base.delta().factors, &shared.delta().factors));
        assert!(Arc::ptr_eq(&base.delta().credal_factors, &shared.delta().credal_factors));
        assert_eq!(shared.delta().parent, None);
        assert_eq!(shared.delta().revision, 20);
        assert_eq!(shared.delta().lowered_claims, 1);

        let mut scope = BTreeSet::new();
        scope.insert(clause.clone());
        let mut touched = BTreeSet::new();
        let counted = base.claims_for_scope(&scope, &mut touched);
        assert_eq!(counted, 1);
        assert!(touched.contains(&claim_key));
        let rebased = base.share_rebased(21, 20, 21, touched, counted).unwrap();
        assert!(Arc::ptr_eq(base.snapshot(), rebased.snapshot()));
        assert_eq!(rebased.delta().parent, Some(20));
        assert_eq!(rebased.delta().revision, 21);
        assert_eq!(rebased.delta().lowered_claims, 1);

        // Mutating `shared` via `advance` copy-on-writes cleanly without mutating `base`.
        shared
            .advance(20, 22, 22, &scope, LoweredJointRelation::default())
            .unwrap();
        assert!(shared.snapshot().claims.is_empty());
        assert_eq!(base.snapshot().claims.len(), 1);
        assert!(!Arc::ptr_eq(base.snapshot(), shared.snapshot()));
    }
}
