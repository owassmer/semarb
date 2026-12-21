//! In-memory calibrated joint order evidence ledger (`Ledger`, `Bound`, `Snapshot`, `Citation`).
//!
//! Feeds `DirectZStar` and `AsyncDirectZStar` over ONE canonical [`view::Folded`] with zero
//! spool-file tailers, zero single-leg compatibility shims, and one unified arbitrary-arity
//! (`K >= 1`) authorization and calibration path.
use crate::outcome::{
    credal::{CredalSet, OrderRef},
    forecast::{
        calibration::{Calibration, Design, MultiStratum, Stratum},
        Digest, Disputes, Issue, Publication,
    },
};
use exact::name::{Agreement, Scoped};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use tape::blob::BlobStore;

type Id = (Digest, u64);

fn reason(e: impl std::fmt::Display) -> String {
    format!("joint order evidence: {e}")
}

#[derive(Serialize)]
struct DirectCommitment<'a> {
    tape: Digest,
    previous: Option<Digest>,
    design: Option<Digest>,
    through: u64,
    end: u64,
    source: Digest,
    records: &'a [Publication],
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Citation {
    pub head: Digest,
    pub through: u64,
    pub end: u64,
    pub questions: u64,
    pub outcomes: u64,
    pub censored: u64,
    pub withdrawals: u64,
}

/// One calibrated single- or multi-leg joint order bound active on ONE canonical [`view::Folded`].
pub struct Bound {
    pub orders: Vec<OrderRef>,
    pub constraints: CredalSet,
    pub until: u64,
    issued: u64,
    receipt: u64,
    books: Vec<u64>,
    strata: MultiStratum,
    support: Arc<BTreeSet<view::Key>>,
    ordinal: u64,
    model_weights: Digest,
    leg_ids: Vec<Id>,
}

#[derive(Clone, Default)]
pub struct Snapshot {
    pub citation: Option<Citation>,
    active: Arc<[Arc<Bound>]>,
    trained_through: Option<u64>,
}

impl Snapshot {
    /// Return all currently active, non-disputed, unfixed, all-leg book-matched, time-valid
    /// bounds directly against ONE canonical [`view::Folded`] at exclusive `cut`.
    pub fn active_bounds(
        &self,
        folded: &view::Folded,
        cut: u64,
        now_ns: u64,
        disputes: &Disputes,
    ) -> Vec<Arc<Bound>> {
        filter_active_bounds(
            self.trained_through,
            self.active.iter(),
            folded,
            cut,
            now_ns,
            disputes,
        )
    }
}

fn filter_active_bounds<'a>(
    trained_through: Option<u64>,
    bounds: impl Iterator<Item = &'a Arc<Bound>>,
    folded: &view::Folded,
    cut: u64,
    now_ns: u64,
    disputes: &Disputes,
) -> Vec<Arc<Bound>> {
    if trained_through.is_some_and(|trained| disputes.affects(trained)) {
        return Vec::new();
    }
    let mut ready = Vec::new();
    for bound in bounds {
        if disputes.disputed(&bound.support)
            || bound.receipt >= cut
            || now_ns < bound.issued
            || now_ns >= bound.until
        {
            continue;
        }
        let all_fresh = bound.orders.iter().zip(&bound.books).all(|(order_ref, &book)| {
            let listing = Agreement::of(Scoped::of(
                &order_ref.listing.0,
                &order_ref.listing.1,
            ));
            if folded.view.payout_fix(&listing).is_some() {
                return false;
            }
            match folded.market.book(&order_ref.origin, &listing) {
                Some(b) => b.cut == book,
                None => folded
                    .market
                    .top(&order_ref.origin, &listing)
                    .is_some_and(|t| t.cut == book),
            }
        });
        if !all_fresh {
            continue;
        }
        ready.push(Arc::clone(bound));
    }
    ready
}

type Target = Vec<(String, view::Key, bool, bool, bool, String, String)>;

struct Question {
    issued: u64,
    at: u64,
    fill: Option<(Digest, bool)>,
    resolved: bool,
}

struct Notice {
    ordinal: u64,
    ids: BTreeSet<Id>,
}

/// Parse a canonical `--zstar-design` JSON array (`[Design, ...]`), refusing empty arrays.
pub fn parse_designs(bytes: &[u8]) -> Result<Vec<Design>, String> {
    let list: Vec<Design> = serde_json::from_slice(bytes).map_err(reason)?;
    if list.is_empty() {
        return Err("empty order transport design list".into());
    }
    Ok(list)
}

fn validate_designs(tape: Digest, blobs: &BlobStore, list: &[Design]) -> Result<(), String> {
    if list.is_empty() {
        return Err("empty order transport design list".into());
    }
    let mut seen_ranks = BTreeSet::new();
    let mut seen_scopes = BTreeSet::new();
    for design in list {
        design.validate(tape)?;
        if !seen_ranks.insert(design.risk_rank) {
            return Err("duplicate risk_rank across authorized transport designs".into());
        }
        if !seen_scopes.insert((
            design.origin.clone(),
            design.basis,
            design.route_rtt,
            design.horizon_ns,
        )) {
            return Err("overlapping (origin, basis, horizon) transport designs".into());
        }
        let proof = blobs
            .get_verified(&design.evidence_sha256)
            .map_err(reason)?;
        if proof.is_empty() {
            return Err("empty intervention stability evidence".into());
        }
    }
    Ok(())
}

/// In-memory causal calibration and active-bound ledger over ONE canonical [`view::Folded`].
pub struct Ledger {
    tape: Digest,
    designs: Option<(Digest, Vec<Design>)>,
    calibration: Calibration,
    citation: Option<Citation>,
    active: BTreeMap<Id, Arc<Bound>>,
    leg_to_bound: BTreeMap<Id, Id>,
    latest: BTreeMap<Target, Id>,
    issued: BTreeMap<Id, Question>,
    resolved: BTreeMap<Digest, Notice>,
    withdrawn: BTreeSet<Digest>,
    invalid_models: BTreeSet<Digest>,
    dependents: BTreeMap<MultiStratum, BTreeSet<(u64, Id)>>,
}

impl Ledger {
    pub fn in_memory(tape: Digest) -> Self {
        Self {
            tape,
            designs: None,
            calibration: Calibration::default(),
            citation: None,
            active: BTreeMap::new(),
            leg_to_bound: BTreeMap::new(),
            latest: BTreeMap::new(),
            issued: BTreeMap::new(),
            resolved: BTreeMap::new(),
            withdrawn: BTreeSet::new(),
            invalid_models: BTreeSet::new(),
            dependents: BTreeMap::new(),
        }
    }

    pub fn authorize_designs(
        &mut self,
        blobs: &BlobStore,
        list: Vec<Design>,
    ) -> Result<Digest, String> {
        validate_designs(self.tape, blobs, &list)?;
        let bytes = serde_json::to_vec(&list).map_err(reason)?;
        let id: Digest = Sha256::digest(&bytes).into();
        self.designs = Some((id, list));
        Ok(id)
    }

    /// Apply one step's emitted `Publication` rows directly in memory while enforcing exact
    /// causal, calibration, and dispute invariants.
    pub fn apply_direct(
        &mut self,
        through: u64,
        records: Vec<Publication>,
    ) -> Result<(), String> {
        if records.is_empty() {
            return Ok(());
        }
        if records.iter().any(|r| r.evidence() >= through)
            || self.citation.is_some_and(|c| c.through > through)
        {
            return Err("unlinked or foreign joint evidence history".into());
        }
        let count = u64::try_from(records.len()).map_err(|_| "direct batch overflow")?;
        let end = match self.citation {
            Some(c) => c
                .end
                .checked_add(count)
                .ok_or("direct batch counter overflow")?,
            None => count,
        };
        let payload = serde_json::to_vec(&records).map_err(reason)?;
        let source: Digest = Sha256::digest(&payload).into();
        let commitment = DirectCommitment {
            tape: self.tape,
            previous: self.citation.map(|c| c.head),
            design: self.designs.as_ref().map(|d| d.0),
            through,
            end,
            source,
            records: &records,
        };
        let head: Digest = Sha256::digest(serde_json::to_vec(&commitment).map_err(reason)?).into();
        self.record(head, through, end, records)
    }

    pub fn citation(&self) -> Option<Citation> {
        self.citation
    }

    /// Every issued trial not yet closed by an `Outcome` or `Censored` notice (used on
    /// post-crash `Record::Began` recovery to conservatively censor dangling prior-run trials
    /// so `Calibration` strata never deadlock with a stuck `pending` slot).
    pub(crate) fn unresolved_ids(&self) -> Vec<Id> {
        self.issued
            .iter()
            .filter(|(_, q)| !q.resolved)
            .map(|(&id, _)| id)
            .collect()
    }

    fn trained_through(&self) -> Option<u64> {
        self.designs.as_ref().and_then(|(_, list)| {
            list.iter()
                .filter(|plan| plan.model.tape == self.tape)
                .map(|plan| plan.model.trained_through)
                .max()
        })
    }

    /// Return all currently active, non-disputed, unfixed, all-leg book-matched, time-valid
    /// bounds directly against ONE canonical [`view::Folded`] at exclusive `cut`.
    pub fn active_bounds(
        &self,
        folded: &view::Folded,
        cut: u64,
        now_ns: u64,
        disputes: &Disputes,
    ) -> Vec<Arc<Bound>> {
        filter_active_bounds(
            self.trained_through(),
            self.active.values(),
            folded,
            cut,
            now_ns,
            disputes,
        )
    }

    /// Whether `subject` matches at least one authorized `Design` scope (returns `true` in
    /// shadow mode when no transport designs are configured so all horizons are scored).
    pub fn allows_subject(&self, subject: &crate::outcome::forecast::Subject) -> bool {
        match &self.designs {
            Some((_, list)) => list.iter().any(|d| d.matches_subject(subject)),
            None => true,
        }
    }

    fn designs_for(&self, issue: &Issue) -> Option<Vec<Design>> {
        let (_, list) = self.designs.as_ref()?;
        if issue.orders.is_empty() {
            return None;
        }
        let mut matched = Vec::with_capacity(issue.orders.len());
        for subject in &issue.orders {
            let plan = list.iter().find(|d| d.covers(issue, subject))?;
            matched.push(plan.clone());
        }
        Some(matched)
    }

    fn record(
        &mut self,
        head: Digest,
        through: u64,
        end: u64,
        records: Vec<Publication>,
    ) -> Result<(), String> {
        let mut citation = match self.citation {
            Some(c) => c,
            None => Citation {
                head,
                through,
                end,
                questions: 0,
                outcomes: 0,
                censored: 0,
                withdrawals: 0,
            },
        };
        citation.head = head;
        citation.through = through;
        citation.end = end;
        for row in records {
            let ordinal =
                citation.questions + citation.outcomes + citation.censored + citation.withdrawals;
            match &row {
                Publication::Issue(issue) => {
                    if self.invalid_models.contains(&issue.model.weights_sha256) {
                        return Err("reissued a withdrawn joint model".into());
                    }
                    let same_tape = issue.model.tape == self.tape;
                    let cross_tape_causal = !same_tape
                        && issue
                            .model
                            .max_maturity_wall_ns
                            .zip(issue.wall_ns)
                            .is_some_and(|(max_wall, wall)| wall > max_wall);
                    if (!same_tape && !cross_tape_causal) || issue.chain == [0; 32] {
                        return Err("joint read belongs to another recording".into());
                    }
                    let designs = self.designs_for(issue);
                    let plan_refs: Vec<&Design> = designs
                        .as_ref()
                        .into_iter()
                        .flat_map(|v| v.iter())
                        .collect();
                    let read = self.calibration.issue(&plan_refs, issue)?;
                    citation.questions += 1;
                    for order in &issue.orders {
                        if order.book > issue.evidence
                            || self
                                .issued
                                .insert(
                                    (order.action_id, order.horizon_ns),
                                    Question {
                                        issued: issue.evidence,
                                        at: issue.evidence,
                                        fill: None,
                                        resolved: false,
                                    },
                                )
                                .is_some()
                        {
                            return Err("duplicate order read or future depth".into());
                        }
                    }
                    let Some(designs) = designs else {
                        continue;
                    };
                    let Some(max_age_ns) = designs.iter().map(|d| d.max_age_ns).min() else {
                        continue;
                    };
                    let first = &issue.orders[0];
                    let id = (first.action_id, first.horizon_ns);
                    let target: Target = issue
                        .orders
                        .iter()
                        .map(|s| {
                            (
                                s.origin.clone(),
                                s.listing.clone(),
                                s.buy,
                                s.immediate,
                                s.post_only,
                                s.limit.clone(),
                                s.quantity.clone(),
                            )
                        })
                        .collect();
                    if let Some(&prior) = self.latest.get(&target) {
                        if self.issued[&prior].issued > issue.evidence {
                            continue;
                        }
                        self.remove(prior);
                    }
                    self.latest.insert(target, id);
                    let constraints =
                        CredalSet::from_reads(std::slice::from_ref(&read), issue.evidence)?;
                    if !constraints.laws.is_empty() {
                        let strata: MultiStratum =
                            issue.orders.iter().map(Stratum::from).collect();
                        let support = self.calibration.support(&strata)?;
                        let leg_ids: Vec<Id> = issue
                            .orders
                            .iter()
                            .map(|s| (s.action_id, s.horizon_ns))
                            .collect();
                        for &leg_id in &leg_ids {
                            self.leg_to_bound.insert(leg_id, id);
                        }
                        self.dependents
                            .entry(strata.clone())
                            .or_default()
                            .insert((ordinal, id));
                        self.active.insert(
                            id,
                            Arc::new(Bound {
                                support,
                                strata,
                                ordinal,
                                orders: read.orders,
                                constraints,
                                issued: issue.monotonic_ns,
                                receipt: issue.evidence,
                                books: issue.orders.iter().map(|s| s.book).collect(),
                                until: issue
                                    .monotonic_ns
                                    .checked_add(max_age_ns)
                                    .ok_or("forecast validity overflow")?,
                                model_weights: issue.model.weights_sha256,
                                leg_ids,
                            }),
                        );
                    }
                }
                Publication::Outcome {
                    action,
                    horizon_ns,
                    settlement,
                    fill,
                    whole,
                    ..
                } => {
                    if self.withdrawn.contains(settlement) {
                        return Err("reused withdrawn settlement identity".into());
                    }
                    let id = (*action, *horizon_ns);
                    self.finish(id, row.evidence(), Some((*fill, *whole)))?;
                    self.resolved
                        .entry(*settlement)
                        .or_insert_with(|| Notice {
                            ordinal,
                            ids: BTreeSet::new(),
                        })
                        .ids
                        .insert(id);
                    self.calibration.observe(&row)?;
                    citation.outcomes += 1;
                }
                Publication::Censored {
                    action, horizon_ns, ..
                } => {
                    self.finish((*action, *horizon_ns), row.evidence(), None)?;
                    self.calibration.observe(&row)?;
                    citation.censored += 1;
                }
                Publication::Invalidate {
                    evidence,
                    model,
                    first,
                    claim,
                } => {
                    if model.tape != self.tape
                        || model.weights_sha256 == [0; 32]
                        || *first > model.trained_through
                        || model.trained_through >= *evidence
                        || claim.0.is_empty()
                        || claim.1.is_empty()
                        || !self.invalid_models.insert(model.weights_sha256)
                    {
                        return Err("invalid or repeated model withdrawal".into());
                    }
                    if let Some((_, list)) = &self.designs {
                        let mut matched = false;
                        for design in list {
                            if design.model.weights_sha256 == model.weights_sha256 {
                                if &design.model != model {
                                    return Err(
                                        "withdrawn model differs from the calibrated lineage"
                                            .into(),
                                    );
                                }
                                matched = true;
                            }
                        }
                        if matched {
                            let drop_ids: Vec<Id> = self
                                .active
                                .iter()
                                .filter(|(_, b)| b.model_weights == model.weights_sha256)
                                .map(|(&id, _)| id)
                                .collect();
                            for id in drop_ids {
                                self.remove(id);
                            }
                            self.latest.retain(|_, id| self.active.contains_key(id));
                        }
                    }
                    citation.withdrawals += 1;
                }
                Publication::Retract { settlement, .. } => {
                    let notice = self
                        .resolved
                        .remove(settlement)
                        .ok_or("withdrawal without an issued determination")?;
                    self.withdrawn.insert(*settlement);
                    for id in notice.ids {
                        let state = self.issued.get_mut(&id).ok_or("withdrawal without issue")?;
                        if row.evidence() < state.at || !state.resolved {
                            return Err("withdrawal predates its award".into());
                        }
                        state.at = row.evidence();
                        state.resolved = false;
                    }
                    // The bound was frozen at issue. Retain independent
                    // cohorts and reads issued before this determination.
                    for key in self.calibration.affected(settlement) {
                        if let Some(index) = self.dependents.get_mut(&key) {
                            for (_, id) in index.split_off(&(notice.ordinal, ([0; 32], 0))) {
                                if let Some(bound) = self.active.remove(&id) {
                                    for leg_id in &bound.leg_ids {
                                        self.leg_to_bound.remove(leg_id);
                                    }
                                }
                            }
                        }
                    }
                    self.calibration.observe(&row)?;
                    citation.withdrawals += 1;
                }
            }
        }
        self.citation = Some(citation);
        Ok(())
    }

    fn finish(&mut self, id: Id, at: u64, fill: Option<(Digest, bool)>) -> Result<(), String> {
        let state = self
            .issued
            .get_mut(&id)
            .ok_or("joint result without issue")?;
        if at <= state.issued
            || at < state.at
            || state.resolved
            || state.fill.is_some() && state.fill != fill
        {
            return Err("joint result disagrees with the original trial or fill".into());
        }
        state.at = at;
        state.resolved = true;
        state.fill = fill;
        self.remove(id);
        Ok(())
    }

    fn remove(&mut self, id: Id) {
        let bound_id = match self.leg_to_bound.get(&id) {
            Some(&parent) => parent,
            None => id,
        };
        if let Some(bound) = self.active.remove(&bound_id) {
            for leg_id in &bound.leg_ids {
                self.leg_to_bound.remove(leg_id);
            }
            if let Some(index) = self.dependents.get_mut(&bound.strata) {
                index.remove(&(bound.ordinal, bound_id));
            }
        }
    }

    pub fn snapshot(&self) -> Snapshot {
        Snapshot {
            citation: self.citation,
            active: self.active.values().cloned().collect(),
            trained_through: self.trained_through(),
        }
    }
}

#[cfg(test)]
mod tests;
