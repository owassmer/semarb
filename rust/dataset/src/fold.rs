//! Incremental & from-scratch fold engine over `tape::directory::Reader` and record slices
//! (`2026-12-07-dataset-fold.md` §§0, 2, 3, 6, 8).
//!
//! Enforces structurally inside the fold boundary:
//! - **Atomic transitions:** `step_record` validates `Live::admits`, evaluates the record through
//!   `EvidenceEvaluator`, and proposes posings BEFORE committing mutations to `live`, `cut`,
//!   `dataset`, `coverage`, `availability`, or `tracked_assertions` — a refused evaluation never
//!   consumes its tape ordinal!
//! - **Authenticated single-chain cuts:** `Dataset::step_authenticated_cut` guarantees one
//!   cryptographic digest chain; two distinct digests at the same ordinal are impossible.
//! - **Usability + permitted-information factoring INSIDE `Fold`:**
//!   - Imported writers' records remain unusable until covered by `jsonl/available` (never handed
//!     to `PosingRule` or `assess_posing` while unmarked!).
//!   - Barred records stay hidden until a permitted usable record establishes their `release_key`.
//!   - `PosingRule::propose_posings` receives ONLY a dense [`PermittedAssertionView`].
//! - **Full semantic re-encoding verification:** compares `support`, `censoring` kind,
//!   `authority_lineage`, and `temporal_order` across distinct physical custody digests.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use sha2::{Digest as _, Sha256};
use tape::directory::{self, Reader};
use tape::record::{Cut, Digest, Identity, Live, Record, RunId, Seq, What};

use crate::clock::{compare_instants, ClockBridge, Instant, TemporalOrder};
use crate::coverage::CoverageState;
use crate::evaluator::{
    EstablishedAssertion, EvidenceEvaluator, PermittedAssertion, PermittedAssertionView, PosingRule,
};
use crate::objects::{
    AnswerSupport, AnswerValue, Assessment, Censoring, Dataset, Finality, OpenPremise, PosingId,
};
use crate::permission::{AvailabilityTracker, InformationTerm, RecordClearance};
use crate::rat::ExactRat;
use crate::DatasetError;

/// Stored assertion together with its writer and permission clearance under the active term.
#[derive(Debug, Clone)]
struct TrackedAssertion {
    writer: RunId,
    writer_is_imported: bool,
    assertion: EstablishedAssertion,
    clearance: RecordClearance,
    /// Set once this assertion has been exposed to the permitted projection.
    first_exposed_cut: Option<Seq>,
}

/// Incremental fold state combining `tape::record::Live`, [`CoverageState`],
/// [`AvailabilityTracker`], usability- & permission-gated assertions, and the authenticated [`Dataset`].
pub struct Fold<'a, E: EvidenceEvaluator, P: PosingRule, C: Fn(&Record) -> RecordClearance> {
    evaluator: &'a E,
    posing_rule: &'a P,
    term: InformationTerm,
    classify: C,
    live: Live,
    cut: Cut,
    coverage: CoverageState,
    availability: AvailabilityTracker,
    tracked_assertions: Vec<TrackedAssertion>,
    /// Orthogonally indexed pending queues so `step_record` is O(1) amortized (zero full-history scan):
    /// - Imported assertions waiting on `jsonl/available` for their writer `RunId`.
    pending_imported_by_writer: BTreeMap<RunId, Vec<usize>>,
    /// - Assertions waiting on `available_at > current_cut.next`.
    pending_by_available_at: BTreeMap<Seq, Vec<usize>>,
    /// - Barred assertions waiting on `release_key`.
    pending_by_release_key: BTreeMap<String, Vec<usize>>,
    /// Incrementally maintained exposure-order permitted assertion cache (monotonic prefix-extending
    /// so later releases never retroactively shift earlier `projected_index` values!).
    permitted_cache: Vec<PermittedAssertion>,
    /// Running SHA-256 over `(term, permitted_cache)` for O(1) incremental digest computation.
    permitted_hasher: Sha256,
    permitted_digest: Digest,
    /// Start index in `permitted_cache` of entries that currently have `newly_visible_at_cut == true`.
    last_newly_visible_start: usize,
    /// Map `release_key -> releasing_cut_seq` established by permitted usable records.
    released_conditions: BTreeMap<String, Seq>,
    clock_bridges: Vec<ClockBridge>,
    next_posing_id: u64,
    dataset: Dataset,
}

/// Default unrestricted clearance classifier (permits every record once usable).
pub fn allow_all(_record: &Record) -> RecordClearance {
    RecordClearance::Permitted
}

fn init_permitted_hasher(term: &InformationTerm) -> (Sha256, Digest) {
    let mut hasher = Sha256::new();
    hasher.update(term.term_id.as_bytes());
    hasher.update([0u8]);
    hasher.update(term.party.as_bytes());
    hasher.update([0u8]);
    hasher.update(term.purpose.as_bytes());
    hasher.update([0u8]);
    let digest = finalize_hasher_clone(&hasher);
    (hasher, digest)
}

fn finalize_hasher_clone(hasher: &Sha256) -> Digest {
    let mut bytes = [0u8; 32];
    bytes.copy_from_slice(&hasher.clone().finalize());
    Digest(bytes)
}

fn hash_permitted_entry(hasher: &mut Sha256, entry: &PermittedAssertion) {
    hasher.update(entry.projected_index.to_le_bytes());
    hasher.update(entry.row_id.as_bytes());
    hasher.update([0u8]);
    hasher.update(entry.authority.as_bytes());
    hasher.update([0u8]);
    hasher.update(entry.subject.namespace.as_bytes());
    hasher.update([0u8]);
    hasher.update(entry.subject.key.as_bytes());
    hasher.update([0u8]);
}

impl<'a, E: EvidenceEvaluator, P: PosingRule> Fold<'a, E, P, fn(&Record) -> RecordClearance> {
    /// Construct an unrestricted fold (permits all records once usable).
    pub fn new(evaluator: &'a E, posing_rule: &'a P, projection_term: &InformationTerm) -> Self {
        Self::with_clearance(evaluator, posing_rule, projection_term.clone(), allow_all)
    }
}

impl<'a, E: EvidenceEvaluator, P: PosingRule, C: Fn(&Record) -> RecordClearance> Fold<'a, E, P, C> {
    /// Construct a fold enforcing `term` via `classify` structurally at every `step_record`,
    /// `propose_posings`, and `assess_at_current_cut`.
    pub fn with_clearance(
        evaluator: &'a E,
        posing_rule: &'a P,
        term: InformationTerm,
        classify: C,
    ) -> Self {
        let proj_digest =
            Digest::of(format!("{}:{}:{}", term.term_id, term.party, term.purpose).as_bytes());
        let dataset = Dataset::new(
            evaluator.version_digest(),
            posing_rule.rule_digest(),
            proj_digest,
        );
        let (permitted_hasher, permitted_digest) = init_permitted_hasher(&term);
        Fold {
            evaluator,
            posing_rule,
            term,
            classify,
            live: Live::default(),
            cut: Cut::empty(),
            coverage: CoverageState::new(),
            availability: AvailabilityTracker::default(),
            tracked_assertions: Vec::new(),
            pending_imported_by_writer: BTreeMap::new(),
            pending_by_available_at: BTreeMap::new(),
            pending_by_release_key: BTreeMap::new(),
            permitted_cache: Vec::new(),
            permitted_hasher,
            permitted_digest,
            last_newly_visible_start: 0,
            released_conditions: BTreeMap::new(),
            clock_bridges: Vec::new(),
            next_posing_id: 1,
            dataset,
        }
    }

    pub fn cut(&self) -> Cut {
        self.cut
    }

    pub fn live(&self) -> &Live {
        &self.live
    }

    pub fn coverage(&self) -> &CoverageState {
        &self.coverage
    }

    pub fn coverage_mut(&mut self) -> &mut CoverageState {
        &mut self.coverage
    }

    pub fn availability(&self) -> &AvailabilityTracker {
        &self.availability
    }

    pub fn availability_mut(&mut self) -> &mut AvailabilityTracker {
        &mut self.availability
    }

    pub fn released_conditions(&self) -> &BTreeMap<String, Seq> {
        &self.released_conditions
    }

    /// Borrow the current authenticated usable & permitted assertion view directly (for consumers
    /// such as `rust/latent`, `rust/reading`, and `model/`).
    pub fn permitted_view(&self) -> PermittedAssertionView<'_> {
        PermittedAssertionView::new(
            &self.term,
            self.permitted_digest,
            &self.permitted_cache,
            self.last_newly_visible_start,
        )
    }

    pub fn dataset(&self) -> &Dataset {
        &self.dataset
    }

    pub fn dataset_mut(&mut self) -> &mut Dataset {
        &mut self.dataset
    }

    pub fn add_clock_bridge(&mut self, bridge: ClockBridge) {
        self.clock_bridges.push(bridge);
    }

    fn is_tracked_usable_with_delta(
        tracked: &TrackedAssertion,
        cut: Cut,
        availability: &AvailabilityTracker,
        newly_marked: Option<(RunId, Seq)>,
    ) -> bool {
        if !tracked.assertion.is_usable_at(cut) {
            return false;
        }
        if tracked.writer_is_imported {
            availability.is_record_usable(tracked.writer, tracked.assertion.record_seq)
                || newly_marked
                    .is_some_and(|(w, s)| w == tracked.writer && tracked.assertion.record_seq < s)
        } else {
            true
        }
    }

    fn is_clearance_permitted(
        clearance: &RecordClearance,
        cut: Cut,
        released: &BTreeMap<String, Seq>,
        newly_released: &BTreeMap<String, Seq>,
    ) -> bool {
        match clearance {
            RecordClearance::Permitted => true,
            RecordClearance::BarredUntilReleased { release_key } => {
                released.get(release_key).is_some_and(|&s| s <= cut.next)
                    || newly_released
                        .get(release_key)
                        .is_some_and(|&s| s <= cut.next)
            }
        }
    }

    fn usable_permitted_assertions(&self) -> Vec<EstablishedAssertion> {
        let mut out = Vec::new();
        for tracked in &self.tracked_assertions {
            if !Self::is_tracked_usable_with_delta(tracked, self.cut, &self.availability, None) {
                continue;
            }
            let permitted = match &tracked.clearance {
                RecordClearance::Permitted => true,
                RecordClearance::BarredUntilReleased { release_key } => self
                    .released_conditions
                    .get(release_key)
                    .is_some_and(|&s| s <= self.cut.next),
            };
            if permitted {
                out.push(tracked.assertion.clone());
            }
        }
        out
    }

    fn register_pending(&mut self, idx: usize) {
        let tracked = &self.tracked_assertions[idx];
        let writer_ready = !tracked.writer_is_imported
            || self
                .availability
                .is_record_usable(tracked.writer, tracked.assertion.record_seq);
        if !writer_ready {
            self.pending_imported_by_writer
                .entry(tracked.writer)
                .or_default()
                .push(idx);
            return;
        }
        if tracked.assertion.available_at > self.cut.next {
            self.pending_by_available_at
                .entry(tracked.assertion.available_at)
                .or_default()
                .push(idx);
            return;
        }
        if let RecordClearance::BarredUntilReleased { ref release_key } = tracked.clearance {
            self.pending_by_release_key
                .entry(release_key.clone())
                .or_default()
                .push(idx);
        }
    }

    /// Advance the fold atomically in O(1) amortized by one lawful tape record.
    ///
    /// If `EvidenceEvaluator::evaluate_record`, `PosingRule::propose_posings`, or `Dataset`
    /// validation returns `Err`, **zero** fold state (`live`, `cut`, `dataset`, `coverage`,
    /// `availability`, `tracked_assertions`, `permitted_cache`) is mutated and the exact same
    /// ordinal can be retried cleanly.
    pub fn step_record(&mut self, record: &Record) -> Result<(), DatasetError> {
        if record.seq != self.cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "out-of-order record seq {}: expected {}",
                    record.seq.0, self.cut.next.0
                ),
            });
        }
        if !self.live.admits(&record.what) {
            return Err(DatasetError::Tape {
                detail: format!("unlawful record at seq {}", record.seq.0),
            });
        }
        let next_cut = self
            .dataset
            .preview_step_authenticated_cut(record.at, &record.what)?;

        let (writer_id, run_meta, stream_meta) = match &record.what {
            What::Began(run) => (RunId(record.seq), Some(run.clone()), None),
            What::Stopped { run, .. } | What::Stated { run, .. } => {
                (*run, self.live.runs.get(run).cloned(), None)
            }
            What::Opened(opened) => (
                opened.run,
                self.live.runs.get(&opened.run).cloned(),
                Some(opened.clone()),
            ),
            What::Received { stream, .. }
            | What::Sent { stream, .. }
            | What::Ended { stream, .. } => {
                let s = self.live.streams.get(stream).cloned();
                let (wid, r) = match &s {
                    Some(o) => (o.run, self.live.runs.get(&o.run).cloned()),
                    None => (RunId(Seq(0)), None),
                };
                (wid, r, s)
            }
        };
        let writer_is_imported = matches!(
            run_meta.as_ref().map(|r| &r.identity),
            Some(Identity::Imported { .. })
        );

        // Phase 1 (pure / fallible): evaluate record & compute tentative deltas WITHOUT mutating
        // `Dataset`, `CoverageState`, `AvailabilityTracker`, or `tracked_assertions`.
        let new_assertions = self.evaluator.evaluate_record(
            record,
            run_meta.as_ref(),
            stream_meta.as_ref(),
            next_cut,
        )?;
        let clearance = (self.classify)(record);

        let newly_marked = match &record.what {
            What::Stated { run, channel, .. } if channel == tape::import::AVAILABLE => {
                Some((*run, record.seq))
            }
            What::Began(_)
            | What::Stopped { .. }
            | What::Opened(_)
            | What::Received { .. }
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => None,
        };

        let mut tentative_new_tracked = Vec::with_capacity(new_assertions.len());
        for a in new_assertions {
            if a.stratum == crate::evaluator::ProvenanceStratum::QueryHyp {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "evaluator emitted question-local QueryHyp assertion at record {} into public fold",
                        record.seq.0
                    ),
                });
            }
            if a.record_seq != record.seq {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "evaluator emitted assertion with record_seq {} for record {}",
                        a.record_seq.0, record.seq.0
                    ),
                });
            }
            if a.available_at < next_cut.next {
                return Err(DatasetError::CutViolation {
                    detail: format!(
                        "evaluator emitted assertion with available_at {} before receipt cut {}",
                        a.available_at.0, next_cut.next.0
                    ),
                });
            }
            tentative_new_tracked.push(TrackedAssertion {
                writer: writer_id,
                writer_is_imported,
                assertion: a,
                clearance: clearance.clone(),
                first_exposed_cut: None,
            });
        }

        // Gather ONLY the pending indices whose blocking trigger fired at this exact record (O(Δ)!).
        let mut awakened_candidates: BTreeSet<usize> = BTreeSet::new();
        if let Some((marked_run, _)) = newly_marked {
            if let Some(indices) = self.pending_imported_by_writer.get(&marked_run) {
                awakened_candidates.extend(indices.iter().copied());
            }
        }
        for (_, indices) in self.pending_by_available_at.range(..=next_cut.next) {
            awakened_candidates.extend(indices.iter().copied());
        }

        // Compute newly established release conditions strictly from permitted & now-usable items.
        let mut newly_released: BTreeMap<String, Seq> = BTreeMap::new();
        for &idx in &awakened_candidates {
            let tracked = &self.tracked_assertions[idx];
            if tracked.first_exposed_cut.is_none()
                && matches!(tracked.clearance, RecordClearance::Permitted)
                && Self::is_tracked_usable_with_delta(
                    tracked,
                    next_cut,
                    &self.availability,
                    newly_marked,
                )
            {
                if let Some(ref rel) = tracked.assertion.releases_condition {
                    if !self.released_conditions.contains_key(rel) {
                        newly_released.entry(rel.clone()).or_insert(next_cut.next);
                    }
                }
            }
        }
        for tracked in &tentative_new_tracked {
            if matches!(tracked.clearance, RecordClearance::Permitted)
                && Self::is_tracked_usable_with_delta(
                    tracked,
                    next_cut,
                    &self.availability,
                    newly_marked,
                )
            {
                if let Some(ref rel) = tracked.assertion.releases_condition {
                    if !self.released_conditions.contains_key(rel) {
                        newly_released.entry(rel.clone()).or_insert(next_cut.next);
                    }
                }
            }
        }
        for rel_key in newly_released.keys() {
            if let Some(indices) = self.pending_by_release_key.get(rel_key) {
                awakened_candidates.extend(indices.iter().copied());
            }
        }

        // Determine newly exposed entries from awakened pending indices + tentative_new_tracked.
        let mut newly_exposed_pending: Vec<usize> = Vec::new();
        let mut newly_exposed_new: Vec<usize> = Vec::new();
        let mut newly_exposed_entries: Vec<PermittedAssertion> = Vec::new();
        let mut next_proj_idx =
            u64::try_from(self.permitted_cache.len()).expect("permitted_cache len fits u64");

        for &idx in &awakened_candidates {
            let tracked = &self.tracked_assertions[idx];
            if tracked.first_exposed_cut.is_none()
                && Self::is_tracked_usable_with_delta(
                    tracked,
                    next_cut,
                    &self.availability,
                    newly_marked,
                )
                && Self::is_clearance_permitted(
                    &tracked.clearance,
                    next_cut,
                    &self.released_conditions,
                    &newly_released,
                )
            {
                newly_exposed_pending.push(idx);
                newly_exposed_entries.push(PermittedAssertion {
                    projected_index: next_proj_idx,
                    newly_visible_at_cut: true,
                    row_id: tracked.assertion.row_id.clone(),
                    authority: tracked.assertion.authority.clone(),
                    target_mechanism_writer: tracked.assertion.target_mechanism_writer.clone(),
                    stratum: tracked.assertion.stratum,
                    lineage: tracked.assertion.lineage.clone(),
                    subject: tracked.assertion.subject.clone(),
                });
                next_proj_idx += 1;
            }
        }
        for (offset, tracked) in tentative_new_tracked.iter().enumerate() {
            if Self::is_tracked_usable_with_delta(
                tracked,
                next_cut,
                &self.availability,
                newly_marked,
            ) && Self::is_clearance_permitted(
                &tracked.clearance,
                next_cut,
                &self.released_conditions,
                &newly_released,
            ) {
                newly_exposed_new.push(offset);
                newly_exposed_entries.push(PermittedAssertion {
                    projected_index: next_proj_idx,
                    newly_visible_at_cut: true,
                    row_id: tracked.assertion.row_id.clone(),
                    authority: tracked.assertion.authority.clone(),
                    target_mechanism_writer: tracked.assertion.target_mechanism_writer.clone(),
                    stratum: tracked.assertion.stratum,
                    lineage: tracked.assertion.lineage.clone(),
                    subject: tracked.assertion.subject.clone(),
                });
                next_proj_idx += 1;
            }
        }

        // Temporarily project `permitted_cache` with reversible rollback so `propose_posings` and
        // `validate_posing_batch` can fail cleanly with ZERO net mutation!
        let orig_cache_len = self.permitted_cache.len();
        let prev_start = self.last_newly_visible_start;
        for entry in &mut self.permitted_cache[prev_start..orig_cache_len] {
            entry.newly_visible_at_cut = false;
        }
        let (tentative_hasher, tentative_digest) = if newly_exposed_entries.is_empty() {
            (None, self.permitted_digest)
        } else {
            let mut h = self.permitted_hasher.clone();
            for entry in &newly_exposed_entries {
                hash_permitted_entry(&mut h, entry);
            }
            let d = finalize_hasher_clone(&h);
            self.permitted_cache.extend(newly_exposed_entries);
            (Some(h), d)
        };

        let mut tentative_next_id = self.next_posing_id;
        let posing_validation = {
            let permitted_view = PermittedAssertionView::new(
                &self.term,
                tentative_digest,
                &self.permitted_cache,
                orig_cache_len,
            );
            self.posing_rule
                .propose_posings(next_cut, &permitted_view, &mut tentative_next_id)
                .and_then(|posings| {
                    self.dataset.validate_posing_batch(next_cut, &posings)?;
                    Ok(posings)
                })
        };

        let new_posings = match posing_validation {
            Ok(posings) => posings,
            Err(err) => {
                // Exact O(Δ) rollback of temporary `permitted_cache` edits.
                self.permitted_cache.truncate(orig_cache_len);
                for entry in &mut self.permitted_cache[prev_start..orig_cache_len] {
                    entry.newly_visible_at_cut = true;
                }
                return Err(err);
            }
        };

        // Phase 2 (infallible commit): every validation passed, commit all state in place!
        if let Some(h) = tentative_hasher {
            self.permitted_hasher = h;
            self.permitted_digest = tentative_digest;
        }
        self.last_newly_visible_start = orig_cache_len;

        let took = self.live.take(record.seq, &record.what);
        debug_assert!(took);
        self.cut = next_cut;
        let committed_cut = self
            .dataset
            .step_authenticated_cut(record.at, &record.what)
            .expect("pre-validated cut step cannot fail");
        debug_assert_eq!(committed_cut, next_cut);
        for p in new_posings {
            self.dataset
                .add_posing(p)
                .expect("pre-validated posing batch cannot fail");
        }
        self.coverage.take_record(record, self.cut);
        self.availability.observe_record(record);
        for (k, v) in &newly_released {
            self.released_conditions.entry(k.clone()).or_insert(*v);
        }

        // Update awakened pending queues: drain fired buckets and re-register any items still
        // blocked on a second premise (e.g. imported writer now marked, still waiting on release_key).
        let mut to_requeue: Vec<usize> = Vec::new();
        if let Some((marked_run, _)) = newly_marked {
            if let Some(indices) = self.pending_imported_by_writer.remove(&marked_run) {
                to_requeue.extend(indices);
            }
        }
        let fired_seqs: Vec<Seq> = self
            .pending_by_available_at
            .range(..=next_cut.next)
            .map(|(&s, _)| s)
            .collect();
        for s in fired_seqs {
            if let Some(indices) = self.pending_by_available_at.remove(&s) {
                to_requeue.extend(indices);
            }
        }
        for rel_key in newly_released.keys() {
            if let Some(indices) = self.pending_by_release_key.remove(rel_key) {
                to_requeue.extend(indices);
            }
        }
        for idx in newly_exposed_pending {
            self.tracked_assertions[idx].first_exposed_cut = Some(next_cut.next);
        }
        for idx in to_requeue {
            if self.tracked_assertions[idx].first_exposed_cut.is_none() {
                self.register_pending(idx);
            }
        }

        let base_tracked_idx = self.tracked_assertions.len();
        let newly_exposed_new_set: BTreeSet<usize> = newly_exposed_new.into_iter().collect();
        for (offset, mut tracked) in tentative_new_tracked.into_iter().enumerate() {
            let full_idx = base_tracked_idx + offset;
            if newly_exposed_new_set.contains(&offset) {
                tracked.first_exposed_cut = Some(next_cut.next);
                self.tracked_assertions.push(tracked);
            } else {
                self.tracked_assertions.push(tracked);
                self.register_pending(full_idx);
            }
        }

        self.next_posing_id = tentative_next_id;
        Ok(())
    }

    /// Evaluate and record an immutable [`Assessment`] for `posing_id` at the current fold cut,
    /// feeding ONLY usable assertions permitted under `self.term` to the evaluator.
    pub fn assess_at_current_cut(
        &mut self,
        posing_id: PosingId,
        input_instant: Option<&Instant>,
        target_instant: Option<&Instant>,
    ) -> Result<Assessment, DatasetError> {
        let Some(posing) = self.dataset.posings().get(&posing_id).cloned() else {
            return Err(DatasetError::ContractViolation {
                detail: format!("cannot assess unknown posing {}", posing_id.0),
            });
        };
        let usable_permitted = self.usable_permitted_assertions();
        let evaluated = self.evaluator.assess_posing(
            &posing,
            &posing.version_rule,
            self.cut,
            &usable_permitted,
            &self.coverage,
        )?;
        let temporal_order = match (input_instant, target_instant) {
            (Some(lhs), Some(rhs)) => compare_instants(lhs, rhs, &self.clock_bridges),
            (None, _) | (_, None) => TemporalOrder::Uncomparable {
                reason: crate::clock::UncomparableReason::UnattestedBridge,
                acquisition_job: "supply both input and target instants to order them".to_owned(),
            },
        };
        let assessment = Assessment {
            posing_id,
            evaluation_cut: self.cut,
            support: evaluated.support,
            censoring: evaluated.censoring,
            coverage_refs: evaluated.coverage_refs,
            evidence_seqs: evaluated.evidence_seqs,
            arrivals: evaluated.arrivals,
            temporal_order,
            authority_lineage: evaluated.authority_lineage,
        };
        self.dataset.add_assessment(assessment.clone())?;
        Ok(assessment)
    }

    /// Fold all records from a `tape::directory` up to an optional `max_records` cap, updating
    /// availability bounds at every matched tape mark.
    pub fn fold_tape_directory(
        &mut self,
        tape_dir: &Path,
        max_records: Option<u64>,
    ) -> Result<u64, DatasetError> {
        let mut reader = Reader::open(tape_dir);
        let mut processed = 0u64;
        loop {
            match reader.next_item().map_err(|e| DatasetError::Tape {
                detail: e.to_string(),
            })? {
                directory::Next::Record(record) => {
                    self.step_record(&record)?;
                    processed += 1;
                    if let Some(cap) = max_records {
                        if processed >= cap {
                            break;
                        }
                    }
                }
                directory::Next::Marked { cut, written } => {
                    let active = self.live.at_receipt();
                    self.availability.observe_mark(cut, written, &active);
                }
                directory::Next::End(_) => break,
            }
        }
        Ok(processed)
    }
}

/// Semantic censoring projection independent of physical custody `Cut.digest`s.
#[derive(Debug, Clone, PartialEq, Eq)]
enum SemanticCensoring {
    Uncensored,
    RightCensored {
        prior_absence_proven: bool,
        still_due_horizon: Option<Instant>,
    },
    IntervalCensored,
}

fn semantic_censoring(c: &Censoring) -> SemanticCensoring {
    match c {
        Censoring::Uncensored => SemanticCensoring::Uncensored,
        Censoring::RightCensored {
            prior_absence_evidence,
            still_due_horizon,
            ..
        } => SemanticCensoring::RightCensored {
            prior_absence_proven: prior_absence_evidence.is_some(),
            still_due_horizon: still_due_horizon.clone(),
        },
        Censoring::IntervalCensored { .. } => SemanticCensoring::IntervalCensored,
    }
}

/// Semantic support projection independent of physical tape `Seq` ordinals (which are physical
/// encoding gauge when extra availability markers shift record ordinals under re-encoding).
#[derive(Debug, Clone, PartialEq, Eq)]
enum SemanticFinality {
    Preliminary {
        authority_rule: String,
        remaining_premise: String,
    },
    Final {
        authority_rule: String,
        has_evidence: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SemanticSupport {
    Established {
        value: AnswerValue,
        finality: SemanticFinality,
    },
    Enclosure {
        lower: Option<ExactRat>,
        upper: Option<ExactRat>,
        compatible_values: Option<Vec<AnswerValue>>,
        open_premises: Vec<OpenPremise>,
    },
    Conflict {
        conflict_count: usize,
        readback_job: String,
    },
}

fn semantic_support(s: &AnswerSupport) -> SemanticSupport {
    match s {
        AnswerSupport::Established { value, finality } => SemanticSupport::Established {
            value: value.clone(),
            finality: match finality {
                Finality::Preliminary {
                    authority_rule,
                    remaining_premise,
                } => SemanticFinality::Preliminary {
                    authority_rule: authority_rule.clone(),
                    remaining_premise: remaining_premise.clone(),
                },
                Finality::Final {
                    authority_rule,
                    finality_evidence,
                } => SemanticFinality::Final {
                    authority_rule: authority_rule.clone(),
                    has_evidence: !finality_evidence.is_empty(),
                },
            },
        },
        AnswerSupport::Enclosure {
            lower,
            upper,
            compatible_values,
            open_premises,
        } => SemanticSupport::Enclosure {
            lower: *lower,
            upper: *upper,
            compatible_values: compatible_values.clone(),
            open_premises: open_premises.clone(),
        },
        AnswerSupport::Conflict {
            conflicting_seqs,
            readback_job,
        } => SemanticSupport::Conflict {
            conflict_count: conflicting_seqs.len(),
            readback_job: readback_job.clone(),
        },
    }
}

/// Compare full semantic assessments (`support`, `censoring`, `authority_lineage`, `temporal_order`)
/// between two datasets with potentially different physical custody digests and record ordinals.
pub fn verify_reencoding_semantic_equivalence(
    lhs: &Dataset,
    rhs: &Dataset,
    posing_ids: &[PosingId],
) -> Result<(), DatasetError> {
    for &pid in posing_ids {
        let la = lhs.assessments_for(pid);
        let ra = rhs.assessments_for(pid);
        if la.len() != ra.len() {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "re-encoding changed assessment count for posing {}: {} vs {}",
                    pid.0,
                    la.len(),
                    ra.len()
                ),
            });
        }
        for (a, b) in la.iter().zip(ra.iter()) {
            if semantic_support(&a.support) != semantic_support(&b.support)
                || semantic_censoring(&a.censoring) != semantic_censoring(&b.censoring)
                || a.authority_lineage != b.authority_lineage
                || a.temporal_order != b.temporal_order
            {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "re-encoding diverged semantically for posing {}: lhs=({:?}, {:?}) vs rhs=({:?}, {:?})",
                        pid.0, a.support, a.censoring, b.support, b.censoring
                    ),
                });
            }
        }
    }
    Ok(())
}

/// Helper: compare folding `[0..prefix_len)` from scratch against folding `[0..N)` and restricting
/// to `prefix_cut` (`2026-12-07-dataset-fold.md` §8 "Nothing later" check).
pub fn verify_prefix_agreement(
    prefix_dataset: &Dataset,
    full_dataset: &Dataset,
    prefix_cut: Cut,
) -> Result<(), DatasetError> {
    let restricted = full_dataset.restrict_to_cut(prefix_cut)?;
    if prefix_dataset != &restricted {
        return Err(DatasetError::CutViolation {
            detail: format!(
                "prefix agreement violated at cut {}: folding prefix alone differed from restricting full fold",
                prefix_cut.next.0
            ),
        });
    }
    Ok(())
}

/// Helper: verify that every posing with `input_cut.next <= seq` survives untouched when later
/// evidence arrives at `> seq`.
pub fn assert_no_posing_erased(
    earlier: &Dataset,
    later: &Dataset,
    at_seq: Seq,
) -> Result<(), DatasetError> {
    let _ = BTreeSet::<PosingId>::new();
    for (pid, p) in earlier.posings() {
        if p.input_cut.next <= at_seq {
            match later.posings().get(pid) {
                Some(later_p) if later_p == p => {}
                Some(_) => {
                    return Err(DatasetError::ContractViolation {
                        detail: format!("posing {} mutated by later evidence", pid.0),
                    });
                }
                None => {
                    return Err(DatasetError::ContractViolation {
                        detail: format!("posing {} erased by later evidence", pid.0),
                    });
                }
            }
        }
    }
    Ok(())
}
