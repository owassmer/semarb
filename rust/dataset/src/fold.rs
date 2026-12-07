//! Incremental & from-scratch fold engine over `tape::directory::Reader` and record slices
//! (`2026-12-07-dataset-fold.md` §§0, 2, 3, 6, 8; hardened for `reviews/sierra-centre-3a26ad9c.md`).
//!
//! Enforces structurally inside the fold boundary:
//! - **Strict custody / restricted-consumer separation:** `PosingRule::propose_posings` is invoked
//!   ONLY on permitted transitions and receives ZERO raw `Cut`/`Seq` (returning cut-free
//!   [`PosingProposal`]s); `EvidenceEvaluator::assess_posing` receives ONLY [`PermittedAssertionView`]
//!   and [`PermittedCoverageSummary`] (ZERO raw `Cut`/`Seq`/barred metadata). `Fold` attaches
//!   custody `Cut`/`Seq` strictly at the verification boundary outside both restricted consumers!
//! - **Full semantic identity digest:** `projection_digest` commits to EVERY visible field of
//!   [`PermittedAssertion`] (`projected_index`, `exposed_at_permitted_step`, `row_id`, `authority`,
//!   `target_mechanism_writer`, `force`, `stratum`, `lineage`, `subject`, `releases_condition`).
//! - **Exposure-order agreement with cold projection:** Newly usable permitted assertions emit
//!   first; barred assertions awakened by a release at step `k` append AFTER them — identical to
//!   [`crate::permission::project_permitted_prefix`].
//! - **O(1)-amortized atomic transitions:** pure Phase-1 pre-validation + orthogonally indexed
//!   pending queues + O(Δ) rollback so evaluator/posing errors mutate zero fold state.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use sha2::{Digest as _, Sha256};
use tape::directory::{self, Reader};
use tape::record::{Cut, Digest, Identity, Live, Record, RunId, Seq, StreamId, What};

use crate::clock::{compare_instants, ClockBridge, Instant, TemporalOrder};
use crate::coverage::{ContinuityProof, CoverageState, WriterCoverageBasis};
use crate::evaluator::{
    EstablishedAssertion, EvidenceEvaluator, PermittedAssertion, PermittedAssertionView,
    PermittedCensoring, PermittedCoverageSummary, PermittedFinality, PermittedStreamCoverage,
    PermittedSupport, PosingProposal, PosingRule, ProvenanceStratum,
};
use crate::objects::{
    AnswerSupport, AnswerValue, Assessment, Censoring, Dataset, Finality, OccurrenceArrival,
    OpenPremise, Posing, PosingId,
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
    /// Orthogonally indexed pending queues so `step_record` is O(1) amortized:
    pending_imported_by_writer: BTreeMap<RunId, Vec<usize>>,
    pending_by_available_at: BTreeMap<Seq, Vec<usize>>,
    pending_by_release_key: BTreeMap<String, Vec<usize>>,
    /// Dense monotonic counter incremented ONLY when a permitted transition occurs!
    permitted_step: u64,
    /// Incrementally maintained exposure-order permitted assertion cache.
    permitted_cache: Vec<PermittedAssertion>,
    /// Verifier-boundary custody map: `projected_index -> (raw_seq, raw_cut_after_exposure, arrival)`.
    /// NEVER exposed to restricted consumers!
    permitted_custody: Vec<(Seq, Cut, Option<OccurrenceArrival>)>,
    /// Dense permitted stream mapping (`raw StreamId -> projected_stream_id`) for custody-free coverage.
    permitted_streams: BTreeMap<StreamId, u64>,
    next_permitted_stream_id: u64,
    /// Running SHA-256 over `(term, permitted_cache)` covering EVERY visible semantic field.
    permitted_hasher: Sha256,
    permitted_digest: Digest,
    /// Start index in `permitted_cache` of entries that currently have `newly_visible_at_cut == true`.
    last_newly_visible_start: usize,
    /// Map `release_key -> releasing_cut_seq` established by permitted usable records.
    released_conditions: BTreeMap<String, Seq>,
    /// Custody-free posing proposals + the dense `permitted_step` at which each was proposed.
    posing_proposals: BTreeMap<PosingId, (PosingProposal, u64)>,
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

fn hash_str_field(hasher: &mut Sha256, s: &str) {
    let len = u64::try_from(s.len()).expect("string len fits u64");
    hasher.update(len.to_le_bytes());
    hasher.update(s.as_bytes());
}

/// Commit to EVERY visible semantic field of [`PermittedAssertion`] (`reviews/sierra-centre-3a26ad9c.md`).
fn hash_permitted_entry(hasher: &mut Sha256, entry: &PermittedAssertion) {
    hasher.update(entry.projected_index.to_le_bytes());
    hasher.update(entry.exposed_at_permitted_step.to_le_bytes());
    hash_str_field(hasher, &entry.row_id);
    hash_str_field(hasher, &entry.authority);
    hash_str_field(hasher, &entry.target_mechanism_writer);
    hasher.update([entry.force().as_tag(), entry.stratum.as_tag()]);
    let lineage_len = u64::try_from(entry.lineage.len()).expect("lineage len fits u64");
    hasher.update(lineage_len.to_le_bytes());
    for item in &entry.lineage {
        hash_str_field(hasher, item);
    }
    hash_str_field(hasher, &entry.subject.namespace);
    hash_str_field(hasher, &entry.subject.key);
    match &entry.releases_condition {
        Some(rel) => {
            hasher.update([1u8]);
            hash_str_field(hasher, rel);
        }
        None => hasher.update([0u8]),
    }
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
            permitted_step: 0,
            permitted_cache: Vec::new(),
            permitted_custody: Vec::new(),
            permitted_streams: BTreeMap::new(),
            next_permitted_stream_id: 0,
            permitted_hasher,
            permitted_digest,
            last_newly_visible_start: 0,
            released_conditions: BTreeMap::new(),
            posing_proposals: BTreeMap::new(),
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

    /// Borrow the current authenticated usable & permitted assertion view directly (for restricted
    /// consumers: `rust/latent`, `rust/reading`, `model/`). Contains ZERO raw cuts or barred counts.
    pub fn permitted_view(&self) -> PermittedAssertionView<'_> {
        PermittedAssertionView::new(
            &self.term,
            self.permitted_step,
            self.permitted_digest,
            &self.permitted_cache,
            self.last_newly_visible_start,
        )
    }

    /// Build a custody-free coverage summary containing strictly permitted streams (ZERO raw
    /// `StreamId`, `RunId`, `Seq`, or barred streams).
    pub fn permitted_coverage_summary(&self) -> PermittedCoverageSummary {
        let mut streams = Vec::with_capacity(self.permitted_streams.len());
        for (&raw_sid, &psid) in &self.permitted_streams {
            if let Some(cov) = self.coverage.streams.get(&raw_sid) {
                let has_attested_basis = match &cov.basis {
                    WriterCoverageBasis::NativeAtReceipt { .. } => true,
                    WriterCoverageBasis::ImportedRequiresAttestation {
                        attestation_ref, ..
                    } => attestation_ref.is_some(),
                };
                let has_contiguous_sequence =
                    matches!(cov.continuity, ContinuityProof::ContiguousSequence { .. });
                streams.push(PermittedStreamCoverage {
                    projected_stream_id: psid,
                    origin: cov.origin.clone(),
                    channel: cov.channel.clone(),
                    keep_class: cov.keep_class.clone(),
                    has_attested_basis,
                    has_contiguous_sequence,
                });
            }
        }
        streams.sort_by_key(|s| s.projected_stream_id);
        PermittedCoverageSummary { streams }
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

    fn resolve_projected_seq(&self, projected_idx: u64) -> Result<Seq, DatasetError> {
        let idx = usize::try_from(projected_idx).map_err(|_| DatasetError::ContractViolation {
            detail: format!("projected_index {projected_idx} exceeds addressable range"),
        })?;
        self.permitted_custody
            .get(idx)
            .map(|(seq, _, _)| *seq)
            .ok_or_else(|| DatasetError::ContractViolation {
                detail: format!(
                    "evaluator cited out-of-range projected_index {projected_idx} (len={})",
                    self.permitted_custody.len()
                ),
            })
    }

    fn resolve_projected_cut(&self, projected_idx: u64) -> Result<Cut, DatasetError> {
        let idx = usize::try_from(projected_idx).map_err(|_| DatasetError::ContractViolation {
            detail: format!("projected_index {projected_idx} exceeds addressable range"),
        })?;
        self.permitted_custody
            .get(idx)
            .map(|(_, cut, _)| *cut)
            .ok_or_else(|| DatasetError::ContractViolation {
                detail: format!(
                    "evaluator cited out-of-range projected_index {projected_idx} (len={})",
                    self.permitted_custody.len()
                ),
            })
    }

    /// Advance the fold atomically in O(1) amortized by one lawful tape record.
    ///
    /// - `PosingRule::propose_posings` is called ONLY when a permitted transition actually exposes
    ///   new usable permitted assertions, receiving ZERO raw `Cut`/`Seq`.
    /// - `Fold` attaches the custody `input_cut = next_cut` strictly at the verification boundary.
    /// - Any error in evaluation, posing, or dataset validation leaves ZERO state mutated.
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

        // Phase 1 (pure / fallible): evaluate record & compute tentative deltas WITHOUT mutating `self`.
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
            if a.stratum == ProvenanceStratum::QueryHyp {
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

        // Gather ONLY the pending indices awakened by usability at this step (O(Δ)).
        let mut awakened_usable: BTreeSet<usize> = BTreeSet::new();
        if let Some((marked_run, _)) = newly_marked {
            if let Some(indices) = self.pending_imported_by_writer.get(&marked_run) {
                awakened_usable.extend(indices.iter().copied());
            }
        }
        for (_, indices) in self.pending_by_available_at.range(..=next_cut.next) {
            awakened_usable.extend(indices.iter().copied());
        }

        // Compute newly established releases strictly from permitted & now-usable assertions.
        let mut newly_released: BTreeMap<String, Seq> = BTreeMap::new();
        let mut newly_released_order: Vec<String> = Vec::new();
        for &idx in &awakened_usable {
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
                    if !self.released_conditions.contains_key(rel)
                        && !newly_released.contains_key(rel)
                    {
                        newly_released.insert(rel.clone(), next_cut.next);
                        newly_released_order.push(rel.clone());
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
                    if !self.released_conditions.contains_key(rel)
                        && !newly_released.contains_key(rel)
                    {
                        newly_released.insert(rel.clone(), next_cut.next);
                        newly_released_order.push(rel.clone());
                    }
                }
            }
        }

        // Collect newly exposed assertions in exact exposure order matching cold `project_permitted_prefix`:
        // 1. Newly usable already-permitted pending assertions;
        // 2. Newly usable permitted assertions from this record;
        // 3. Previously barred assertions awakened by releases established at THIS step!
        let next_permitted_step = self.permitted_step + 1;
        let mut newly_exposed_pending: Vec<usize> = Vec::new();
        let mut newly_exposed_pending_seen: BTreeSet<usize> = BTreeSet::new();
        let mut newly_exposed_new: Vec<usize> = Vec::new();
        let mut newly_exposed_entries: Vec<PermittedAssertion> = Vec::new();
        let mut newly_exposed_custody: Vec<(Seq, Cut, Option<OccurrenceArrival>)> = Vec::new();
        let mut next_proj_idx =
            u64::try_from(self.permitted_cache.len()).expect("permitted_cache len fits u64");

        let push_entry =
            |a: &EstablishedAssertion,
             next_proj_idx: &mut u64,
             entries: &mut Vec<PermittedAssertion>,
             custody: &mut Vec<(Seq, Cut, Option<OccurrenceArrival>)>| {
                entries.push(PermittedAssertion {
                    projected_index: *next_proj_idx,
                    exposed_at_permitted_step: next_permitted_step,
                    newly_visible_at_cut: true,
                    row_id: a.row_id.clone(),
                    authority: a.authority.clone(),
                    target_mechanism_writer: a.target_mechanism_writer.clone(),
                    stratum: a.stratum,
                    lineage: a.lineage.clone(),
                    subject: a.subject.clone(),
                    releases_condition: a.releases_condition.clone(),
                });
                custody.push((a.record_seq, next_cut, a.arrival.clone()));
                *next_proj_idx += 1;
            };

        for &idx in &awakened_usable {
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
                newly_exposed_pending_seen.insert(idx);
                push_entry(
                    &tracked.assertion,
                    &mut next_proj_idx,
                    &mut newly_exposed_entries,
                    &mut newly_exposed_custody,
                );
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
                push_entry(
                    &tracked.assertion,
                    &mut next_proj_idx,
                    &mut newly_exposed_entries,
                    &mut newly_exposed_custody,
                );
            }
        }
        for rel_key in &newly_released_order {
            if let Some(indices) = self.pending_by_release_key.get(rel_key) {
                for &idx in indices {
                    if newly_exposed_pending_seen.contains(&idx) {
                        continue;
                    }
                    let tracked = &self.tracked_assertions[idx];
                    if tracked.first_exposed_cut.is_none()
                        && Self::is_tracked_usable_with_delta(
                            tracked,
                            next_cut,
                            &self.availability,
                            newly_marked,
                        )
                    {
                        newly_exposed_pending.push(idx);
                        newly_exposed_pending_seen.insert(idx);
                        push_entry(
                            &tracked.assertion,
                            &mut next_proj_idx,
                            &mut newly_exposed_entries,
                            &mut newly_exposed_custody,
                        );
                    }
                }
            }
        }

        // Invoke `PosingRule::propose_posings` ONLY when a permitted transition actually occurred!
        // A barred record or non-exposing step NEVER ticks `permitted_step` and NEVER invokes `PosingRule`!
        let has_permitted_transition = !newly_exposed_entries.is_empty();
        let orig_cache_len = self.permitted_cache.len();
        let prev_start = self.last_newly_visible_start;
        let mut tentative_next_id = self.next_posing_id;

        let (tentative_hasher, tentative_digest, proposals, new_posings) =
            if has_permitted_transition {
                for entry in &mut self.permitted_cache[prev_start..orig_cache_len] {
                    entry.newly_visible_at_cut = false;
                }
                let mut h = self.permitted_hasher.clone();
                for entry in &newly_exposed_entries {
                    hash_permitted_entry(&mut h, entry);
                }
                let d = finalize_hasher_clone(&h);
                self.permitted_cache.extend(newly_exposed_entries);

                let validation = {
                    let permitted_view = PermittedAssertionView::new(
                        &self.term,
                        next_permitted_step,
                        d,
                        &self.permitted_cache,
                        orig_cache_len,
                    );
                    self.posing_rule
                        .propose_posings(&permitted_view, &mut tentative_next_id)
                        .and_then(|props| {
                            // Bind custody `input_cut = next_cut` strictly OUTSIDE the restricted rule!
                            let bound: Vec<Posing> = props
                                .iter()
                                .map(|p| Posing {
                                    id: p.id,
                                    query: p.query.clone(),
                                    input_cut: next_cut,
                                    version_rule: p.version_rule.clone(),
                                    posing_rule_id: p.posing_rule_id.clone(),
                                    posing_rule_version: p.posing_rule_version.clone(),
                                    desk_action: p.desk_action.clone(),
                                })
                                .collect();
                            self.dataset.validate_posing_batch(next_cut, &bound)?;
                            Ok((props, bound))
                        })
                };

                match validation {
                    Ok((props, bound)) => (Some(h), d, props, bound),
                    Err(err) => {
                        self.permitted_cache.truncate(orig_cache_len);
                        for entry in &mut self.permitted_cache[prev_start..orig_cache_len] {
                            entry.newly_visible_at_cut = true;
                        }
                        return Err(err);
                    }
                }
            } else {
                (None, self.permitted_digest, Vec::new(), Vec::new())
            };

        // Phase 2 (infallible commit): every check passed, commit all state in place!
        if let Some(h) = tentative_hasher {
            self.permitted_step = next_permitted_step;
            self.permitted_hasher = h;
            self.permitted_digest = tentative_digest;
            self.last_newly_visible_start = orig_cache_len;
            self.permitted_custody.extend(newly_exposed_custody);
        }
        if matches!(record.what, What::Opened(_)) && matches!(clearance, RecordClearance::Permitted)
        {
            let sid = StreamId(record.seq);
            let next_id = self.next_permitted_stream_id;
            self.permitted_streams.entry(sid).or_insert_with(|| {
                self.next_permitted_stream_id += 1;
                next_id
            });
        }

        let took = self.live.take(record.seq, &record.what);
        debug_assert!(took);
        self.cut = next_cut;
        let committed_cut = self
            .dataset
            .step_authenticated_cut(record.at, &record.what)
            .expect("pre-validated cut step cannot fail");
        debug_assert_eq!(committed_cut, next_cut);
        for (prop, bound) in proposals.into_iter().zip(new_posings) {
            self.posing_proposals
                .insert(prop.id, (prop, self.permitted_step));
            self.dataset
                .add_posing(bound)
                .expect("pre-validated posing batch cannot fail");
        }
        self.coverage.take_record(record, self.cut);
        self.availability.observe_record(record);
        for (k, v) in &newly_released {
            self.released_conditions.entry(k.clone()).or_insert(*v);
        }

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

    /// Evaluate and record an immutable [`Assessment`] for `posing_id` at the current fold cut.
    ///
    /// Passes strictly the custody-free [`PermittedAssertionView`] and [`PermittedCoverageSummary`]
    /// into [`EvidenceEvaluator::assess_posing`], then resolves projected indices back to custody
    /// `Seq`/`Cut` strictly at the verification boundary!
    pub fn assess_at_current_cut(
        &mut self,
        posing_id: PosingId,
        input_instant: Option<&Instant>,
        target_instant: Option<&Instant>,
    ) -> Result<Assessment, DatasetError> {
        let Some((proposal, posing_step)) = self.posing_proposals.get(&posing_id).cloned() else {
            return Err(DatasetError::ContractViolation {
                detail: format!("cannot assess unknown posing {}", posing_id.0),
            });
        };
        let permitted_coverage = self.permitted_coverage_summary();
        let evaluated = {
            let view = self.permitted_view();
            self.evaluator
                .assess_posing(&proposal, posing_step, &view, &permitted_coverage)?
        };

        // Resolve custody `Seq` / `Cut` strictly at the verification boundary OUTSIDE `assess_posing`!
        let support = match evaluated.support {
            PermittedSupport::Established { value, finality } => AnswerSupport::Established {
                value,
                finality: match finality {
                    PermittedFinality::Preliminary {
                        authority_rule,
                        remaining_premise,
                    } => Finality::Preliminary {
                        authority_rule,
                        remaining_premise,
                    },
                    PermittedFinality::Final {
                        authority_rule,
                        finality_projected_indices,
                    } => {
                        let mut finality_evidence =
                            Vec::with_capacity(finality_projected_indices.len());
                        for pidx in finality_projected_indices {
                            finality_evidence.push(self.resolve_projected_seq(pidx)?);
                        }
                        Finality::Final {
                            authority_rule,
                            finality_evidence,
                        }
                    }
                },
            },
            PermittedSupport::Enclosure {
                lower,
                upper,
                compatible_values,
                open_premises,
            } => AnswerSupport::Enclosure {
                lower,
                upper,
                compatible_values,
                open_premises,
            },
            PermittedSupport::Conflict {
                conflicting_projected_indices,
                readback_job,
            } => {
                let mut conflicting_seqs = Vec::with_capacity(conflicting_projected_indices.len());
                for pidx in conflicting_projected_indices {
                    conflicting_seqs.push(self.resolve_projected_seq(pidx)?);
                }
                AnswerSupport::Conflict {
                    conflicting_seqs,
                    readback_job,
                }
            }
        };

        let censoring = match evaluated.censoring {
            PermittedCensoring::Uncensored => Censoring::Uncensored,
            PermittedCensoring::RightCensored {
                prior_absence_evidence,
                still_due_horizon,
            } => Censoring::RightCensored {
                endpoint_cut: self.cut,
                prior_absence_evidence,
                still_due_horizon,
            },
            PermittedCensoring::IntervalCensored {
                lower_projected_index,
                upper_projected_index,
                evidence_projected_indices,
            } => {
                let mut evidence_seqs = Vec::with_capacity(evidence_projected_indices.len());
                for pidx in evidence_projected_indices {
                    evidence_seqs.push(self.resolve_projected_seq(pidx)?);
                }
                Censoring::IntervalCensored {
                    lower_cut: self.resolve_projected_cut(lower_projected_index)?,
                    upper_cut: self.resolve_projected_cut(upper_projected_index)?,
                    evidence_seqs,
                }
            }
        };

        let mut evidence_seqs = Vec::with_capacity(evaluated.evidence_projected_indices.len());
        let mut arrivals = Vec::new();
        for pidx in evaluated.evidence_projected_indices {
            let seq = self.resolve_projected_seq(pidx)?;
            evidence_seqs.push(seq);
            let idx = usize::try_from(pidx).expect("resolved index fits usize");
            if let Some(ref arr) = self.permitted_custody[idx].2 {
                arrivals.push(arr.clone());
            }
        }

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
            support,
            censoring,
            coverage_refs: evaluated.coverage_refs,
            evidence_seqs,
            arrivals,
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

/// Semantic support projection independent of physical tape `Seq` ordinals.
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
