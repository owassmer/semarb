//! Incremental & cold unified fold engine (`2026-12-07-dataset-fold.md`, hardened for
//! `reviews/sierra-centre-08cdd4e.md` §§1–2).
//!
//! Enforces structurally:
//! - **ONE transition engine for live and cold:** [`Fold::cold_project_assertions`] executes the
//!   exact same `step_record` causal 2-phase batch engine as incremental `Fold`, guaranteeing bit-
//!   identical transitions even on simultaneous imported flushes `[B, release(B), A]` and multiple
//!   assertions per frame!
//! - **Positive term discipline:** [`Fold::unrestricted`] accepts ONLY `InformationTerm::Unrestricted`;
//!   [`Fold::restricted`] requires an `InformationTerm::Restricted` with an explicit clearance policy
//!   (impossible to install `allow_all` under a restricted term!).
//! - **Separated evaluator vs. assessor capabilities:** [`RawRecordEvaluator`] decodes raw records;
//!   [`RestrictedAssessor`] sees ONLY the sealed [`PermittedAssertionView`] and
//!   [`PermittedCoverageSummary`].
//! - **Full typed schema & coverage digest:** `projection_digest` commits to EVERY visible field of
//!   [`PermittedAssertion`] (including typed [`AssertionContent`], [`OccurrenceId`], `revision_key`,
//!   `permitted_source_instant`) AND every permitted coverage transition (`ProjectionSpec`,
//!   `TimeWindow`, `PermittedCheckpointSummary`)!

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use sha2::{Digest as _, Sha256};
use tape::directory::{self, Reader};
use tape::record::{Cut, Digest, Identity, Live, Record, RunId, Seq, StreamId, What};

use crate::clock::{compare_instants, ClockBridge, ClockDomain, Instant, TemporalOrder};
use crate::coverage::{CoverageState, KeepClass, ProjectionSpec, TimeWindow, WriterCoverageBasis};
use crate::evaluator::{
    AssertionContent, AssertionForce, EstablishedAssertion, PermittedAssertion,
    PermittedAssertionView, PermittedCensoring, PermittedCheckpointSummary,
    PermittedCoverageSummary, PermittedFinality, PermittedStreamCoverage, PermittedSupport,
    PosingProposal, PosingRule, ProvenanceStratum, RawRecordEvaluator, RestrictedAssessor,
};
use crate::objects::{
    AnswerSupport, AnswerValue, Assessment, Censoring, Dataset, DeskActionAttribution, Finality,
    OccurrenceArrival, OpenPremise, Posing, PosingId, PosingIssuance, RecordedAuthorization,
    RecordedForecastStatement, RecordedLawAtomBound, RecordedTransformAttestation, SubjectId,
};
use crate::permission::{AvailabilityTracker, InformationTerm, RecordClearance};
use crate::rat::ExactRat;
use crate::DatasetError;

#[derive(Debug, Clone)]
struct TrackedAssertion {
    writer: RunId,
    writer_is_imported: bool,
    assertion: EstablishedAssertion,
    clearance: RecordClearance,
    first_exposed_cut: Option<Seq>,
}

/// Snapshot returned by [`Fold::cold_project_assertions`], proving cold and live paths share the
/// exact same transition engine and semantic digest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ColdPermittedProjection {
    pub term: InformationTerm,
    pub permitted_step: u64,
    pub projection_digest: Digest,
    pub entries: Vec<PermittedAssertion>,
    pub coverage: PermittedCoverageSummary,
}

/// Unified incremental & cold fold state enforcing sealed permitted transitions and strict
/// custody-vs-restricted separation (`reviews/sierra-centre-08cdd4e.md`).
pub struct Fold<
    'a,
    E: RawRecordEvaluator,
    A: RestrictedAssessor,
    P: PosingRule,
    C: Fn(&Record) -> RecordClearance,
> {
    evaluator: &'a E,
    assessor: &'a A,
    posing_rule: &'a P,
    term: InformationTerm,
    classify: C,
    live: Live,
    cut: Cut,
    coverage: CoverageState,
    availability: AvailabilityTracker,
    tracked_assertions: Vec<TrackedAssertion>,
    pending_imported_by_writer: BTreeMap<RunId, Vec<usize>>,
    pending_by_available_at: BTreeMap<Seq, Vec<usize>>,
    pending_by_release_key: BTreeMap<String, Vec<usize>>,
    /// Dense monotonic counter incremented ONLY on permitted assertion or coverage transitions!
    permitted_step: u64,
    /// Exposure-order permitted assertion cache (carries full typed `AssertionContent`!).
    permitted_cache: Vec<PermittedAssertion>,
    /// Verifier-boundary custody map: `projected_index -> (raw_seq, exposure_cut, arrival)`.
    permitted_custody: Vec<(Seq, Cut, Option<OccurrenceArrival>)>,
    /// Dense permitted stream mapping (`raw StreamId -> projected_stream_id`).
    permitted_streams: BTreeMap<StreamId, u64>,
    next_permitted_stream_id: u64,
    /// Permitted coverage details per projected stream (projections, windows, checkpoints).
    permitted_stream_projections: BTreeMap<u64, Vec<ProjectionSpec>>,
    permitted_stream_windows: BTreeMap<u64, Vec<TimeWindow>>,
    permitted_stream_checkpoints: BTreeMap<u64, Vec<PermittedCheckpointSummary>>,
    /// Running SHA-256 over `(term, permitted_cache, permitted coverage transitions)`.
    permitted_hasher: Sha256,
    permitted_digest: Digest,
    last_newly_visible_start: usize,
    released_conditions: BTreeMap<String, Seq>,
    posing_proposals: BTreeMap<PosingId, (PosingProposal, u64)>,
    last_obs_wall_ns_by_subject: BTreeMap<SubjectId, u64>,
    clock_bridges: Vec<ClockBridge>,
    next_posing_id: u64,
    dataset: Dataset,
}

/// One authenticated permitted transition emitted by [`Fold::step_record_transition`] and
/// [`PermittedDatasetExporter`], consumed identically by live `desk` and offline
/// `desk dataset export-permitted` (`sierra-centre-a399a10.md` §1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedTransitionBatch {
    pub tape_cut: Cut,
    pub record_wall_ns: u64,
    pub permitted_step: u64,
    pub projection_digest: Digest,
    pub newly_visible: Vec<PermittedAssertion>,
    pub coverage: PermittedCoverageSummary,
    pub clock_bridges: Vec<ClockBridge>,
    pub new_posings: Vec<Posing>,
    pub new_issuances: Vec<PosingIssuance>,
}

/// Streaming exporter stepping a [`Fold`] over any sequence or tape [`Reader`] of [`Record`]s,
/// yielding exact authenticated [`PermittedTransitionBatch`]es one record at a time.
pub struct PermittedDatasetExporter<
    'a,
    E: RawRecordEvaluator,
    A: RestrictedAssessor,
    P: PosingRule,
    C: Fn(&Record) -> RecordClearance,
    I: Iterator<Item = Result<Record, DatasetError>>,
> {
    fold: Fold<'a, E, A, P, C>,
    records: I,
}

impl<
        'a,
        E: RawRecordEvaluator,
        A: RestrictedAssessor,
        P: PosingRule,
        C: Fn(&Record) -> RecordClearance,
        I: Iterator<Item = Result<Record, DatasetError>>,
    > PermittedDatasetExporter<'a, E, A, P, C, I>
{
    pub fn new(fold: Fold<'a, E, A, P, C>, records: I) -> Self {
        PermittedDatasetExporter { fold, records }
    }

    /// Advance the underlying [`Fold`] by one record and emit its authenticated permitted transition.
    pub fn next_transition(&mut self) -> Result<Option<PermittedTransitionBatch>, DatasetError> {
        let Some(rec_res) = self.records.next() else {
            return Ok(None);
        };
        let rec = rec_res?;
        let batch = self.fold.step_record_transition(&rec)?;
        Ok(Some(batch))
    }

    pub fn fold(&self) -> &Fold<'a, E, A, P, C> {
        &self.fold
    }

    pub fn fold_mut(&mut self) -> &mut Fold<'a, E, A, P, C> {
        &mut self.fold
    }

    pub fn into_fold(self) -> Fold<'a, E, A, P, C> {
        self.fold
    }
}

/// Streaming exporter stepping a [`Fold`] directly over a `tape::directory::Reader`, faithfully
/// observing `directory::Next::Marked` drive-sync watermarks and emitting one authenticated
/// [`PermittedTransitionBatch`] per [`Record`]!
pub struct PermittedTapeExporter<
    'a,
    E: RawRecordEvaluator,
    A: RestrictedAssessor,
    P: PosingRule,
    C: Fn(&Record) -> RecordClearance,
> {
    fold: Fold<'a, E, A, P, C>,
    reader: Reader,
}

impl<
        'a,
        E: RawRecordEvaluator,
        A: RestrictedAssessor,
        P: PosingRule,
        C: Fn(&Record) -> RecordClearance,
    > PermittedTapeExporter<'a, E, A, P, C>
{
    pub fn open(fold: Fold<'a, E, A, P, C>, tape_dir: &Path) -> Self {
        PermittedTapeExporter {
            fold,
            reader: Reader::open(tape_dir),
        }
    }

    /// Advance until the next tape [`Record`] (updating `AtReceipt` availability on every `Marked`
    /// item along the way) and return its authenticated [`PermittedTransitionBatch`], or `Ok(None)`
    /// at the current end of the tape.
    pub fn next_transition(&mut self) -> Result<Option<PermittedTransitionBatch>, DatasetError> {
        loop {
            match self.reader.next_item().map_err(|e| DatasetError::Tape {
                detail: e.to_string(),
            })? {
                directory::Next::Record(record) => {
                    let batch = self.fold.step_record_transition(&record)?;
                    return Ok(Some(batch));
                }
                directory::Next::Marked { cut, written } => {
                    let active = self.fold.live.at_receipt();
                    self.fold.availability.observe_mark(cut, written, &active);
                }
                directory::Next::End(_) => return Ok(None),
            }
        }
    }

    pub fn fold(&self) -> &Fold<'a, E, A, P, C> {
        &self.fold
    }

    pub fn fold_mut(&mut self) -> &mut Fold<'a, E, A, P, C> {
        &mut self.fold
    }

    pub fn into_fold(self) -> Fold<'a, E, A, P, C> {
        self.fold
    }
}

fn allow_all_unrestricted(_record: &Record) -> RecordClearance {
    RecordClearance::Permitted
}

fn init_permitted_hasher(term: &InformationTerm) -> (Sha256, Digest) {
    let mut hasher = Sha256::new();
    term.hash_into(&mut hasher);
    let digest = finalize_hasher_clone(&hasher);
    (hasher, digest)
}

fn finalize_hasher_clone(hasher: &Sha256) -> Digest {
    let mut bytes = [0u8; 32];
    bytes.copy_from_slice(&hasher.clone().finalize());
    Digest(bytes)
}

fn hash_str(h: &mut Sha256, s: &str) {
    let len = u64::try_from(s.len()).expect("len fits u64");
    h.update(len.to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_rat(h: &mut Sha256, r: ExactRat) {
    h.update(r.num().to_le_bytes());
    h.update(r.den().to_le_bytes());
}

fn hash_domain(h: &mut Sha256, d: &ClockDomain) {
    match d {
        ClockDomain::HostMonotonic {
            host_boot,
            clock_name,
        } => {
            h.update([0u8]);
            hash_str(h, host_boot);
            hash_str(h, clock_name);
        }
        ClockDomain::HostWallUtc { host } => {
            h.update([1u8]);
            hash_str(h, host);
        }
        ClockDomain::OriginClock { origin, clock_name } => {
            h.update([2u8]);
            hash_str(h, origin);
            hash_str(h, clock_name);
        }
    }
}

fn hash_instant(h: &mut Sha256, inst: &Instant) {
    hash_domain(h, &inst.domain);
    h.update(inst.value_ns.to_le_bytes());
    h.update(inst.precision.quantum_ns().to_le_bytes());
}

fn hash_answer_value(h: &mut Sha256, v: &AnswerValue) {
    match v {
        AnswerValue::Boolean(b) => {
            h.update([0u8, u8::from(*b)]);
        }
        AnswerValue::GradedRational { value, unit } => {
            h.update([1u8]);
            hash_rat(h, *value);
            hash_str(h, unit);
        }
        AnswerValue::Instant(inst) => {
            h.update([2u8]);
            hash_instant(h, inst);
        }
        AnswerValue::Symbol { vocabulary, token } => {
            h.update([3u8]);
            hash_str(h, vocabulary);
            hash_str(h, token);
        }
        AnswerValue::CashCompletionVector(vec) => {
            h.update([4u8]);
            h.update(u64::try_from(vec.len()).expect("len").to_le_bytes());
            for &r in vec {
                hash_rat(h, r);
            }
        }
        AnswerValue::Distribution(entries) => {
            h.update([5u8]);
            h.update(u64::try_from(entries.len()).expect("len").to_le_bytes());
            for (lbl, p) in entries {
                hash_str(h, lbl);
                hash_rat(h, *p);
            }
        }
    }
}

fn hash_projection_spec(h: &mut Sha256, p: &ProjectionSpec) {
    hash_str(h, &p.projection_id);
    h.update(u64::try_from(p.fields.len()).expect("len").to_le_bytes());
    for f in &p.fields {
        hash_str(h, f);
    }
}

fn hash_time_window(h: &mut Sha256, w: &TimeWindow) {
    hash_domain(h, &w.domain);
    h.update(w.start_ns.to_le_bytes());
    h.update(w.end_ns.to_le_bytes());
}

fn hash_checkpoint_summary(h: &mut Sha256, c: &PermittedCheckpointSummary) {
    h.update(c.subscription_id.to_le_bytes());
    h.update(c.first_seq.to_le_bytes());
    h.update(c.last_seq.to_le_bytes());
    h.update(c.frames_observed.to_le_bytes());
    h.update(c.breaks.to_le_bytes());
    h.update(c.unsequenced_frames.to_le_bytes());
    hash_str(h, &c.sequence_law_ref);
    h.update([u8::from(c.licenses_whole)]);
}

fn hash_content(h: &mut Sha256, content: &AssertionContent) {
    match content {
        AssertionContent::Scalar(v) => {
            h.update([0u8]);
            hash_answer_value(h, v);
        }
        AssertionContent::CashCompletion {
            claim_ids,
            world_id,
            payout_vector,
        } => {
            h.update([1u8]);
            h.update(u64::try_from(claim_ids.len()).expect("len").to_le_bytes());
            for c in claim_ids {
                hash_str(h, c);
            }
            hash_str(h, world_id);
            h.update(
                u64::try_from(payout_vector.len())
                    .expect("len")
                    .to_le_bytes(),
            );
            for &r in payout_vector {
                hash_rat(h, r);
            }
        }
        AssertionContent::Settlement {
            method,
            is_preliminary,
            payout,
            unit,
        } => {
            h.update([2u8]);
            hash_str(h, method);
            match is_preliminary {
                None => h.update([0u8]),
                Some(false) => h.update([1u8]),
                Some(true) => h.update([2u8]),
            }
            hash_rat(h, *payout);
            hash_str(h, unit);
        }
        AssertionContent::OrderBookLevel { side, price, size } => {
            h.update([3u8, side.as_tag()]);
            hash_rat(h, *price);
            hash_rat(h, *size);
        }
        AssertionContent::TradePrint {
            price,
            size,
            aggressor_side,
        } => {
            h.update([4u8]);
            hash_rat(h, *price);
            hash_rat(h, *size);
            match aggressor_side {
                None => h.update([0u8]),
                Some(s) => h.update([1u8, s.as_tag()]),
            }
        }
        AssertionContent::CoverageUpdate {
            projection,
            window,
            checkpoint,
        } => {
            h.update([5u8]);
            hash_projection_spec(h, projection);
            hash_time_window(h, window);
            hash_checkpoint_summary(h, checkpoint);
        }
        AssertionContent::ClockBridgeUpdate {
            from_domain,
            to_domain,
            min_offset_ns,
            max_offset_ns,
        } => {
            h.update([6u8]);
            hash_domain(h, from_domain);
            hash_domain(h, to_domain);
            h.update(min_offset_ns.to_le_bytes());
            h.update(max_offset_ns.to_le_bytes());
        }
        AssertionContent::Trigger {
            trigger_kind,
            payload_digest,
        } => {
            h.update([7u8]);
            hash_str(h, trigger_kind);
            h.update(payload_digest.0);
        }
        AssertionContent::StructuredSchema {
            schema_tag,
            canonical_bytes,
        } => {
            h.update([8u8]);
            hash_str(h, schema_tag);
            h.update(
                u64::try_from(canonical_bytes.len())
                    .expect("len")
                    .to_le_bytes(),
            );
            h.update(canonical_bytes);
        }
        AssertionContent::WeightActivationAuthorization {
            bundle_digest,
            authorized_scope,
            authorization_digest,
        } => {
            h.update([9u8]);
            h.update(bundle_digest.0);
            hash_str(h, authorized_scope);
            h.update(authorization_digest.0);
        }
        AssertionContent::TransformAttestation {
            encoder_digest,
            payload_digest,
            output_blocks_digest,
            transform_digest,
        } => {
            h.update([10u8]);
            h.update(encoder_digest.0);
            h.update(payload_digest.0);
            h.update(output_blocks_digest.0);
            h.update(transform_digest.0);
        }
        AssertionContent::SourceBindingAdmission {
            authority,
            source_key,
            version_id,
            payload_digest,
            valid_from,
            valid_until,
            precedence,
        } => {
            h.update([11u8]);
            hash_str(h, authority);
            hash_str(h, source_key);
            hash_str(h, version_id);
            h.update(payload_digest.0);
            match valid_from {
                Some(inst) => {
                    h.update([1u8]);
                    hash_instant(h, inst);
                }
                None => h.update([0u8]),
            }
            match valid_until {
                Some(inst) => {
                    h.update([1u8]);
                    hash_instant(h, inst);
                }
                None => h.update([0u8]),
            }
            h.update(precedence.to_le_bytes());
        }
        AssertionContent::SourceWithdrawal {
            authority,
            source_key,
            version_id,
            reason,
        } => {
            h.update([12u8]);
            hash_str(h, authority);
            hash_str(h, source_key);
            hash_str(h, version_id);
            hash_str(h, reason);
        }
        AssertionContent::SystemOneReply {
            question_digest,
            request_digest,
            reply_digest,
            deployment_id,
            model_version,
            payload_bytes,
        } => {
            h.update([13u8]);
            h.update(question_digest.0);
            h.update(request_digest.0);
            h.update(reply_digest.0);
            hash_str(h, deployment_id);
            hash_str(h, model_version);
            h.update(
                u64::try_from(payload_bytes.len())
                    .expect("len")
                    .to_le_bytes(),
            );
            h.update(payload_bytes);
        }
        AssertionContent::OrderBookSnapshot { bids, asks, unit } => {
            h.update([14u8]);
            hash_str(h, unit);
            h.update(u64::try_from(bids.len()).expect("len").to_le_bytes());
            for &(p, s) in bids {
                hash_rat(h, p);
                hash_rat(h, s);
            }
            h.update(u64::try_from(asks.len()).expect("len").to_le_bytes());
            for &(p, s) in asks {
                hash_rat(h, p);
                hash_rat(h, s);
            }
        }
        AssertionContent::ReferenceQuote {
            value,
            unit,
            metric_kind,
        } => {
            h.update([15u8]);
            hash_rat(h, *value);
            hash_str(h, unit);
            hash_str(h, metric_kind);
        }
        AssertionContent::AccountStatement {
            account_key,
            currency,
            free_cash,
            reserved_cash,
            statement_digest,
        } => {
            h.update([16u8]);
            hash_str(h, account_key);
            hash_str(h, currency);
            hash_rat(h, *free_cash);
            hash_rat(h, *reserved_cash);
            h.update(statement_digest.0);
        }
        AssertionContent::OrderEvent {
            account_key,
            client_order_id,
            venue_order_id,
            instrument_id,
            side,
            limit_price,
            requested_qty,
            filled_qty,
            remaining_qty,
            status,
        } => {
            h.update([17u8]);
            hash_str(h, account_key);
            hash_str(h, client_order_id);
            match venue_order_id {
                Some(vid) => {
                    h.update([1u8]);
                    hash_str(h, vid);
                }
                None => h.update([0u8]),
            }
            hash_str(h, instrument_id);
            hash_str(h, side);
            hash_rat(h, *limit_price);
            hash_rat(h, *requested_qty);
            hash_rat(h, *filled_qty);
            hash_rat(h, *remaining_qty);
            hash_str(h, status);
        }
        AssertionContent::FillPosting {
            account_key,
            client_order_id,
            fill_id,
            instrument_id,
            side,
            fill_price,
            fill_qty,
            fee_charged,
            balance_delta,
            currency,
        } => {
            h.update([18u8]);
            hash_str(h, account_key);
            hash_str(h, client_order_id);
            hash_str(h, fill_id);
            hash_str(h, instrument_id);
            hash_str(h, side);
            hash_rat(h, *fill_price);
            hash_rat(h, *fill_qty);
            hash_rat(h, *fee_charged);
            hash_rat(h, *balance_delta);
            hash_str(h, currency);
        }
        AssertionContent::ForecastIssuance {
            posing_id,
            forecast_id,
            model_bundle_digest,
            scope_id,
            predicted_answer,
            credal_family_digest,
            lineage_digest,
        } => {
            h.update([19u8]);
            h.update(posing_id.0.to_le_bytes());
            h.update(forecast_id.0.to_le_bytes());
            h.update(model_bundle_digest.0);
            hash_str(h, scope_id);
            hash_answer_value(h, predicted_answer);
            h.update(credal_family_digest.0);
            h.update(lineage_digest.0);
        }
        AssertionContent::LawFamilyAtomBound {
            atom_id,
            law_family_digest,
            max_prob_in_admitted_family,
        } => {
            h.update([20u8]);
            hash_str(h, atom_id);
            h.update(law_family_digest.0);
            hash_rat(h, *max_prob_in_admitted_family);
        }
        AssertionContent::ExactCoreVerdict {
            proposal_digest,
            scope_id,
            established,
            verified_lower_bound,
            verified_upper_bound,
            witness_world_id,
            witness_payout_vector,
        } => {
            h.update([21u8]);
            h.update(proposal_digest.0);
            hash_str(h, scope_id);
            h.update([u8::from(*established)]);
            match verified_lower_bound {
                Some(r) => {
                    h.update([1u8]);
                    hash_rat(h, *r);
                }
                None => h.update([0u8]),
            }
            match verified_upper_bound {
                Some(r) => {
                    h.update([1u8]);
                    hash_rat(h, *r);
                }
                None => h.update([0u8]),
            }
            match witness_world_id {
                Some(w) => {
                    h.update([1u8]);
                    hash_str(h, w);
                }
                None => h.update([0u8]),
            }
            h.update(
                u64::try_from(witness_payout_vector.len())
                    .expect("witness vector len fits u64")
                    .to_le_bytes(),
            );
            for &p in witness_payout_vector {
                hash_rat(h, p);
            }
        }
    }
}

/// Commit to EVERY visible semantic field of [`PermittedAssertion`] (`sierra-centre-08cdd4e.md` §1).
fn hash_permitted_entry(h: &mut Sha256, entry: &PermittedAssertion) {
    h.update(b"A");
    h.update(entry.projected_index.to_le_bytes());
    h.update(entry.exposed_at_permitted_step.to_le_bytes());
    hash_str(h, &entry.row_id);
    hash_content(h, &entry.content);
    match &entry.occurrence_id {
        Some(occ) => {
            h.update([1u8]);
            hash_str(h, &occ.authority);
            hash_str(h, &occ.occurrence_key);
        }
        None => h.update([0u8]),
    }
    match &entry.revision_key {
        Some(rev) => {
            h.update([1u8]);
            hash_str(h, rev);
        }
        None => h.update([0u8]),
    }
    match &entry.permitted_source_instant {
        Some(inst) => {
            h.update([1u8]);
            hash_instant(h, inst);
        }
        None => h.update([0u8]),
    }
    hash_str(h, &entry.authority);
    hash_str(h, &entry.target_mechanism_writer);
    h.update([entry.force().as_tag(), entry.stratum.as_tag()]);
    h.update(
        u64::try_from(entry.lineage.len())
            .expect("len")
            .to_le_bytes(),
    );
    for item in &entry.lineage {
        hash_str(h, item);
    }
    hash_str(h, &entry.subject.namespace);
    hash_str(h, &entry.subject.key);
    match &entry.releases_condition {
        Some(rel) => {
            h.update([1u8]);
            hash_str(h, rel);
        }
        None => h.update([0u8]),
    }
}

impl<'a, E: RawRecordEvaluator, A: RestrictedAssessor, P: PosingRule>
    Fold<'a, E, A, P, fn(&Record) -> RecordClearance>
{
    /// Construct an **unrestricted** fold (`InformationTerm::Unrestricted` ONLY).
    ///
    /// It is impossible to pass a restricted `InformationTerm` with `allow_all`!
    pub fn unrestricted(evaluator: &'a E, assessor: &'a A, posing_rule: &'a P) -> Self {
        Self::build_internal(
            evaluator,
            assessor,
            posing_rule,
            InformationTerm::Unrestricted,
            allow_all_unrestricted,
        )
    }
}

impl<
        'a,
        E: RawRecordEvaluator,
        A: RestrictedAssessor,
        P: PosingRule,
        C: Fn(&Record) -> RecordClearance,
    > Fold<'a, E, A, P, C>
{
    /// Construct a **restricted** fold bound to an `InformationTerm::Restricted` and an explicit
    /// clearance classifier (`reviews/sierra-centre-08cdd4e.md` §2).
    ///
    /// Refuses `InformationTerm::Unrestricted` so restricted and unrestricted construction never mix.
    pub fn restricted(
        evaluator: &'a E,
        assessor: &'a A,
        posing_rule: &'a P,
        term: InformationTerm,
        classify: C,
    ) -> Result<Self, DatasetError> {
        if !term.is_restricted() {
            return Err(DatasetError::ContractViolation {
                detail: "Fold::restricted requires InformationTerm::Restricted; use Fold::unrestricted for unrestricted folds".to_owned(),
            });
        }
        Ok(Self::build_internal(
            evaluator,
            assessor,
            posing_rule,
            term,
            classify,
        ))
    }

    fn build_internal(
        evaluator: &'a E,
        assessor: &'a A,
        posing_rule: &'a P,
        term: InformationTerm,
        classify: C,
    ) -> Self {
        let proj_digest = term.term_digest();
        let dataset = Dataset::new(
            evaluator.version_digest(),
            posing_rule.rule_digest(),
            proj_digest,
        );
        let (permitted_hasher, permitted_digest) = init_permitted_hasher(&term);
        Fold {
            evaluator,
            assessor,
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
            permitted_stream_projections: BTreeMap::new(),
            permitted_stream_windows: BTreeMap::new(),
            permitted_stream_checkpoints: BTreeMap::new(),
            permitted_hasher,
            permitted_digest,
            last_newly_visible_start: 0,
            released_conditions: BTreeMap::new(),
            posing_proposals: BTreeMap::new(),
            last_obs_wall_ns_by_subject: BTreeMap::new(),
            clock_bridges: Vec::new(),
            next_posing_id: 1,
            dataset,
        }
    }

    /// Cold from-scratch projection executing the **exact same single transition engine** as
    /// incremental `Fold` over an authenticated prefix `records_through_cut`!
    pub fn cold_project_assertions(
        evaluator: &'a E,
        assessor: &'a A,
        posing_rule: &'a P,
        term: InformationTerm,
        classify: C,
        raw_tape_cut: Cut,
        records_through_cut: &[Record],
    ) -> Result<ColdPermittedProjection, DatasetError> {
        let mut fold = Self::build_internal(evaluator, assessor, posing_rule, term, classify);
        for rec in records_through_cut {
            fold.step_record(rec)?;
        }
        if fold.cut() != raw_tape_cut {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "cold_project_assertions cut mismatch: authenticated ({}, {}), expected ({}, {})",
                    fold.cut().next.0,
                    fold.cut().digest,
                    raw_tape_cut.next.0,
                    raw_tape_cut.digest
                ),
            });
        }
        let coverage = fold.permitted_coverage_summary();
        Ok(ColdPermittedProjection {
            term: fold.term,
            permitted_step: fold.permitted_step,
            projection_digest: fold.permitted_digest,
            entries: fold.permitted_cache,
            coverage,
        })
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

    /// Borrow the sealed authenticated usable & permitted assertion view directly.
    pub fn permitted_view(&self) -> PermittedAssertionView<'_> {
        PermittedAssertionView::new(
            &self.term,
            self.permitted_step,
            self.permitted_digest,
            &self.permitted_cache,
            self.last_newly_visible_start,
        )
    }

    /// Record a licensed coverage transition (`ProjectionSpec`, `TimeWindow`,
    /// `PermittedCheckpointSummary`) on a permitted stream (`reviews/sierra-centre-08cdd4e.md` §1).
    ///
    /// Advances `permitted_step` and commits the coverage update into `projection_digest` so a
    /// coverage change is reflected as a real permitted transition even when ordinary assertions
    /// are unchanged!
    pub fn record_permitted_coverage_transition(
        &mut self,
        stream: StreamId,
        keep_class: KeepClass,
        projection: ProjectionSpec,
        window: TimeWindow,
        checkpoint: PermittedCheckpointSummary,
    ) -> Result<u64, DatasetError> {
        let Some(&psid) = self.permitted_streams.get(&stream) else {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "stream {} is not a permitted stream under the active InformationTerm",
                    stream.0 .0
                ),
            });
        };
        if let Some(cov) = self.coverage.streams.get_mut(&stream) {
            cov.keep_class = keep_class;
        }
        self.permitted_step += 1;
        let step = self.permitted_step;
        self.permitted_hasher.update(b"C");
        self.permitted_hasher.update(step.to_le_bytes());
        self.permitted_hasher.update(psid.to_le_bytes());
        hash_projection_spec(&mut self.permitted_hasher, &projection);
        hash_time_window(&mut self.permitted_hasher, &window);
        hash_checkpoint_summary(&mut self.permitted_hasher, &checkpoint);
        self.permitted_digest = finalize_hasher_clone(&self.permitted_hasher);

        self.permitted_stream_projections
            .entry(psid)
            .or_default()
            .push(projection);
        self.permitted_stream_windows
            .entry(psid)
            .or_default()
            .push(window);
        self.permitted_stream_checkpoints
            .entry(psid)
            .or_default()
            .push(checkpoint);
        Ok(step)
    }

    /// Build the custody-free coverage summary carrying full licensed `(ProjectionSpec, TimeWindow,
    /// PermittedCheckpointSummary)` evidence for permitted streams only.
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
                streams.push(PermittedStreamCoverage {
                    projected_stream_id: psid,
                    origin: cov.origin.clone(),
                    channel: cov.channel.clone(),
                    keep_class: cov.keep_class.clone(),
                    has_attested_basis,
                    licensed_projections: match self.permitted_stream_projections.get(&psid) {
                        Some(v) => v.clone(),
                        None => Vec::new(),
                    },
                    licensed_windows: match self.permitted_stream_windows.get(&psid) {
                        Some(v) => v.clone(),
                        None => Vec::new(),
                    },
                    licensed_checkpoints: match self.permitted_stream_checkpoints.get(&psid) {
                        Some(v) => v.clone(),
                        None => Vec::new(),
                    },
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

    pub fn clock_bridges(&self) -> &[ClockBridge] {
        &self.clock_bridges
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
                    "assessor cited out-of-range projected_index {projected_idx} (len={})",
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
                    "assessor cited out-of-range projected_index {projected_idx} (len={})",
                    self.permitted_custody.len()
                ),
            })
    }

    /// Advance the fold atomically in O(1) amortized using the unified 2-phase causal batch pass
    /// (identical to cold `project_permitted_prefix` even on simultaneous imported flushes!).
    pub fn step_record(&mut self, record: &Record) -> Result<(), DatasetError> {
        let _ = self.step_record_transition(record)?;
        Ok(())
    }

    /// Advance the fold atomically and return the exact authenticated [`PermittedTransitionBatch`]
    /// emitted on this step (consumed identically by live `desk` and `desk dataset export-permitted`!).
    pub fn step_record_transition(
        &mut self,
        record: &Record,
    ) -> Result<PermittedTransitionBatch, DatasetError> {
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
            // Sierra a399a10 §2 + LCF Rules 2-3: `What::Began` and non-constitutive assertions can
            // NEVER establish a WeightBundle activation authorization, semantic-block transform
            // attestation, or recorded live forecast issuance!
            if matches!(
                a.content,
                AssertionContent::WeightActivationAuthorization { .. }
                    | AssertionContent::TransformAttestation { .. }
                    | AssertionContent::ForecastIssuance { .. }
                    | AssertionContent::LawFamilyAtomBound { .. }
            ) {
                if matches!(record.what, What::Began(_)) {
                    return Err(DatasetError::ContractViolation {
                        detail: format!(
                            "What::Began record at seq {} cannot establish a WeightActivationAuthorization, TransformAttestation, ForecastIssuance, or LawFamilyAtomBound",
                            record.seq.0
                        ),
                    });
                }
                if a.force() != AssertionForce::Constitutive {
                    return Err(DatasetError::ContractViolation {
                        detail: format!(
                            "assertion at seq {} requires Constitutive writer force to establish authorization, transform attestation, recorded forecast issuance, or law-family atom bound",
                            record.seq.0
                        ),
                    });
                }
            }
            tentative_new_tracked.push(TrackedAssertion {
                writer: writer_id,
                writer_is_imported,
                assertion: a,
                clearance: clearance.clone(),
                first_exposed_cut: None,
            });
        }

        // Gather newly usable candidates in receipt order:
        let mut awakened_usable: BTreeSet<usize> = BTreeSet::new();
        if let Some((marked_run, _)) = newly_marked {
            if let Some(indices) = self.pending_imported_by_writer.get(&marked_run) {
                awakened_usable.extend(indices.iter().copied());
            }
        }
        for (_, indices) in self.pending_by_available_at.range(..=next_cut.next) {
            awakened_usable.extend(indices.iter().copied());
        }

        // Unified 2-phase causal batch pass (matching `permission::project_permitted_prefix`!):
        // Phase A: walk newly usable items (`awakened_usable` then `tentative_new_tracked`).
        //          - If `Permitted` (or already released BEFORE this batch): emit immediately AND
        //            collect any `releases_condition` into `newly_released` / `release_queue`.
        //          - If `BarredUntilReleased { release_key }` and NOT released before this batch:
        //            hold in `batch_deferred_barred[release_key]` so Phase B appends it AFTER
        //            Phase A's permitted items (matching cold projection on `[B, release(B), A]`!).
        let next_permitted_step = self.permitted_step + 1;
        let mut newly_exposed_pending: Vec<usize> = Vec::new();
        let mut newly_exposed_pending_seen: BTreeSet<usize> = BTreeSet::new();
        let mut newly_exposed_new: Vec<usize> = Vec::new();
        let mut newly_exposed_new_seen: BTreeSet<usize> = BTreeSet::new();
        let mut newly_exposed_entries: Vec<PermittedAssertion> = Vec::new();
        let mut newly_exposed_custody: Vec<(Seq, Cut, Option<OccurrenceArrival>)> = Vec::new();
        let mut next_proj_idx =
            u64::try_from(self.permitted_cache.len()).expect("permitted_cache len fits u64");

        let mut newly_released: BTreeMap<String, Seq> = BTreeMap::new();
        let mut release_queue: Vec<String> = Vec::new();
        // Deferred barred items that became USABLE in this same batch (either existing pending or new):
        let mut batch_deferred_pending: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut batch_deferred_new: BTreeMap<String, Vec<usize>> = BTreeMap::new();

        let push_entry =
            |a: &EstablishedAssertion,
             next_proj_idx: &mut u64,
             entries: &mut Vec<PermittedAssertion>,
             custody: &mut Vec<(Seq, Cut, Option<OccurrenceArrival>)>| {
                entries.push(PermittedAssertion::from_established(
                    *next_proj_idx,
                    next_permitted_step,
                    a,
                ));
                custody.push((a.record_seq, next_cut, a.arrival.clone()));
                *next_proj_idx += 1;
            };

        // Phase A.1: newly usable pending items from prior records (in ascending index order)
        for &idx in &awakened_usable {
            let tracked = &self.tracked_assertions[idx];
            if tracked.first_exposed_cut.is_some()
                || !Self::is_tracked_usable_with_delta(
                    tracked,
                    next_cut,
                    &self.availability,
                    newly_marked,
                )
            {
                continue;
            }
            match &tracked.clearance {
                RecordClearance::Permitted => {
                    newly_exposed_pending.push(idx);
                    newly_exposed_pending_seen.insert(idx);
                    push_entry(
                        &tracked.assertion,
                        &mut next_proj_idx,
                        &mut newly_exposed_entries,
                        &mut newly_exposed_custody,
                    );
                    if let Some(ref rel) = tracked.assertion.releases_condition {
                        if !self.released_conditions.contains_key(rel)
                            && !newly_released.contains_key(rel)
                        {
                            newly_released.insert(rel.clone(), next_cut.next);
                            release_queue.push(rel.clone());
                        }
                    }
                }
                RecordClearance::BarredUntilReleased { release_key } => {
                    if self
                        .released_conditions
                        .get(release_key)
                        .is_some_and(|&s| s <= next_cut.next)
                    {
                        newly_exposed_pending.push(idx);
                        newly_exposed_pending_seen.insert(idx);
                        push_entry(
                            &tracked.assertion,
                            &mut next_proj_idx,
                            &mut newly_exposed_entries,
                            &mut newly_exposed_custody,
                        );
                    } else {
                        batch_deferred_pending
                            .entry(release_key.clone())
                            .or_default()
                            .push(idx);
                    }
                }
            }
        }

        // Phase A.2: newly usable items from THIS record
        for (offset, tracked) in tentative_new_tracked.iter().enumerate() {
            if !Self::is_tracked_usable_with_delta(
                tracked,
                next_cut,
                &self.availability,
                newly_marked,
            ) {
                continue;
            }
            match &tracked.clearance {
                RecordClearance::Permitted => {
                    newly_exposed_new.push(offset);
                    newly_exposed_new_seen.insert(offset);
                    push_entry(
                        &tracked.assertion,
                        &mut next_proj_idx,
                        &mut newly_exposed_entries,
                        &mut newly_exposed_custody,
                    );
                    if let Some(ref rel) = tracked.assertion.releases_condition {
                        if !self.released_conditions.contains_key(rel)
                            && !newly_released.contains_key(rel)
                        {
                            newly_released.insert(rel.clone(), next_cut.next);
                            release_queue.push(rel.clone());
                        }
                    }
                }
                RecordClearance::BarredUntilReleased { release_key } => {
                    if self
                        .released_conditions
                        .get(release_key)
                        .is_some_and(|&s| s <= next_cut.next)
                    {
                        newly_exposed_new.push(offset);
                        newly_exposed_new_seen.insert(offset);
                        push_entry(
                            &tracked.assertion,
                            &mut next_proj_idx,
                            &mut newly_exposed_entries,
                            &mut newly_exposed_custody,
                        );
                    } else {
                        batch_deferred_new
                            .entry(release_key.clone())
                            .or_default()
                            .push(offset);
                    }
                }
            }
        }

        // Phase B (fixed-point): drain every release key established in Phase A, appending all
        // newly unlocked barred items (already-usable prior pending, batch-deferred prior pending,
        // and batch-deferred new) AFTER Phase A's permitted items!
        let mut q_head = 0usize;
        while q_head < release_queue.len() {
            let rel_key = release_queue[q_head].clone();
            q_head += 1;
            let mut unlocked_pending: BTreeSet<usize> = BTreeSet::new();
            if let Some(indices) = self.pending_by_release_key.get(&rel_key) {
                unlocked_pending.extend(indices.iter().copied());
            }
            if let Some(indices) = batch_deferred_pending.remove(&rel_key) {
                unlocked_pending.extend(indices);
            }
            for idx in unlocked_pending {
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
                    if let Some(ref chained) = tracked.assertion.releases_condition {
                        if !self.released_conditions.contains_key(chained)
                            && !newly_released.contains_key(chained)
                        {
                            newly_released.insert(chained.clone(), next_cut.next);
                            release_queue.push(chained.clone());
                        }
                    }
                }
            }
            if let Some(offsets) = batch_deferred_new.remove(&rel_key) {
                for offset in offsets {
                    if newly_exposed_new_seen.contains(&offset) {
                        continue;
                    }
                    let tracked = &tentative_new_tracked[offset];
                    newly_exposed_new.push(offset);
                    newly_exposed_new_seen.insert(offset);
                    push_entry(
                        &tracked.assertion,
                        &mut next_proj_idx,
                        &mut newly_exposed_entries,
                        &mut newly_exposed_custody,
                    );
                    if let Some(ref chained) = tracked.assertion.releases_condition {
                        if !self.released_conditions.contains_key(chained)
                            && !newly_released.contains_key(chained)
                        {
                            newly_released.insert(chained.clone(), next_cut.next);
                            release_queue.push(chained.clone());
                        }
                    }
                }
            }
        }

        // Phase 1b: Validate any newly exposed constitutive authorizations, transform attestations,
        // or recorded forecast issuances BEFORE mutating state (preserving O(Δ) atomic rollback!).
        let mut validated_auths: Vec<RecordedAuthorization> = Vec::new();
        let mut validated_transforms: Vec<RecordedTransformAttestation> = Vec::new();
        let mut validated_forecasts: Vec<RecordedForecastStatement> = Vec::new();
        let mut validated_law_atoms: Vec<RecordedLawAtomBound> = Vec::new();
        let mut batch_auth_seqs: BTreeMap<Seq, RecordedAuthorization> = BTreeMap::new();
        let mut batch_transform_seqs: BTreeMap<Seq, RecordedTransformAttestation> = BTreeMap::new();
        let mut batch_forecast_seqs: BTreeMap<Seq, RecordedForecastStatement> = BTreeMap::new();
        let mut batch_law_atom_seqs: BTreeMap<Seq, RecordedLawAtomBound> = BTreeMap::new();
        let mut batch_law_atom_ids: BTreeMap<String, (Digest, ExactRat)> = BTreeMap::new();
        let mut batch_transform_map: BTreeMap<([u8; 32], [u8; 32]), Digest> = BTreeMap::new();
        for (entry, &(ev_seq, _, _)) in newly_exposed_entries
            .iter()
            .zip(newly_exposed_custody.iter())
        {
            match &entry.content {
                AssertionContent::WeightActivationAuthorization {
                    bundle_digest,
                    authorized_scope,
                    authorization_digest,
                } => {
                    let auth = RecordedAuthorization {
                        record_seq: ev_seq,
                        recorded_at_cut: next_cut,
                        authority: entry.authority.clone(),
                        bundle_digest: *bundle_digest,
                        authorized_scope: authorized_scope.clone(),
                        authorization_digest: *authorization_digest,
                    };
                    self.dataset.validate_recorded_authorization(&auth)?;
                    if let Some(prev) = batch_auth_seqs.get(&ev_seq) {
                        if prev != &auth {
                            return Err(DatasetError::ContractViolation {
                                detail: format!(
                                    "conflicting RecordedAuthorization in same step at seq {}",
                                    ev_seq.0
                                ),
                            });
                        }
                    } else {
                        batch_auth_seqs.insert(ev_seq, auth.clone());
                        validated_auths.push(auth);
                    }
                }
                AssertionContent::TransformAttestation {
                    encoder_digest,
                    payload_digest,
                    output_blocks_digest,
                    transform_digest,
                } => {
                    let att = RecordedTransformAttestation {
                        record_seq: ev_seq,
                        recorded_at_cut: next_cut,
                        authority: entry.authority.clone(),
                        encoder_digest: *encoder_digest,
                        payload_digest: *payload_digest,
                        output_blocks_digest: *output_blocks_digest,
                        transform_digest: *transform_digest,
                    };
                    self.dataset.validate_recorded_transform(&att)?;
                    if let Some(prev) = batch_transform_seqs.get(&ev_seq) {
                        if prev != &att {
                            return Err(DatasetError::ContractViolation {
                                detail: format!(
                                    "conflicting RecordedTransformAttestation in same step at seq {}",
                                    ev_seq.0
                                ),
                            });
                        }
                    }
                    let key = (encoder_digest.0, payload_digest.0);
                    if let Some(&prev_out) = batch_transform_map.get(&key) {
                        if prev_out != *output_blocks_digest {
                            return Err(DatasetError::ContractViolation {
                                detail: format!(
                                    "conflicting semantic-block transform in same step for encoder {} on payload {}",
                                    encoder_digest, payload_digest
                                ),
                            });
                        }
                    } else {
                        batch_transform_map.insert(key, *output_blocks_digest);
                    }
                    if let std::collections::btree_map::Entry::Vacant(e) =
                        batch_transform_seqs.entry(ev_seq)
                    {
                        e.insert(att.clone());
                        validated_transforms.push(att);
                    }
                }
                AssertionContent::ForecastIssuance {
                    posing_id,
                    forecast_id,
                    model_bundle_digest,
                    scope_id,
                    predicted_answer,
                    credal_family_digest,
                    lineage_digest,
                } => {
                    let stmt = RecordedForecastStatement {
                        record_seq: ev_seq,
                        recorded_at_cut: next_cut,
                        authority: entry.authority.clone(),
                        posing_id: *posing_id,
                        forecast_id: *forecast_id,
                        model_bundle_digest: *model_bundle_digest,
                        scope_id: scope_id.clone(),
                        predicted_answer: predicted_answer.clone(),
                        credal_family_digest: *credal_family_digest,
                        lineage_digest: *lineage_digest,
                    };
                    self.dataset.validate_recorded_forecast_statement(&stmt)?;
                    if let Some(prev) = batch_forecast_seqs.get(&ev_seq) {
                        if prev != &stmt {
                            return Err(DatasetError::ContractViolation {
                                detail: format!(
                                    "conflicting RecordedForecastStatement in same step at seq {}",
                                    ev_seq.0
                                ),
                            });
                        }
                    } else {
                        batch_forecast_seqs.insert(ev_seq, stmt.clone());
                        validated_forecasts.push(stmt);
                    }
                }
                AssertionContent::LawFamilyAtomBound {
                    atom_id,
                    law_family_digest,
                    max_prob_in_admitted_family,
                } => {
                    let atom = RecordedLawAtomBound {
                        record_seq: ev_seq,
                        recorded_at_cut: next_cut,
                        authority: entry.authority.clone(),
                        atom_id: atom_id.clone(),
                        law_family_digest: *law_family_digest,
                        max_prob_in_admitted_family: *max_prob_in_admitted_family,
                    };
                    self.dataset.validate_recorded_law_atom(&atom)?;
                    if let Some(prev) = batch_law_atom_seqs.get(&ev_seq) {
                        if prev != &atom {
                            return Err(DatasetError::ContractViolation {
                                detail: format!(
                                    "conflicting RecordedLawAtomBound in same step at seq {}",
                                    ev_seq.0
                                ),
                            });
                        }
                    }
                    if let Some(&(prev_fam, prev_prob)) = batch_law_atom_ids.get(atom_id) {
                        if prev_fam != *law_family_digest
                            || prev_prob != *max_prob_in_admitted_family
                        {
                            return Err(DatasetError::ContractViolation {
                                detail: format!(
                                    "conflicting RecordedLawAtomBound in same step for atom `{atom_id}`"
                                ),
                            });
                        }
                    } else {
                        batch_law_atom_ids.insert(
                            atom_id.clone(),
                            (*law_family_digest, *max_prob_in_admitted_family),
                        );
                    }
                    if let std::collections::btree_map::Entry::Vacant(e) =
                        batch_law_atom_seqs.entry(ev_seq)
                    {
                        e.insert(atom.clone());
                        validated_law_atoms.push(atom);
                    }
                }
                AssertionContent::Scalar(_)
                | AssertionContent::CashCompletion { .. }
                | AssertionContent::Settlement { .. }
                | AssertionContent::OrderBookLevel { .. }
                | AssertionContent::TradePrint { .. }
                | AssertionContent::CoverageUpdate { .. }
                | AssertionContent::ClockBridgeUpdate { .. }
                | AssertionContent::Trigger { .. }
                | AssertionContent::StructuredSchema { .. }
                | AssertionContent::SourceBindingAdmission { .. }
                | AssertionContent::SourceWithdrawal { .. }
                | AssertionContent::SystemOneReply { .. }
                | AssertionContent::OrderBookSnapshot { .. }
                | AssertionContent::ReferenceQuote { .. }
                | AssertionContent::AccountStatement { .. }
                | AssertionContent::OrderEvent { .. }
                | AssertionContent::FillPosting { .. }
                | AssertionContent::ExactCoreVerdict { .. } => {}
            }
        }

        // Invoke `PosingRule::propose_posings` ONLY when a permitted transition actually occurred!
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
                            // Bind custody `input_cut` and physical `act_seq` strictly at custody!
                            let bound: Vec<Posing> = props
                                .iter()
                                .map(|p| Posing {
                                    id: p.id,
                                    query: p.query.clone(),
                                    input_cut: next_cut,
                                    version_rule: p.version_rule.clone(),
                                    posing_rule_id: p.posing_rule_id.clone(),
                                    posing_rule_version: p.posing_rule_version.clone(),
                                    desk_action: p.desk_action.as_ref().map(|da| {
                                        DeskActionAttribution {
                                            action_key: da.action_key.clone(),
                                            policy_key: da.policy_key.clone(),
                                            policy_support_summary: da
                                                .policy_support_summary
                                                .clone(),
                                            act_seq: record.seq,
                                        }
                                    }),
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

        // Phase 2 (infallible commit): commit all state in place!
        if let Some(h) = tentative_hasher {
            self.permitted_step = next_permitted_step;
            self.permitted_hasher = h;
            self.permitted_digest = tentative_digest;
            self.last_newly_visible_start = orig_cache_len;
            // Natively replay recorded CoverageUpdate & ClockBridgeUpdate assertions directly
            // inside the shared permitted transition so live & cold reconstruction agree bit-for-bit
            // (`sierra-centre-c1ddd7d.md` §3)!
            let record_psid = match &record.what {
                What::Received { stream, .. } | What::Sent { stream, .. } => {
                    match self.permitted_streams.get(stream) {
                        Some(&psid) => psid,
                        None => 0,
                    }
                }
                What::Began(_)
                | What::Stopped { .. }
                | What::Opened(_)
                | What::Ended { .. }
                | What::Stated { .. } => 0,
            };
            for (entry, &(ev_seq, _, _)) in self.permitted_cache[orig_cache_len..]
                .iter()
                .zip(newly_exposed_custody.iter())
            {
                match &entry.content {
                    AssertionContent::CoverageUpdate {
                        projection,
                        window,
                        checkpoint,
                    } => {
                        self.permitted_stream_projections
                            .entry(record_psid)
                            .or_default()
                            .push(projection.clone());
                        self.permitted_stream_windows
                            .entry(record_psid)
                            .or_default()
                            .push(window.clone());
                        self.permitted_stream_checkpoints
                            .entry(record_psid)
                            .or_default()
                            .push(checkpoint.clone());
                    }
                    AssertionContent::ClockBridgeUpdate {
                        from_domain,
                        to_domain,
                        min_offset_ns,
                        max_offset_ns,
                    } => {
                        self.clock_bridges.push(ClockBridge {
                            from_domain: from_domain.clone(),
                            to_domain: to_domain.clone(),
                            min_offset_ns: *min_offset_ns,
                            max_offset_ns: *max_offset_ns,
                            evidence_seqs: vec![ev_seq],
                        });
                    }
                    AssertionContent::Scalar(_)
                    | AssertionContent::CashCompletion { .. }
                    | AssertionContent::Settlement { .. }
                    | AssertionContent::OrderBookLevel { .. }
                    | AssertionContent::TradePrint { .. }
                    | AssertionContent::Trigger { .. }
                    | AssertionContent::StructuredSchema { .. }
                    | AssertionContent::WeightActivationAuthorization { .. }
                    | AssertionContent::TransformAttestation { .. }
                    | AssertionContent::SourceBindingAdmission { .. }
                    | AssertionContent::SourceWithdrawal { .. }
                    | AssertionContent::SystemOneReply { .. }
                    | AssertionContent::OrderBookSnapshot { .. }
                    | AssertionContent::ReferenceQuote { .. }
                    | AssertionContent::AccountStatement { .. }
                    | AssertionContent::OrderEvent { .. }
                    | AssertionContent::FillPosting { .. }
                    | AssertionContent::ForecastIssuance { .. }
                    | AssertionContent::LawFamilyAtomBound { .. }
                    | AssertionContent::ExactCoreVerdict { .. } => {}
                }
            }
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
        for auth in validated_auths {
            self.dataset.insert_recorded_authorization(auth);
        }
        for att in validated_transforms {
            self.dataset.insert_recorded_transform(att);
        }
        for stmt in validated_forecasts {
            self.dataset.insert_recorded_forecast_statement(stmt);
        }
        for atom in validated_law_atoms {
            self.dataset.insert_recorded_law_atom(atom);
        }
        let mut new_issuances = Vec::with_capacity(new_posings.len());
        let mut emitted_posings = Vec::with_capacity(new_posings.len());
        for (prop, bound) in proposals.into_iter().zip(new_posings) {
            let last_obs = bound
                .query
                .subjects
                .first()
                .and_then(|s| self.last_obs_wall_ns_by_subject.get(s).copied())
                .filter(|&obs_ns| obs_ns <= record.at.wall_ns);
            self.posing_proposals
                .insert(prop.id, (prop, self.permitted_step));
            let pid = bound.id;
            self.dataset
                .add_posing(bound.clone())
                .expect("pre-validated posing batch cannot fail");
            let issuance = PosingIssuance::verified_on(
                &self.dataset,
                pid,
                next_cut,
                self.permitted_step,
                record.at.wall_ns,
                last_obs,
            )
            .expect("freshly inserted posing at next_cut always yields valid issuance");
            new_issuances.push(issuance);
            emitted_posings.push(bound);
        }
        if has_permitted_transition {
            for entry in &self.permitted_cache[orig_cache_len..] {
                self.last_obs_wall_ns_by_subject
                    .insert(entry.subject.clone(), record.at.wall_ns);
            }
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
        for (offset, mut tracked) in tentative_new_tracked.into_iter().enumerate() {
            let full_idx = base_tracked_idx + offset;
            if newly_exposed_new_seen.contains(&offset) {
                tracked.first_exposed_cut = Some(next_cut.next);
                self.tracked_assertions.push(tracked);
            } else {
                self.tracked_assertions.push(tracked);
                self.register_pending(full_idx);
            }
        }

        self.next_posing_id = tentative_next_id;
        let newly_visible = if has_permitted_transition {
            self.permitted_cache[orig_cache_len..].to_vec()
        } else {
            Vec::new()
        };
        let coverage = self.permitted_coverage_summary();
        Ok(PermittedTransitionBatch {
            tape_cut: next_cut,
            record_wall_ns: record.at.wall_ns,
            permitted_step: self.permitted_step,
            projection_digest: self.permitted_digest,
            newly_visible,
            coverage,
            clock_bridges: self.clock_bridges.clone(),
            new_posings: emitted_posings,
            new_issuances,
        })
    }

    /// Evaluate and record an immutable [`Assessment`] for `posing_id` at the current fold cut
    /// via the strictly separated [`RestrictedAssessor`] capability!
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
            self.assessor
                .assess_posing(&proposal, posing_step, &view, &permitted_coverage)?
        };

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

pub fn assert_no_posing_erased(
    earlier: &Dataset,
    later: &Dataset,
    at_seq: Seq,
) -> Result<(), DatasetError> {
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
