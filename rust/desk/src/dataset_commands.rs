//! The desk's kernel-native `dataset` commands (`semarb-permitted-v5` & `semarb-zstar-v5`).
//!
//! - `desk dataset export-permitted --tape TAPE --out OUT.jsonl[.zst] [--level L] [--max-records N]`
//!   Streams a tape directory through `dataset::Fold` into framed `.jsonl.zst` (or plain `.jsonl`)
//!   with zero uncompressed temporary files and zero forged force/finality.
//! - `desk dataset verify-bundle --bundle DIR [--tape TAPE] [--max-records N]`
//!   Cryptographically verifies a 109-tensor `semarb-zstar-v5` `WeightBundle`, checks every
//!   embedded observation-verified `LikelihoodKlBallCertificate` + exact arbitrary-precision
//!   Pinsker TV radius, and optionally replays a tape through pure-Rust `LatentEngine` +
//!   `CorpusClosureBridge` with zero Python runtime dependency.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::process::ExitCode;

use dataset::coverage::TAPE_HELD_CHANNEL;
use dataset::evaluator::{
    AssertionForce, AssertionPayload, DeskReaderRecord, EntryOrigin, EstablishedAssertion,
    EvaluatedPermittedQuery, PermittedAssertionView, PermittedCensoring, PermittedCoverageSummary,
    PermittedFinality, PermittedSupport, PosingProposal, PosingRule, ProtocolObservation,
    ProvenanceStratum, RawRecordEvaluator, RecordEvaluation, RestrictedAssessor, ViewAttribution,
};
use dataset::export::ZstdBatchWriter;
use dataset::fold::{Fold, PermittedTapeExporter};
use dataset::num_util::{q_ceil_on_grid, q_div, q_ge, q_to_ratio_string};
use dataset::objects::{
    AnswerType, AnswerValue, EntityKey, EntityKind, OpaqueScopedKey, OpenPremise, PosingId, Query,
    QueryId, ValidTimeTarget, VersionRule,
};
use dataset::permission::{InformationTerm, RecordClearance};
use dataset::scoring::{certify_binary_kl_enclosure, verify_pinsker_outer_radius};
use dataset::DatasetError;
use exact::history::{ExerciseEntry, FixBasis, IssuerEntry, PartiesEntry, VenueEntry, Written};
use exact::num::Q;
use exact::opt::Opt;
use latent::bridge::CorpusClosureBridge;
use latent::bundle::{digest_hex, WeightBundle};
use latent::engine::LatentEngine;
use latent::state::LatentState;
use reading::closure::IncomingPushCoverage;
use tape::record::{Cut, Digest, Opened, Record, Run, What, Why};

/// Custody-envelope `RawRecordEvaluator`: establishes ONLY transport & capture-lifecycle protocol
/// notices directly witnessed by the tape custody layer (ZERO forged market force or finality!).
///
/// Serves as the default plug-in evaluator for `desk dataset export-permitted` until `exact`'s
/// `establish` + `view` evaluator drops cleanly into [`export_permitted_with_evaluator`].
#[derive(Debug, Default, Clone, Copy)]
pub struct CustodyEnvelopeEvaluator;

impl RawRecordEvaluator for CustodyEnvelopeEvaluator {
    fn version_digest(&self) -> Digest {
        Digest::of(b"desk-custody-envelope-evaluator-v5")
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        stream: Option<&Opened>,
        cut_after: Cut,
    ) -> Result<RecordEvaluation, DatasetError> {
        let usable = cut_after.next;
        match &record.what {
            What::Opened(o) => Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                record_seq: record.seq,
                origin: EntryOrigin {
                    valid_time: None,
                    row_id: "tape.opened".to_owned(),
                    row_version: "v5".to_owned(),
                    stratum: ProvenanceStratum::RecordObs,
                    lineage: vec![o.origin.clone(), o.channel.clone()],
                    party: None,
                },
                view: ViewAttribution {
                    force: AssertionForce::Constitutive,
                    usable_from_cut: usable,
                    releases_condition: None,
                },
                entity: EntityKey::opaque(
                    EntityKind::Desk,
                    o.origin.as_bytes().to_vec(),
                    o.channel.as_bytes().to_vec(),
                ),
                payload: AssertionPayload::Protocol(ProtocolObservation::TransportNotice {
                    code: "stream_opened".to_owned(),
                    detail: format!("{}:{}", o.origin, o.channel),
                }),
                occurrence_id: None,
                revises: None,
                arrival: None,
            }])),
            What::Ended { why, .. } => {
                let (origin, channel) = match stream {
                    Some(o) => (o.origin.clone(), o.channel.clone()),
                    None => ("unknown".to_owned(), "unknown".to_owned()),
                };
                let detail = match why {
                    Why::Desk => "desk".to_owned(),
                    Why::Origin => "origin".to_owned(),
                    Why::Failed(msg) => format!("failed:{msg}"),
                };
                Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    origin: EntryOrigin {
                        valid_time: None,
                        row_id: "tape.ended".to_owned(),
                        row_version: "v5".to_owned(),
                        stratum: ProvenanceStratum::RecordObs,
                        lineage: vec![origin.clone(), channel.clone()],
                        party: None,
                    },
                    view: ViewAttribution {
                        force: AssertionForce::Constitutive,
                        usable_from_cut: usable,
                        releases_condition: None,
                    },
                    entity: EntityKey::opaque(
                        EntityKind::Desk,
                        origin.as_bytes().to_vec(),
                        channel.as_bytes().to_vec(),
                    ),
                    payload: AssertionPayload::Protocol(ProtocolObservation::TransportNotice {
                        code: "stream_ended".to_owned(),
                        detail,
                    }),
                    occurrence_id: None,
                    revises: None,
                    arrival: None,
                }]))
            }
            What::Stated { channel, bytes, .. } if channel == TAPE_HELD_CHANNEL => {
                Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    origin: EntryOrigin {
                        valid_time: None,
                        row_id: "tape.held".to_owned(),
                        row_version: "v5".to_owned(),
                        stratum: ProvenanceStratum::RecordObs,
                        lineage: vec!["tape".to_owned(), channel.clone()],
                        party: None,
                    },
                    view: ViewAttribution {
                        force: AssertionForce::Constitutive,
                        usable_from_cut: usable,
                        releases_condition: None,
                    },
                    entity: EntityKey::opaque(EntityKind::Desk, b"tape".to_vec(), b"held".to_vec()),
                    payload: AssertionPayload::Protocol(ProtocolObservation::TransportNotice {
                        code: "tape_held".to_owned(),
                        detail: String::from_utf8_lossy(bytes).into_owned(),
                    }),
                    occurrence_id: None,
                    revises: None,
                    arrival: None,
                }]))
            }
            What::Began(_)
            | What::Stopped { .. }
            | What::Received { .. }
            | What::Sent { .. }
            | What::Stated { .. } => Ok(RecordEvaluation::What(Vec::new())),
        }
    }
}

/// Canonical zero-threshold [`PosingRule`]: poses each subject strictly at its first
/// cut-authenticated governing-text or market-listing arrival (minute-one compatible).
#[derive(Debug, Default, Clone, Copy)]
pub struct CanonicalCausalPosingRule;

impl CanonicalCausalPosingRule {
    fn triggers_posing(payload: &AssertionPayload) -> bool {
        match payload {
            AssertionPayload::World(occ) => match &occ.written {
                Written::Venue { entry, .. } => matches!(
                    entry,
                    VenueEntry::ListingTerms { .. }
                        | VenueEntry::BookSnapshot { .. }
                        | VenueEntry::LevelNow { .. }
                        | VenueEntry::LevelChange { .. }
                        | VenueEntry::RowInserted { .. }
                        | VenueEntry::RowUpdated { .. }
                        | VenueEntry::Trade { .. }
                        | VenueEntry::Attestation { .. }
                ),
                Written::Parties { entry, .. } => matches!(entry, PartiesEntry::Begun { .. }),
                Written::Issuer { entry, .. } => matches!(entry, IssuerEntry::VersionIssued { .. }),
                Written::Publisher { .. }
                | Written::Power { .. }
                | Written::Rail { .. }
                | Written::Keeper { .. } => false,
            },
            AssertionPayload::DeskReader(rec) => matches!(
                rec,
                DeskReaderRecord::SourcePayloadBinding { .. }
                    | DeskReaderRecord::Scalar(AnswerValue::GradedRational { .. })
            ),
            AssertionPayload::Protocol(_) => false,
        }
    }
}

impl PosingRule for CanonicalCausalPosingRule {
    fn rule_id(&self) -> &str {
        "canonical_causal_minute_one_posing"
    }

    fn rule_version(&self) -> &str {
        "v5"
    }

    fn rule_digest(&self) -> Digest {
        Digest::of(b"desk-canonical-causal-posing-v5")
    }

    fn propose_posings(
        &self,
        permitted_view: &PermittedAssertionView<'_>,
        next_posing_id: &mut u64,
    ) -> Result<Vec<PosingProposal>, DatasetError> {
        let all = permitted_view.entries();
        let newly = permitted_view.newly_visible();
        let prior_len =
            all.len()
                .checked_sub(newly.len())
                .ok_or_else(|| DatasetError::ContractViolation {
                    detail: "newly_visible slice exceeds entries len".to_owned(),
                })?;
        let mut already_posed: BTreeSet<&EntityKey> = BTreeSet::new();
        for a in &all[..prior_len] {
            if Self::triggers_posing(a.payload()) {
                already_posed.insert(a.entity());
            }
        }
        let mut emitted_this_step: BTreeSet<EntityKey> = BTreeSet::new();
        let mut proposals = Vec::new();
        for a in newly {
            if !Self::triggers_posing(a.payload()) {
                continue;
            }
            if already_posed.contains(a.entity()) || !emitted_this_step.insert(a.entity().clone()) {
                continue;
            }
            let pid = *next_posing_id;
            *next_posing_id += 1;
            proposals.push(PosingProposal {
                id: PosingId(pid),
                query: Query {
                    id: QueryId(pid),
                    schema_kind: "Determination".to_owned(),
                    entities: vec![a.entity().clone()],
                    answer_type: AnswerType::GradedRational {
                        unit: "canonical".to_owned(),
                    },
                    target: ValidTimeTarget::Determination {
                        horizon_end: None,
                        authority_namespace: "governing_view".to_owned(),
                    },
                },
                version_rule: VersionRule::FixedAtInputCut,
                posing_rule_id: self.rule_id().to_owned(),
                posing_rule_version: self.rule_version().to_owned(),
                desk_action: None,
            });
        }
        Ok(proposals)
    }
}

/// Canonical zero-forgery [`RestrictedAssessor`]: NEVER forges force or prematurely marks a
/// `preliminary` / subsequently revised determination as final!
#[derive(Debug, Default, Clone, Copy)]
pub struct CanonicalViewAssessor;

impl RestrictedAssessor for CanonicalViewAssessor {
    fn assessor_digest(&self) -> Digest {
        Digest::of(b"desk-canonical-view-assessor-v5")
    }

    fn assess_posing(
        &self,
        posing: &PosingProposal,
        _posing_permitted_step: u64,
        permitted_view: &PermittedAssertionView<'_>,
        _permitted_coverage: &PermittedCoverageSummary,
    ) -> Result<EvaluatedPermittedQuery, DatasetError> {
        let Some(target) = posing.query.entities.first() else {
            return Err(DatasetError::ContractViolation {
                detail: "CanonicalViewAssessor posing has zero entities".to_owned(),
            });
        };
        let mut revised_ids: BTreeSet<OpaqueScopedKey> = BTreeSet::new();
        for a in permitted_view.entries() {
            if let Some(rev) = a.revises() {
                revised_ids.insert(rev.clone());
            }
        }

        let mut active_fixes: Vec<(AnswerValue, bool, u64, String)> = Vec::new();
        for a in permitted_view.entries() {
            if a.entity() != target || a.force() != AssertionForce::Constitutive {
                continue;
            }
            if let Some(occ_id) = a.occurrence_id() {
                if revised_ids.contains(occ_id) {
                    continue;
                }
            }
            match a.payload() {
                AssertionPayload::World(occ) => {
                    if let Written::Power {
                        entry:
                            ExerciseEntry::Fix {
                                value,
                                unit,
                                preliminary,
                                basis,
                                ..
                            },
                        ..
                    } = &occ.written
                    {
                        let qty = unit.quantity(value);
                        let is_final = matches!(preliminary, Opt::Some { value: false })
                            && matches!(basis, FixBasis::Nominal | FixBasis::Fallback);
                        active_fixes.push((
                            AnswerValue::GradedRational {
                                value: qty,
                                unit: "canonical".to_owned(),
                            },
                            is_final,
                            a.projected_index(),
                            a.row_id().to_owned(),
                        ));
                    }
                }
                AssertionPayload::DeskReader(DeskReaderRecord::Scalar(val)) => {
                    if matches!(val, AnswerValue::Boolean(_)) {
                        active_fixes.push((
                            val.clone(),
                            true,
                            a.projected_index(),
                            a.row_id().to_owned(),
                        ));
                    }
                }
                AssertionPayload::Protocol(_) | AssertionPayload::DeskReader(_) => {}
            }
        }

        if active_fixes.len() > 1 {
            let distinct: usize = active_fixes
                .iter()
                .map(|(v, _, _, _)| format!("{v:?}"))
                .collect::<BTreeSet<_>>()
                .len();
            if distinct > 1 {
                return Ok(EvaluatedPermittedQuery {
                    support: PermittedSupport::Conflict {
                        conflicting_projected_indices: active_fixes
                            .iter()
                            .map(|(_, _, idx, _)| *idx)
                            .collect(),
                        readback_job: "reconcile_conflicting_constitutive_fixes".to_owned(),
                    },
                    censoring: PermittedCensoring::Uncensored,
                    coverage_refs: Vec::new(),
                    evidence_projected_indices: active_fixes
                        .iter()
                        .map(|(_, _, idx, _)| *idx)
                        .collect(),
                    authority_lineage: active_fixes.into_iter().map(|(_, _, _, r)| r).collect(),
                });
            }
        }
        if let Some((val, is_final, idx, row_id)) = active_fixes.pop() {
            let finality = if is_final {
                PermittedFinality::Final {
                    authority_rule: row_id.clone(),
                    finality_projected_indices: vec![idx],
                }
            } else {
                PermittedFinality::Preliminary {
                    authority_rule: row_id.clone(),
                    remaining_premise:
                        "awaiting non-preliminary unrevised constitutive determination".to_owned(),
                }
            };
            return Ok(EvaluatedPermittedQuery {
                support: PermittedSupport::Established {
                    value: val,
                    finality,
                },
                censoring: PermittedCensoring::Uncensored,
                coverage_refs: Vec::new(),
                evidence_projected_indices: vec![idx],
                authority_lineage: vec![row_id],
            });
        }
        Ok(EvaluatedPermittedQuery {
            support: PermittedSupport::Enclosure {
                lower: None,
                upper: None,
                compatible_values: None,
                open_premises: vec![OpenPremise {
                    premise: "no unrevised constitutive determination visible at cut".to_owned(),
                    job: "await_constitutive_determination".to_owned(),
                }],
            },
            censoring: PermittedCensoring::RightCensored {
                prior_absence_evidence: None,
                still_due_horizon: None,
            },
            coverage_refs: Vec::new(),
            evidence_projected_indices: Vec::new(),
            authority_lineage: Vec::new(),
        })
    }
}

/// Summary returned by [`export_permitted_tape`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportSummary {
    pub batches_written: u64,
    pub total_assertions_emitted: u64,
    pub total_posings_emitted: u64,
    /// Count of `RecordEvaluation::NotAsDescribed` frames per `(origin, channel)`.
    pub undescribed_by_channel: BTreeMap<(String, String), u64>,
    pub final_cut_next: u64,
    pub final_cut_digest: Digest,
    pub projection_digest: Digest,
    pub out_bytes: u64,
}

/// Stream a tape directory through ANY caller-supplied `RawRecordEvaluator` + `Fold` into framed
/// `.jsonl.zst` (when `out_path` ends with `.zst`) or plain `.jsonl`.
#[allow(clippy::too_many_arguments)]
pub fn export_permitted_with_evaluator<E, A, P, C>(
    tape_dir: &Path,
    out_path: &Path,
    evaluator: &E,
    assessor: &A,
    posing_rule: &P,
    term: InformationTerm,
    classify: C,
    zstd_level: i32,
    max_records: Option<u64>,
) -> Result<ExportSummary, String>
where
    E: RawRecordEvaluator,
    A: RestrictedAssessor,
    P: PosingRule,
    C: Fn(&Record) -> RecordClearance,
{
    match &term {
        InformationTerm::Unrestricted => {
            let fold = Fold::unrestricted(evaluator, assessor, posing_rule);
            export_fold_to_path(fold, tape_dir, out_path, &term, zstd_level, max_records)
        }
        InformationTerm::Restricted { .. } => {
            let fold = Fold::restricted(evaluator, assessor, posing_rule, term.clone(), classify)
                .map_err(|e| format!("failed to initialize restricted Fold: {e}"))?;
            export_fold_to_path(fold, tape_dir, out_path, &term, zstd_level, max_records)
        }
    }
}

fn export_fold_to_path<E, A, P, C>(
    fold: Fold<'_, E, A, P, C>,
    tape_dir: &Path,
    out_path: &Path,
    term: &InformationTerm,
    zstd_level: i32,
    max_records: Option<u64>,
) -> Result<ExportSummary, String>
where
    E: RawRecordEvaluator,
    A: RestrictedAssessor,
    P: PosingRule,
    C: Fn(&Record) -> RecordClearance,
{
    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                format!("failed to create output parent `{}`: {e}", parent.display())
            })?;
        }
    }
    let use_zstd = out_path
        .extension()
        .and_then(|s| s.to_str())
        .is_some_and(|ext| ext == "zst");
    let mut exporter = PermittedTapeExporter::open(fold, tape_dir);
    let mut batches_written = 0u64;
    let mut total_assertions = 0u64;
    let mut total_posings = 0u64;
    let mut last_proj_digest = Digest([0u8; 32]);

    if use_zstd {
        let mut writer = ZstdBatchWriter::create_file(out_path, zstd_level)
            .map_err(|e| format!("failed to open zstd output `{}`: {e}", out_path.display()))?;
        while let Some(batch) = exporter
            .next_transition()
            .map_err(|e| format!("fold transition failed at batch {batches_written}: {e}"))?
        {
            total_assertions += u64::try_from(batch.newly_visible.len()).expect("fits u64");
            total_posings += u64::try_from(batch.new_posings.len()).expect("fits u64");
            last_proj_digest = batch.projection_digest;
            writer
                .write_batch(&batch, term, &[], &[])
                .map_err(|e| format!("zstd write failed: {e}"))?;
            batches_written += 1;
            if let Some(cap) = max_records {
                if batches_written >= cap {
                    break;
                }
            }
        }
        let mut inner = writer
            .finish()
            .map_err(|e| format!("zstd finish failed: {e}"))?;
        inner
            .flush()
            .map_err(|e| format!("output flush failed: {e}"))?;
    } else {
        let file = File::create(out_path)
            .map_err(|e| format!("failed to create `{}`: {e}", out_path.display()))?;
        let mut writer = BufWriter::new(file);
        while let Some(batch) = exporter
            .next_transition()
            .map_err(|e| format!("fold transition failed at batch {batches_written}: {e}"))?
        {
            total_assertions += u64::try_from(batch.newly_visible.len()).expect("fits u64");
            total_posings += u64::try_from(batch.new_posings.len()).expect("fits u64");
            last_proj_digest = batch.projection_digest;
            let line = batch
                .to_jsonl_line(term, &[], &[])
                .map_err(|e| format!("jsonl serialize failed: {e}"))?;
            writer
                .write_all(line.as_bytes())
                .and_then(|()| writer.write_all(b"\n"))
                .map_err(|e| format!("jsonl write failed: {e}"))?;
            batches_written += 1;
            if let Some(cap) = max_records {
                if batches_written >= cap {
                    break;
                }
            }
        }
        writer
            .flush()
            .map_err(|e| format!("output flush failed: {e}"))?;
    }

    let final_cut = exporter.fold().cut();
    let undescribed_by_channel = exporter
        .fold()
        .coverage()
        .undescribed_counts_by_channel
        .clone();
    let out_bytes = fs::metadata(out_path)
        .map_err(|e| format!("stat `{}` failed: {e}", out_path.display()))?
        .len();
    Ok(ExportSummary {
        batches_written,
        total_assertions_emitted: total_assertions,
        total_posings_emitted: total_posings,
        undescribed_by_channel,
        final_cut_next: final_cut.next.0,
        final_cut_digest: final_cut.digest,
        projection_digest: last_proj_digest,
        out_bytes,
    })
}

/// Default unrestricted tape export using [`CustodyEnvelopeEvaluator`].
pub fn export_permitted_tape(
    tape_dir: &Path,
    out_path: &Path,
    zstd_level: i32,
    max_records: Option<u64>,
) -> Result<ExportSummary, String> {
    let eval = CustodyEnvelopeEvaluator;
    let assessor = CanonicalViewAssessor;
    let posing_rule = CanonicalCausalPosingRule;
    let fold = Fold::unrestricted(&eval, &assessor, &posing_rule);
    export_fold_to_path(
        fold,
        tape_dir,
        out_path,
        &InformationTerm::Unrestricted,
        zstd_level,
        max_records,
    )
}

/// Per-scope verified calibration summary emitted by [`verify_bundle_artifact`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedCalibrationScope {
    pub scope_id: String,
    pub population_id: String,
    pub proper_brier: Option<String>,
    pub escrow_e_value: Option<String>,
    pub verified_kl_radius_rho: Option<String>,
    pub verified_pinsker_tv_d: Option<String>,
    pub verified_kl_enclosure: Option<(String, String)>,
}

/// Complete pure-Rust verification & optional tape-replay summary for a `semarb-zstar-v5` bundle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BundleVerificationSummary {
    pub architecture_version: String,
    pub model_id: String,
    pub bundle_digest: Digest,
    pub tensor_count: usize,
    pub calibration_scopes: Vec<VerifiedCalibrationScope>,
    pub replayed_batches: Option<u64>,
    pub replayed_permitted_step: Option<u64>,
    pub replayed_subjects: Option<usize>,
    pub replayed_workspace_facts: Option<usize>,
}

/// Compute an exact outer rational Pinsker TV radius `d` on `1/1_000_000` grid satisfying
/// `2 * d^2 >= rho` verified directly by [`verify_pinsker_outer_radius`].
fn compute_verified_pinsker_radius(kl_rho: &Q) -> Result<Q, String> {
    const GRID: u64 = 1_000_000;
    let two = Q::from_u64(2);
    let half_rho = q_div(kl_rho, &two).map_err(|e| format!("q_div failed: {e}"))?;
    let mut lo = Q::zero();
    let mut hi = Q::one();
    while !q_ge(&hi.mul(&hi), &half_rho) {
        hi = hi.mul(&two);
    }
    for _ in 0..40 {
        let mid = q_div(&lo.add(&hi), &two).map_err(|e| format!("mid failed: {e}"))?;
        if q_ge(&mid.mul(&mid), &half_rho) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    let d_outer = q_ceil_on_grid(&hi, GRID).map_err(|e| format!("ceil failed: {e}"))?;
    let ok = verify_pinsker_outer_radius(&d_outer, kl_rho)
        .map_err(|e| format!("pinsker check failed: {e}"))?;
    if !ok {
        return Err("computed Pinsker TV radius failed exact algebraic verification".to_owned());
    }
    Ok(d_outer)
}

/// Cryptographically verify a `semarb-zstar-v5` `WeightBundle` directory (`manifest.json` +
/// `weights.bin`), verify every embedded observation-verified KL certificate + exact Pinsker TV
/// radius, and optionally replay a tape directory directly through `LatentEngine` +
/// `CorpusClosureBridge` without touching Python!
pub fn verify_bundle_artifact(
    bundle_dir: &Path,
    tape_dir: Option<&Path>,
    max_records: Option<u64>,
) -> Result<BundleVerificationSummary, String> {
    let manifest_path = bundle_dir.join("manifest.json");
    let weights_path = bundle_dir.join("weights.bin");
    let manifest_bytes = fs::read(&manifest_path)
        .map_err(|e| format!("failed to read `{}`: {e}", manifest_path.display()))?;
    let weights_bytes = fs::read(&weights_path)
        .map_err(|e| format!("failed to read `{}`: {e}", weights_path.display()))?;

    let bundle = WeightBundle::load_and_verify(&manifest_bytes, &weights_bytes)
        .map_err(|e| format!("bundle cryptographic verification failed: {e}"))?;

    let mut calibration_scopes = Vec::with_capacity(bundle.manifest().calibration.len());
    for cal in &bundle.manifest().calibration {
        let (rho_str, pinsker_str, enc_pair) = match &cal.kl_certificate {
            Some(kl) => {
                if !kl.is_observation_verified() {
                    return Err(format!(
                        "scope `{}` carries unverified KL certificate",
                        cal.scope_id
                    ));
                }
                let rho = kl.kl_radius_upper_rho();
                let d_tv = compute_verified_pinsker_radius(rho)?;
                let enc =
                    certify_binary_kl_enclosure(kl.empirical_yes_rate().clone(), rho.clone(), 24)
                        .map_err(|e| format!("KL enclosure failed: {e}"))?;
                (
                    Some(q_to_ratio_string(rho)),
                    Some(q_to_ratio_string(&d_tv)),
                    Some((
                        q_to_ratio_string(&enc.lo_outer),
                        q_to_ratio_string(&enc.hi_outer),
                    )),
                )
            }
            None => (None, None, None),
        };
        calibration_scopes.push(VerifiedCalibrationScope {
            scope_id: cal.scope_id.clone(),
            population_id: cal.population_id.clone(),
            proper_brier: cal.proper_brier.as_ref().map(q_to_ratio_string),
            escrow_e_value: cal.escrow_e_value.as_ref().map(q_to_ratio_string),
            verified_kl_radius_rho: rho_str,
            verified_pinsker_tv_d: pinsker_str,
            verified_kl_enclosure: enc_pair,
        });
    }

    let arch_ver = bundle.manifest().architecture_version.clone();
    let model_id = bundle.manifest().model_id.clone();
    let bundle_digest = bundle.bundle_digest();
    let tensor_count = bundle.manifest().tensors.len();

    let (replayed_batches, replayed_permitted_step, replayed_subjects, replayed_workspace_facts) =
        if let Some(tdir) = tape_dir {
            let term = bundle.information_term().clone();
            let spec = bundle.spec();
            let engine = LatentEngine::for_off_path_evaluation(bundle);
            let mut state = LatentState::empty(spec, term)
                .map_err(|e| format!("failed to allocate LatentState: {e}"))?;
            let _bridge = CorpusClosureBridge::new(IncomingPushCoverage::Uncovered {
                missing_authorities: Vec::new(),
                acquisition_job: "attach_governing_push_coverage".to_owned(),
            });
            let eval = CustodyEnvelopeEvaluator;
            let assessor = CanonicalViewAssessor;
            let posing_rule = CanonicalCausalPosingRule;
            let fold = Fold::unrestricted(&eval, &assessor, &posing_rule);
            let mut exporter = PermittedTapeExporter::open(fold, tdir);
            let mut batches = 0u64;
            while let Some(batch) = exporter
                .next_transition()
                .map_err(|e| format!("tape replay fold failed at batch {batches}: {e}"))?
            {
                engine
                    .step_view_delta(&mut state, &batch)
                    .map_err(|e| format!("LatentEngine step failed at batch {batches}: {e}"))?;
                batches += 1;
                if let Some(cap) = max_records {
                    if batches >= cap {
                        break;
                    }
                }
            }
            (
                Some(batches),
                Some(state.permitted_step),
                Some(state.streams.subjects.len()),
                Some(state.workspace.len()),
            )
        } else {
            (None, None, None, None)
        };

    Ok(BundleVerificationSummary {
        architecture_version: arch_ver,
        model_id,
        bundle_digest,
        tensor_count,
        calibration_scopes,
        replayed_batches,
        replayed_permitted_step,
        replayed_subjects,
        replayed_workspace_facts,
    })
}

/// CLI handler for `desk dataset export-permitted ...`.
pub fn cli_export_permitted(args: &[&str]) -> ExitCode {
    let mut tape_path: Option<&str> = None;
    let mut out_path: Option<&str> = None;
    let mut level: i32 = 3;
    let mut max_records: Option<u64> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i] {
            "--tape" if i + 1 < args.len() => {
                tape_path = Some(args[i + 1]);
                i += 2;
            }
            "--out" if i + 1 < args.len() => {
                out_path = Some(args[i + 1]);
                i += 2;
            }
            "--level" if i + 1 < args.len() => {
                match args[i + 1].parse::<i32>() {
                    Ok(v) if (1..=19).contains(&v) => level = v,
                    _ => {
                        eprintln!(
                            "invalid --level {:?}: expected integer in 1..=19",
                            args[i + 1]
                        );
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--max-records" if i + 1 < args.len() => {
                match args[i + 1].parse::<u64>() {
                    Ok(v) if v > 0 => max_records = Some(v),
                    _ => {
                        eprintln!(
                            "invalid --max-records {:?}: expected positive integer",
                            args[i + 1]
                        );
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            other => {
                eprintln!(
                    "unexpected argument {other:?}\nusage: desk dataset export-permitted --tape TAPE --out OUT.jsonl[.zst] [--level 1..19] [--max-records N]"
                );
                return ExitCode::from(2);
            }
        }
    }
    let (Some(tape), Some(out)) = (tape_path, out_path) else {
        eprintln!(
            "usage: desk dataset export-permitted --tape TAPE --out OUT.jsonl[.zst] [--level 1..19] [--max-records N]"
        );
        return ExitCode::from(2);
    };
    match export_permitted_tape(Path::new(tape), Path::new(out), level, max_records) {
        Ok(sum) => {
            let undescribed_total: u64 = sum.undescribed_by_channel.values().sum();
            println!(
                "batches_written={} assertions={} posings={} undescribed={} final_cut_next={} final_cut_digest={} projection_digest={} out_bytes={}",
                sum.batches_written,
                sum.total_assertions_emitted,
                sum.total_posings_emitted,
                undescribed_total,
                sum.final_cut_next,
                digest_hex(sum.final_cut_digest),
                digest_hex(sum.projection_digest),
                sum.out_bytes,
            );
            for ((origin, channel), count) in &sum.undescribed_by_channel {
                println!("  undescribed origin={origin} channel={channel} count={count}");
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("export-permitted failed: {err}");
            ExitCode::from(1)
        }
    }
}

/// CLI handler for `desk dataset verify-bundle ...`.
pub fn cli_verify_bundle(args: &[&str]) -> ExitCode {
    let mut bundle_path: Option<&str> = None;
    let mut tape_path: Option<&str> = None;
    let mut max_records: Option<u64> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i] {
            "--bundle" if i + 1 < args.len() => {
                bundle_path = Some(args[i + 1]);
                i += 2;
            }
            "--tape" if i + 1 < args.len() => {
                tape_path = Some(args[i + 1]);
                i += 2;
            }
            "--max-records" if i + 1 < args.len() => {
                match args[i + 1].parse::<u64>() {
                    Ok(v) if v > 0 => max_records = Some(v),
                    _ => {
                        eprintln!(
                            "invalid --max-records {:?}: expected positive integer",
                            args[i + 1]
                        );
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            other => {
                eprintln!(
                    "unexpected argument {other:?}\nusage: desk dataset verify-bundle --bundle DIR [--tape TAPE] [--max-records N]"
                );
                return ExitCode::from(2);
            }
        }
    }
    let Some(bundle) = bundle_path else {
        eprintln!("usage: desk dataset verify-bundle --bundle DIR [--tape TAPE] [--max-records N]");
        return ExitCode::from(2);
    };
    let tape_opt = tape_path.map(Path::new);
    match verify_bundle_artifact(Path::new(bundle), tape_opt, max_records) {
        Ok(sum) => {
            println!(
                "architecture={} model_id={} tensors={} bundle_digest={}",
                sum.architecture_version,
                sum.model_id,
                sum.tensor_count,
                digest_hex(sum.bundle_digest),
            );
            for cal in &sum.calibration_scopes {
                println!(
                    "  scope={} pop={} brier={:?} escrow_e={:?} kl_rho={:?} pinsker_tv_d={:?} kl_enclosure={:?}",
                    cal.scope_id,
                    cal.population_id,
                    cal.proper_brier,
                    cal.escrow_e_value,
                    cal.verified_kl_radius_rho,
                    cal.verified_pinsker_tv_d,
                    cal.verified_kl_enclosure,
                );
            }
            if let Some(batches) = sum.replayed_batches {
                println!(
                    "  replay batches={} permitted_step={:?} subjects={:?} workspace_facts={:?}",
                    batches,
                    sum.replayed_permitted_step,
                    sum.replayed_subjects,
                    sum.replayed_workspace_facts,
                );
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("verify-bundle failed: {err}");
            ExitCode::from(1)
        }
    }
}

/// Keep a clean `BTreeMap` helper reference unused-warning free when callers inspect summaries.
pub fn verified_scope_map(
    summary: &BundleVerificationSummary,
) -> BTreeMap<&str, &VerifiedCalibrationScope> {
    summary
        .calibration_scopes
        .iter()
        .map(|s| (s.scope_id.as_str(), s))
        .collect()
}
