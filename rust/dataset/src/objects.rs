//! The five canonical fold objects (`2026-12-07-dataset-fold.md` §2):
//! `Query`, `Posing`, `Forecast`, `Assessment`, and `Dataset`.
//!
//! Invariants enforced by construction:
//! - Assessments accumulate immutably by `(PosingId, evaluation_cut.next)`: later evidence adds
//!   new assessments at its own cut and never mutates or erases an earlier one.
//! - First ruling-as-issued cut and first finality cut are distinct queries on the assessment log.
//! - Scalar/graded values (`ExactRat`) remain distinct from booleans (a scalar `0` or `1` is not
//!   silently collapsed into binary `false`/`true`, per §7).
//! - Cross-source identity links carry constitutive evidence or explicit proposed status; no
//!   prefix or substring of a key is read as meaning.

use std::collections::BTreeMap;

use tape::record::{Cut, Digest, Seq, Stamp, What};

use crate::clock::{Instant, TemporalOrder};
use crate::coverage::CoverageClaimId;
use crate::rat::ExactRat;
use crate::DatasetError;

/// Writer-issued identity within its explicit namespace.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SubjectId {
    pub namespace: String,
    pub key: String,
}

impl SubjectId {
    pub fn new(namespace: impl Into<String>, key: impl Into<String>) -> Self {
        SubjectId {
            namespace: namespace.into(),
            key: key.into(),
        }
    }
}

/// Cross-source identity linkage status: constitutive evidence or explicit proposal (never string matching).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IdentityLink {
    Constitutive {
        lhs: SubjectId,
        rhs: SubjectId,
        authority_row: String,
        evidence_seqs: Vec<Seq>,
    },
    Proposed {
        lhs: SubjectId,
        rhs: SubjectId,
        proposal_ref: String,
    },
}

/// Which version/authority rule governs a posing's evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum VersionRule {
    /// Evaluate under governing terms and versions established at the posing's `input_cut`.
    FixedAtInputCut,
    /// Evaluate under the governing authority and revisions applicable to the target at `evaluation_cut`.
    GoverningTargetAtEvaluation { authority_rule_id: String },
}

/// Expected answer type of a typed schema query.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AnswerType {
    Boolean,
    /// Exact graded/scalar payoff in rational units (e.g. `[0, 1]` fractional or scalar settlement).
    GradedRational {
        unit: String,
    },
    /// Exact timestamp on an origin or host clock.
    Instant,
    /// Writer-stated symbolic token (e.g. settlement state or discrete category).
    Symbol {
        vocabulary: String,
    },
    /// Multi-claim graded cash-completion vector `y in Q^n` (`NORTH_STAR_AND_REALITY.md` §2).
    CashCompletionVector {
        claim_count: usize,
    },
    /// Normalized discrete probability distribution over a declared finite label set.
    Distribution {
        labels: Vec<String>,
    },
}

/// Typed answer value at the precision its writer states.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AnswerValue {
    Boolean(bool),
    GradedRational { value: ExactRat, unit: String },
    Instant(Instant),
    Symbol { vocabulary: String, token: String },
    CashCompletionVector(Vec<ExactRat>),
    Distribution(Vec<(String, ExactRat)>),
}

impl AnswerValue {
    pub fn matches_type(&self, ty: &AnswerType) -> bool {
        match (self, ty) {
            (AnswerValue::Boolean(_), AnswerType::Boolean) => true,
            (
                AnswerValue::GradedRational { unit: u1, .. },
                AnswerType::GradedRational { unit: u2 },
            ) => u1 == u2,
            (AnswerValue::Instant(_), AnswerType::Instant) => true,
            (AnswerValue::Symbol { vocabulary: v1, .. }, AnswerType::Symbol { vocabulary: v2 }) => {
                v1 == v2
            }
            (
                AnswerValue::CashCompletionVector(vec),
                AnswerType::CashCompletionVector { claim_count },
            ) => vec.len() == *claim_count && !vec.is_empty(),
            (AnswerValue::Distribution(entries), AnswerType::Distribution { labels }) => {
                if entries.is_empty() || labels.is_empty() {
                    return false;
                }
                let mut sum = ExactRat::ZERO;
                for (lbl, p) in entries {
                    if !labels.iter().any(|allowed| allowed == lbl) {
                        return false;
                    }
                    if *p < ExactRat::ZERO || *p > ExactRat::ONE {
                        return false;
                    }
                    match sum.checked_add(*p) {
                        Ok(next) => sum = next,
                        Err(_) => return false,
                    }
                }
                sum == ExactRat::ONE
            }
            (
                AnswerValue::Boolean(_),
                AnswerType::GradedRational { .. }
                | AnswerType::Instant
                | AnswerType::Symbol { .. }
                | AnswerType::CashCompletionVector { .. }
                | AnswerType::Distribution { .. },
            )
            | (
                AnswerValue::GradedRational { .. },
                AnswerType::Boolean
                | AnswerType::Instant
                | AnswerType::Symbol { .. }
                | AnswerType::CashCompletionVector { .. }
                | AnswerType::Distribution { .. },
            )
            | (
                AnswerValue::Instant(_),
                AnswerType::Boolean
                | AnswerType::GradedRational { .. }
                | AnswerType::Symbol { .. }
                | AnswerType::CashCompletionVector { .. }
                | AnswerType::Distribution { .. },
            )
            | (
                AnswerValue::Symbol { .. },
                AnswerType::Boolean
                | AnswerType::GradedRational { .. }
                | AnswerType::Instant
                | AnswerType::CashCompletionVector { .. }
                | AnswerType::Distribution { .. },
            )
            | (
                AnswerValue::CashCompletionVector(_),
                AnswerType::Boolean
                | AnswerType::GradedRational { .. }
                | AnswerType::Instant
                | AnswerType::Symbol { .. }
                | AnswerType::Distribution { .. },
            )
            | (
                AnswerValue::Distribution(_),
                AnswerType::Boolean
                | AnswerType::GradedRational { .. }
                | AnswerType::Instant
                | AnswerType::Symbol { .. }
                | AnswerType::CashCompletionVector { .. },
            ) => false,
        }
    }
}

/// Target specification in valid time for a query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValidTimeTarget {
    /// Point-in-time target at an explicit instant (e.g. market state at cut).
    AtInstant(Instant),
    /// Event resolution / determination over a bounded or open valid-time horizon.
    Determination {
        horizon_end: Option<Instant>,
        authority_namespace: String,
    },
    /// Continuation over a recorded or declared horizon after `input_cut`.
    Continuation { horizon_ns: Option<u64> },
}

/// Unique identifier for a query, posing, forecast, or authoritative occurrence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QueryId(pub u64);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PosingId(pub u64);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ForecastId(pub u64);

/// Authoritative occurrence identity so multiple reports of one occurrence keep one identity
/// while retaining separate arrival records (`2026-12-07-dataset-fold.md` §§2, 12).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OccurrenceId {
    pub authority: String,
    pub occurrence_key: String,
}

/// A typed query of the schema (SPEC §9).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Query {
    pub id: QueryId,
    pub schema_kind: String,
    pub subjects: Vec<SubjectId>,
    pub answer_type: AnswerType,
    pub target: ValidTimeTarget,
}

/// A query bound to an input cut, target, and applicable version rule.
///
/// Posing reads the prefix up to `input_cut` alone; later evidence never removes an earlier posing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Posing {
    pub id: PosingId,
    pub query: Query,
    pub input_cut: Cut,
    pub version_rule: VersionRule,
    pub posing_rule_id: String,
    pub posing_rule_version: String,
    /// Optional desk action/policy attribution when the desk's own act resolves or affects the query.
    pub desk_action: Option<DeskActionAttribution>,
}

/// Attribution when a desk action resolves or influences an assessment (§§5, 12).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeskActionAttribution {
    pub action_key: String,
    pub policy_key: String,
    pub policy_support_summary: String,
    pub act_seq: Seq,
}

/// A prediction issued by a model or baseline at an explicit publication cut.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Forecast {
    pub id: ForecastId,
    pub posing_id: PosingId,
    pub model_id: String,
    pub model_version: String,
    pub scope_id: String,
    pub publication_cut: Cut,
    /// Probability or expected payoff in exact rationals (`[0, 1]` for binary/unit-payout claims).
    pub point_estimate: ExactRat,
    /// Credal enclosure `[lower, upper]` matching the law's evidence width (`SPEC §8`).
    pub credal_lower: ExactRat,
    pub credal_upper: ExactRat,
    /// Cryptographic digest binding model weights, terms, evidence, and projection versions.
    pub lineage_digest: Digest,
}

/// Finality status of an established answer (`2026-12-07-dataset-fold.md` §2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Finality {
    /// Ruling issued, not yet established final under the target's authority/revision rule.
    Preliminary {
        authority_rule: String,
        remaining_premise: String,
    },
    /// Established final under the target's authority and revision rule.
    Final {
        authority_rule: String,
        finality_evidence: Vec<Seq>,
    },
}

/// An explicit missing premise together with the acquisition or decoding job that can settle it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenPremise {
    pub premise: String,
    pub job: String,
}

/// What evidence at an evaluation cut establishes for a posing (`2026-12-07-dataset-fold.md` §2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AnswerSupport {
    /// Compatible histories are inhabited and all yield `value`.
    Established {
        value: AnswerValue,
        finality: Finality,
    },
    /// Compatible histories are inhabited and span a warranted enclosure; open premises name jobs.
    Enclosure {
        lower: Option<ExactRat>,
        upper: Option<ExactRat>,
        compatible_values: Option<Vec<AnswerValue>>,
        open_premises: Vec<OpenPremise>,
    },
    /// Conflicting source-licensed assertions for the same instrument and instant (§7): retain
    /// every conflicting record and request authoritative read-back rather than silently picking one.
    Conflict {
        conflicting_seqs: Vec<Seq>,
        readback_job: String,
    },
}

/// Censoring state of an observation at an evaluation cut (§2).
///
/// Enforces the exact epistemic rules:
/// - A lower bound on occurrence time requires positive evidence of prior absence.
/// - A finite horizon establishes absence only when coverage excludes occurrence across the interval.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Censoring {
    /// Target occurrence is observed/established by this cut.
    Uncensored,
    /// Target occurrence is not established by `endpoint_cut`.
    RightCensored {
        endpoint_cut: Cut,
        /// `Some` only when evidence positively excludes prior occurrence up to `endpoint_cut`.
        prior_absence_evidence: Option<Vec<CoverageClaimId>>,
        /// `Some` when whole coverage to a horizon establishes determination was still due.
        still_due_horizon: Option<Instant>,
    },
    /// Target occurrence is bounded between `lower_cut` and `upper_cut`.
    IntervalCensored {
        lower_cut: Cut,
        upper_cut: Cut,
        evidence_seqs: Vec<Seq>,
    },
}

/// Separate arrival record for one authoritative occurrence (§2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OccurrenceArrival {
    pub occurrence: OccurrenceId,
    pub record_seq: Seq,
    pub writer_origin: String,
    pub channel: String,
    pub source_instant: Option<Instant>,
}

/// What the evidence supports for a posing at one specific `evaluation_cut`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Assessment {
    pub posing_id: PosingId,
    pub evaluation_cut: Cut,
    pub support: AnswerSupport,
    pub censoring: Censoring,
    pub coverage_refs: Vec<CoverageClaimId>,
    pub evidence_seqs: Vec<Seq>,
    pub arrivals: Vec<OccurrenceArrival>,
    /// Evidenced temporal relation between input/issuance and target/publication instants.
    pub temporal_order: TemporalOrder,
    /// Governing row/authority identifiers that warranted this assessment.
    pub authority_lineage: Vec<String>,
}

/// **Sealed** constitutive `WeightBundle` activation authorization witness recorded onto `Dataset`
/// strictly through `Fold::step_record` from a non-`Began` constitutive statement (LCF Rule 2,
/// `sierra-centre-a399a10.md` §2: private fields, impossible to construct outside `dataset`!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedAuthorization {
    pub(crate) record_seq: Seq,
    pub(crate) recorded_at_cut: Cut,
    pub(crate) authority: String,
    pub(crate) bundle_digest: Digest,
    pub(crate) authorized_scope: String,
    pub(crate) authorization_digest: Digest,
}

impl RecordedAuthorization {
    pub fn record_seq(&self) -> Seq {
        self.record_seq
    }

    pub fn recorded_at_cut(&self) -> Cut {
        self.recorded_at_cut
    }

    pub fn authority(&self) -> &str {
        &self.authority
    }

    pub fn bundle_digest(&self) -> Digest {
        self.bundle_digest
    }

    pub fn authorized_scope(&self) -> &str {
        &self.authorized_scope
    }

    pub fn authorization_digest(&self) -> Digest {
        self.authorization_digest
    }
}

/// **Sealed** constitutive semantic-block transform attestation witness recorded onto `Dataset`
/// strictly through `Fold::step_record`, enforcing functional determinism
/// `(encoder_digest, payload_digest) -> output_blocks_digest` (LCF Rule 2, `sierra-centre-a399a10.md` §2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedTransformAttestation {
    pub(crate) record_seq: Seq,
    pub(crate) recorded_at_cut: Cut,
    pub(crate) authority: String,
    pub(crate) encoder_digest: Digest,
    pub(crate) payload_digest: Digest,
    pub(crate) output_blocks_digest: Digest,
    pub(crate) transform_digest: Digest,
}

impl RecordedTransformAttestation {
    pub fn record_seq(&self) -> Seq {
        self.record_seq
    }

    pub fn recorded_at_cut(&self) -> Cut {
        self.recorded_at_cut
    }

    pub fn authority(&self) -> &str {
        &self.authority
    }

    pub fn encoder_digest(&self) -> Digest {
        self.encoder_digest
    }

    pub fn payload_digest(&self) -> Digest {
        self.payload_digest
    }

    pub fn output_blocks_digest(&self) -> Digest {
        self.output_blocks_digest
    }

    pub fn transform_digest(&self) -> Digest {
        self.transform_digest
    }
}

/// **Sealed** recorded pre-determination forecast statement stored strictly by `Fold::step_record`
/// from a non-`Began`, constitutive `AssertionContent::ForecastIssuance` record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedForecastStatement {
    pub(crate) record_seq: Seq,
    pub(crate) recorded_at_cut: Cut,
    pub(crate) authority: String,
    pub(crate) posing_id: PosingId,
    pub(crate) forecast_id: ForecastId,
    pub(crate) model_bundle_digest: Digest,
    pub(crate) scope_id: String,
    pub(crate) predicted_answer: AnswerValue,
    pub(crate) credal_family_digest: Digest,
    pub(crate) lineage_digest: Digest,
}

impl RecordedForecastStatement {
    pub fn record_seq(&self) -> Seq {
        self.record_seq
    }

    pub fn recorded_at_cut(&self) -> Cut {
        self.recorded_at_cut
    }

    pub fn authority(&self) -> &str {
        &self.authority
    }

    pub fn posing_id(&self) -> PosingId {
        self.posing_id
    }

    pub fn forecast_id(&self) -> ForecastId {
        self.forecast_id
    }

    pub fn model_bundle_digest(&self) -> Digest {
        self.model_bundle_digest
    }

    pub fn scope_id(&self) -> &str {
        &self.scope_id
    }

    pub fn predicted_answer(&self) -> &AnswerValue {
        &self.predicted_answer
    }

    pub fn credal_family_digest(&self) -> Digest {
        self.credal_family_digest
    }

    pub fn lineage_digest(&self) -> Digest {
        self.lineage_digest
    }
}

/// **Sealed** constitutive law-family provenance-atom upper bound recorded onto `Dataset` strictly
/// through `Fold::step_record` from a non-`Began` constitutive `AssertionContent::LawFamilyAtomBound`
/// record (LCF-seals `reading::tail::ProvenanceAtom` so probabilities and law families come
/// strictly from authenticated tape statements!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedLawAtomBound {
    pub(crate) record_seq: Seq,
    pub(crate) recorded_at_cut: Cut,
    pub(crate) authority: String,
    pub(crate) atom_id: String,
    pub(crate) law_family_digest: Digest,
    pub(crate) max_prob_in_admitted_family: ExactRat,
}

impl RecordedLawAtomBound {
    pub fn record_seq(&self) -> Seq {
        self.record_seq
    }

    pub fn recorded_at_cut(&self) -> Cut {
        self.recorded_at_cut
    }

    pub fn authority(&self) -> &str {
        &self.authority
    }

    pub fn atom_id(&self) -> &str {
        &self.atom_id
    }

    pub fn law_family_digest(&self) -> Digest {
        self.law_family_digest
    }

    pub fn max_prob_in_admitted_family(&self) -> ExactRat {
        self.max_prob_in_admitted_family
    }
}

/// **Sealed** tape-recorded pre-determination forecast issuance witness (LCF Rules 1 & 3,
/// `sierra-centre-a399a10.md` §1):
///
/// Constructible ONLY via [`Self::verified_on`], which derives BOTH `forecast_cut` (from the
/// constitutive `AssertionContent::ForecastIssuance` record on `Dataset`) AND
/// `first_determination_cut` (from `Dataset::first_establishing_assessment`, NEVER caller-supplied!)
/// and enforces `posing.input_cut <= forecast_cut < first_determination_cut` whenever a
/// determination exists.
///
/// Structurally distinct from [`HistoricalReplayForecast`] so passing an offline replay into
/// [`crate::scoring::TrajectoryLawTransportCertificate`] is a **compile-time type error**!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedForecastIssuance {
    posing_id: PosingId,
    forecast_id: ForecastId,
    forecast_record_seq: Seq,
    forecast_cut: Cut,
    first_determination_cut: Option<Cut>,
    model_bundle_digest: Digest,
    scope_id: String,
    predicted_answer: AnswerValue,
    credal_family_digest: Digest,
    lineage_digest: Digest,
}

impl RecordedForecastIssuance {
    /// Authenticate a recorded pre-determination forecast issuance strictly from `dataset`
    /// (zero caller-supplied cuts!):
    /// 1. `posing_id` is registered on `dataset`;
    /// 2. `dataset` holds a constitutive [`RecordedForecastStatement`] at `forecast_record_seq`
    ///    matching `(posing_id, forecast_id)`, with authenticated `forecast_cut` satisfying
    ///    `posing.input_cut.next <= forecast_cut.next` and `forecast_record_seq < forecast_cut.next`;
    /// 3. If `dataset.first_establishing_assessment(posing_id)` exists at `det_cut`, verifies
    ///    `forecast_cut.next < det_cut.next` (refusing post-determination forecasts unconditionally!).
    pub fn verified_on(
        dataset: &Dataset,
        posing_id: PosingId,
        forecast_id: ForecastId,
        forecast_record_seq: Seq,
    ) -> Result<Self, DatasetError> {
        let Some(posing) = dataset.posings().get(&posing_id) else {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "RecordedForecastIssuance references unknown posing {}",
                    posing_id.0
                ),
            });
        };
        let Some(stmt) = dataset.recorded_forecast_statement(forecast_record_seq) else {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "no constitutive RecordedForecastStatement exists at seq {}",
                    forecast_record_seq.0
                ),
            });
        };
        if stmt.posing_id != posing_id || stmt.forecast_id != forecast_id {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "RecordedForecastStatement at seq {} does not match (posing={}, forecast={})",
                    forecast_record_seq.0, posing_id.0, forecast_id.0
                ),
            });
        }
        let forecast_cut = stmt.recorded_at_cut;
        dataset.assert_authenticated_cut(forecast_cut)?;
        if forecast_record_seq >= forecast_cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "RecordedForecastIssuance record_seq {} >= forecast_cut {}",
                    forecast_record_seq.0, forecast_cut.next.0
                ),
            });
        }
        if forecast_cut.next < posing.input_cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "RecordedForecastIssuance forecast_cut ({}) precedes posing.input_cut ({})",
                    forecast_cut.next.0, posing.input_cut.next.0
                ),
            });
        }
        let first_determination_cut = dataset
            .first_establishing_assessment(posing_id)
            .map(|a| a.evaluation_cut);
        if let Some(det_cut) = first_determination_cut {
            dataset.assert_authenticated_cut(det_cut)?;
            if forecast_cut.next >= det_cut.next {
                return Err(DatasetError::CutViolation {
                    detail: format!(
                        "RecordedForecastIssuance forecast_cut ({}) does not strictly precede first_determination_cut ({})",
                        forecast_cut.next.0, det_cut.next.0
                    ),
                });
            }
        }
        Ok(RecordedForecastIssuance {
            posing_id,
            forecast_id,
            forecast_record_seq,
            forecast_cut,
            first_determination_cut,
            model_bundle_digest: stmt.model_bundle_digest,
            scope_id: stmt.scope_id.clone(),
            predicted_answer: stmt.predicted_answer.clone(),
            credal_family_digest: stmt.credal_family_digest,
            lineage_digest: stmt.lineage_digest,
        })
    }

    pub fn posing_id(&self) -> PosingId {
        self.posing_id
    }

    pub fn forecast_id(&self) -> ForecastId {
        self.forecast_id
    }

    pub fn forecast_record_seq(&self) -> Seq {
        self.forecast_record_seq
    }

    pub fn forecast_cut(&self) -> Cut {
        self.forecast_cut
    }

    pub fn first_determination_cut(&self) -> Option<Cut> {
        self.first_determination_cut
    }

    pub fn model_bundle_digest(&self) -> Digest {
        self.model_bundle_digest
    }

    pub fn scope_id(&self) -> &str {
        &self.scope_id
    }

    pub fn predicted_answer(&self) -> &AnswerValue {
        &self.predicted_answer
    }

    pub fn credal_family_digest(&self) -> Digest {
        self.credal_family_digest
    }

    pub fn lineage_digest(&self) -> Digest {
        self.lineage_digest
    }
}

/// Offline / historical replay forecast computed retrospectively over a recorded prefix (LCF Rule 3,
/// `sierra-centre-a399a10.md` §1).
///
/// Deliberately carries **ZERO** conversion into [`RecordedForecastIssuance`] so retrospective
/// replay evaluations can NEVER enter [`crate::scoring::TrajectoryLawTransportCertificate`]!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HistoricalReplayForecast {
    pub posing_id: PosingId,
    pub replayed_input_cut: Cut,
    pub replay_code_digest: Digest,
    pub model_bundle_digest: Digest,
    pub scope_id: String,
    pub predicted_answer: AnswerValue,
    pub credal_family_digest: Digest,
}

/// **Sealed** causal issuance record stamping a posing strictly at its actual posing transition cut
/// (NEVER backdated to an earlier market observation's timestamp! `sierra-centre-a399a10.md` §1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PosingIssuance {
    posing_id: PosingId,
    /// Exact tape cut where the posing rule actually fired.
    issued_cut: Cut,
    issued_permitted_step: u64,
    /// Wall-clock timestamp of the posing transition cut.
    issued_wall_ns: u64,
    /// Optional timestamp of the most recent prior observation for the posing's primary subject,
    /// kept strictly separate from `issued_wall_ns` so quote staleness is always explicit!
    last_observation_wall_ns: Option<u64>,
}

impl PosingIssuance {
    /// Construct a verified [`PosingIssuance`] anchored strictly to `posing.input_cut` on `dataset`.
    pub fn verified_on(
        dataset: &Dataset,
        posing_id: PosingId,
        issued_cut: Cut,
        issued_permitted_step: u64,
        issued_wall_ns: u64,
        last_observation_wall_ns: Option<u64>,
    ) -> Result<Self, DatasetError> {
        dataset.assert_authenticated_cut(issued_cut)?;
        let Some(posing) = dataset.posings().get(&posing_id) else {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "cannot issue posing {} not registered on dataset",
                    posing_id.0
                ),
            });
        };
        if issued_cut != posing.input_cut {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "posing {} issuance cut ({}, {}) must equal posing.input_cut ({}, {}); backdating to an earlier observation cut is forbidden",
                    posing_id.0,
                    issued_cut.next.0,
                    issued_cut.digest,
                    posing.input_cut.next.0,
                    posing.input_cut.digest,
                ),
            });
        }
        if let Some(obs_ns) = last_observation_wall_ns {
            if obs_ns > issued_wall_ns {
                return Err(DatasetError::CutViolation {
                    detail: format!(
                        "posing {} last_observation_wall_ns ({obs_ns}) post-dates issued_wall_ns ({issued_wall_ns})",
                        posing_id.0
                    ),
                });
            }
        }
        Ok(PosingIssuance {
            posing_id,
            issued_cut,
            issued_permitted_step,
            issued_wall_ns,
            last_observation_wall_ns,
        })
    }

    pub fn posing_id(&self) -> PosingId {
        self.posing_id
    }

    pub fn issued_cut(&self) -> Cut {
        self.issued_cut
    }

    pub fn issued_permitted_step(&self) -> u64 {
        self.issued_permitted_step
    }

    pub fn issued_wall_ns(&self) -> u64 {
        self.issued_wall_ns
    }

    pub fn last_observation_wall_ns(&self) -> Option<u64> {
        self.last_observation_wall_ns
    }

    /// Elapsed nanoseconds between the last prior observation and the actual issuance cut.
    pub fn observation_age_ns(&self) -> Option<u64> {
        self.last_observation_wall_ns
            .and_then(|obs| self.issued_wall_ns.checked_sub(obs))
    }
}

/// Causal epistemic role of a posing relative to a model checkpoint's authenticated
/// `selection_cut` (`World/Statement.lean`, `NORTH_STAR_AND_REALITY.md` §2: continuous prequential
/// learning with ZERO arbitrary percentage or wall-clock split thresholds!).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CausalEvaluationRole {
    /// Posing was issued strictly before `selection_cut`: eligible for fitting/selection ONLY on
    /// assessments whose `evaluation_cut <= selection_cut` (never peeking at later revelations!).
    PriorToSelectionCut,
    /// Posing was issued at or after `selection_cut`: causally out-of-sample for any model
    /// checkpoint selected using information strictly up to `selection_cut` (retaining BOTH
    /// resolved and right-censored posings with zero dependence on future resolution!).
    OutOfSampleFromSelectionCut,
}

/// Cut-authenticated causal evaluation population bound to a posing rule and checkpoint
/// `selection_cut` (`sierra-centre-a399a10.md` §1; zero arbitrary split thresholds).
///
/// Supports both single-checkpoint evaluation and continuous prequential/rolling checkpoint
/// schedules (`selection_cut_1 <= selection_cut_2 <= ...`) where every posing is scored under the
/// latest checkpoint selected strictly at or before its `issued_cut`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecisionPopulation {
    pub population_id: String,
    pub posing_rule_digest: Digest,
    /// Authenticated tape cut up to which model weights / checkpoints may be fitted and selected.
    pub selection_cut: Cut,
    /// Optional authenticated upper cut closing an evaluation window (for rolling/prequential
    /// windows `[selection_cut, end_cut)`). `None` keeps the evaluation horizon open-ended.
    pub window_end_cut: Option<Cut>,
}

impl DecisionPopulation {
    /// Construct and authenticate a [`DecisionPopulation`] strictly against `dataset`'s cut chain.
    pub fn authenticated_on(
        dataset: &Dataset,
        population_id: impl Into<String>,
        posing_rule_digest: Digest,
        selection_cut: Cut,
        window_end_cut: Option<Cut>,
    ) -> Result<Self, DatasetError> {
        let population_id = population_id.into();
        if population_id.is_empty() {
            return Err(DatasetError::ContractViolation {
                detail: "DecisionPopulation requires non-empty population_id".to_owned(),
            });
        }
        dataset.assert_authenticated_cut(selection_cut)?;
        if let Some(end_cut) = window_end_cut {
            dataset.assert_authenticated_cut(end_cut)?;
            if end_cut.next <= selection_cut.next {
                return Err(DatasetError::CutViolation {
                    detail: format!(
                        "DecisionPopulation window_end_cut ({}) must strictly follow selection_cut ({})",
                        end_cut.next.0, selection_cut.next.0
                    ),
                });
            }
        }
        Ok(DecisionPopulation {
            population_id,
            posing_rule_digest,
            selection_cut,
            window_end_cut,
        })
    }

    /// Classify a posing strictly by its authenticated `issued_cut` relative to `selection_cut`
    /// (ZERO dependence on future outcome revelation and ZERO arbitrary wall-clock thresholds!).
    pub fn classify_issuance(&self, issuance: &PosingIssuance) -> Option<CausalEvaluationRole> {
        if issuance.issued_cut.next < self.selection_cut.next {
            return Some(CausalEvaluationRole::PriorToSelectionCut);
        }
        if let Some(end_cut) = self.window_end_cut {
            if issuance.issued_cut.next >= end_cut.next {
                return None;
            }
        }
        Some(CausalEvaluationRole::OutOfSampleFromSelectionCut)
    }

    /// True iff `assessment` is causally visible to a model selected at `self.selection_cut`
    /// without peeking past `selection_cut` (`assessment.evaluation_cut.next <= selection_cut.next`).
    pub fn assessment_visible_at_selection(&self, assessment: &Assessment) -> bool {
        assessment.evaluation_cut.next <= self.selection_cut.next
    }
}

/// Immutable cut-indexed dataset binding its reconstruction inputs (`2026-12-07-dataset-fold.md` §2).
///
/// Holds references (`Cut`, `Seq`) to tape evidence — never copies raw payloads into feature rows.
/// Maintains an authenticated cut chain (`cut_history: BTreeMap<Seq, Digest>`) so every posing,
/// forecast, assessment, authorization, and transform cut is authenticated along one tape prefix:
/// two distinct digests at the same ordinal are impossible by construction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dataset {
    /// The tape cut through which this dataset has been folded.
    pub tape_cut: Cut,
    /// Authenticated history of `(Seq -> Digest)` along this tape's single prefix chain.
    cut_history: BTreeMap<Seq, Digest>,
    /// Digest binding the sourced rows / evaluator version used.
    pub evaluator_version_digest: Digest,
    /// Digest binding the posing rule set.
    pub posing_rule_digest: Digest,
    /// Digest binding the permitted-information projection term.
    pub projection_digest: Digest,
    posings: BTreeMap<PosingId, Posing>,
    forecasts: BTreeMap<ForecastId, Forecast>,
    /// Keyed by `(posing_id, evaluation_cut.next)` so earlier assessments are NEVER overwritten.
    assessments: BTreeMap<(PosingId, Seq), Assessment>,
    identity_links: Vec<IdentityLink>,
    /// Constitutive `WeightBundle` authorizations recorded strictly via `Fold::step_record`.
    recorded_authorizations: BTreeMap<Seq, RecordedAuthorization>,
    /// Constitutive semantic-block transform attestations recorded strictly via `Fold::step_record`.
    recorded_transforms: BTreeMap<Seq, RecordedTransformAttestation>,
    /// Functional uniqueness map `(encoder_digest.0, payload_digest.0) -> output_blocks_digest`.
    transforms_by_input: BTreeMap<([u8; 32], [u8; 32]), Digest>,
    /// Constitutive live pre-determination forecast issuances recorded strictly via `Fold::step_record`.
    recorded_forecast_statements: BTreeMap<Seq, RecordedForecastStatement>,
    /// Constitutive law-family provenance-atom bounds recorded strictly via `Fold::step_record`.
    recorded_law_atoms: BTreeMap<Seq, RecordedLawAtomBound>,
    /// Uniqueness map `atom_id -> (law_family_digest, max_prob_in_admitted_family)` refusing
    /// conflicting specifications for the same provenance atom across `Dataset`.
    law_atoms_by_id: BTreeMap<String, (Digest, ExactRat)>,
}

impl Dataset {
    /// Create a fresh dataset anchored at `Cut::empty()` (record 0).
    pub fn new(
        evaluator_version_digest: Digest,
        posing_rule_digest: Digest,
        projection_digest: Digest,
    ) -> Self {
        let empty = Cut::empty();
        let mut cut_history = BTreeMap::new();
        cut_history.insert(empty.next, empty.digest);
        Dataset {
            tape_cut: empty,
            cut_history,
            evaluator_version_digest,
            posing_rule_digest,
            projection_digest,
            posings: BTreeMap::new(),
            forecasts: BTreeMap::new(),
            assessments: BTreeMap::new(),
            identity_links: Vec::new(),
            recorded_authorizations: BTreeMap::new(),
            recorded_transforms: BTreeMap::new(),
            transforms_by_input: BTreeMap::new(),
            recorded_forecast_statements: BTreeMap::new(),
            recorded_law_atoms: BTreeMap::new(),
            law_atoms_by_id: BTreeMap::new(),
        }
    }

    pub(crate) fn validate_recorded_authorization(
        &self,
        auth: &RecordedAuthorization,
    ) -> Result<(), DatasetError> {
        let zero = Digest([0u8; 32]);
        if auth.authorized_scope.is_empty() {
            return Err(DatasetError::ContractViolation {
                detail: "RecordedAuthorization requires non-empty authorized_scope".to_owned(),
            });
        }
        if auth.bundle_digest == zero || auth.authorization_digest == zero {
            return Err(DatasetError::ContractViolation {
                detail:
                    "RecordedAuthorization refuses all-zero bundle_digest or authorization_digest"
                        .to_owned(),
            });
        }
        if auth.record_seq >= auth.recorded_at_cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "RecordedAuthorization seq {} >= recorded_at_cut {}",
                    auth.record_seq.0, auth.recorded_at_cut.next.0
                ),
            });
        }
        if let Some(existing) = self.recorded_authorizations.get(&auth.record_seq) {
            if existing != auth {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "conflicting RecordedAuthorization at seq {}",
                        auth.record_seq.0
                    ),
                });
            }
        }
        Ok(())
    }

    pub(crate) fn insert_recorded_authorization(&mut self, auth: RecordedAuthorization) {
        self.recorded_authorizations.insert(auth.record_seq, auth);
    }

    pub(crate) fn validate_recorded_transform(
        &self,
        att: &RecordedTransformAttestation,
    ) -> Result<(), DatasetError> {
        let zero = Digest([0u8; 32]);
        if att.encoder_digest == zero
            || att.payload_digest == zero
            || att.output_blocks_digest == zero
            || att.transform_digest == zero
        {
            return Err(DatasetError::ContractViolation {
                detail: "RecordedTransformAttestation refuses all-zero digests".to_owned(),
            });
        }
        if att.record_seq >= att.recorded_at_cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "RecordedTransformAttestation seq {} >= recorded_at_cut {}",
                    att.record_seq.0, att.recorded_at_cut.next.0
                ),
            });
        }
        if let Some(existing) = self.recorded_transforms.get(&att.record_seq) {
            if existing != att {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "conflicting RecordedTransformAttestation at seq {}",
                        att.record_seq.0
                    ),
                });
            }
        }
        let key = (att.encoder_digest.0, att.payload_digest.0);
        if let Some(&prev_out) = self.transforms_by_input.get(&key) {
            if prev_out != att.output_blocks_digest {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "conflicting semantic-block transform output for encoder {} on payload {}: existing {} vs new {}",
                        att.encoder_digest,
                        att.payload_digest,
                        prev_out,
                        att.output_blocks_digest
                    ),
                });
            }
        }
        Ok(())
    }

    pub(crate) fn insert_recorded_transform(&mut self, att: RecordedTransformAttestation) {
        self.transforms_by_input.insert(
            (att.encoder_digest.0, att.payload_digest.0),
            att.output_blocks_digest,
        );
        self.recorded_transforms.insert(att.record_seq, att);
    }

    pub(crate) fn validate_recorded_forecast_statement(
        &self,
        stmt: &RecordedForecastStatement,
    ) -> Result<(), DatasetError> {
        let zero = Digest([0u8; 32]);
        if stmt.scope_id.is_empty() {
            return Err(DatasetError::ContractViolation {
                detail: "RecordedForecastStatement requires non-empty scope_id".to_owned(),
            });
        }
        if stmt.model_bundle_digest == zero
            || stmt.credal_family_digest == zero
            || stmt.lineage_digest == zero
        {
            return Err(DatasetError::ContractViolation {
                detail: "RecordedForecastStatement refuses all-zero digests".to_owned(),
            });
        }
        if stmt.record_seq >= stmt.recorded_at_cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "RecordedForecastStatement seq {} >= recorded_at_cut {}",
                    stmt.record_seq.0, stmt.recorded_at_cut.next.0
                ),
            });
        }
        if let AnswerValue::Distribution(ref entries) = stmt.predicted_answer {
            if entries.is_empty() {
                return Err(DatasetError::ContractViolation {
                    detail: "RecordedForecastStatement Distribution cannot be empty".to_owned(),
                });
            }
            let mut sum = ExactRat::ZERO;
            for (lbl, p) in entries {
                if lbl.is_empty() || *p < ExactRat::ZERO || *p > ExactRat::ONE {
                    return Err(DatasetError::ContractViolation {
                        detail: format!(
                            "RecordedForecastStatement invalid Distribution entry ({lbl:?}, {p})"
                        ),
                    });
                }
                sum = sum.checked_add(*p)?;
            }
            if sum != ExactRat::ONE {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "RecordedForecastStatement Distribution sums to {sum}, expected 1"
                    ),
                });
            }
        }
        if let Some(existing) = self.recorded_forecast_statements.get(&stmt.record_seq) {
            if existing != stmt {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "conflicting RecordedForecastStatement at seq {}",
                        stmt.record_seq.0
                    ),
                });
            }
        }
        Ok(())
    }

    pub(crate) fn insert_recorded_forecast_statement(&mut self, stmt: RecordedForecastStatement) {
        self.recorded_forecast_statements
            .insert(stmt.record_seq, stmt);
    }

    pub(crate) fn validate_recorded_law_atom(
        &self,
        atom: &RecordedLawAtomBound,
    ) -> Result<(), DatasetError> {
        let zero = Digest([0u8; 32]);
        if atom.atom_id.is_empty() {
            return Err(DatasetError::ContractViolation {
                detail: "RecordedLawAtomBound requires non-empty atom_id".to_owned(),
            });
        }
        if atom.law_family_digest == zero {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "RecordedLawAtomBound `{}` refuses all-zero law_family_digest",
                    atom.atom_id
                ),
            });
        }
        if atom.max_prob_in_admitted_family < ExactRat::ZERO
            || atom.max_prob_in_admitted_family > ExactRat::ONE
        {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "RecordedLawAtomBound `{}` probability {} outside [0, 1]",
                    atom.atom_id, atom.max_prob_in_admitted_family
                ),
            });
        }
        if atom.record_seq >= atom.recorded_at_cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "RecordedLawAtomBound seq {} >= recorded_at_cut {}",
                    atom.record_seq.0, atom.recorded_at_cut.next.0
                ),
            });
        }
        if let Some(existing) = self.recorded_law_atoms.get(&atom.record_seq) {
            if existing != atom {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "conflicting RecordedLawAtomBound at seq {}",
                        atom.record_seq.0
                    ),
                });
            }
        }
        if let Some(&(prev_fam, prev_prob)) = self.law_atoms_by_id.get(&atom.atom_id) {
            if prev_fam != atom.law_family_digest || prev_prob != atom.max_prob_in_admitted_family {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "conflicting RecordedLawAtomBound for atom `{}`: existing ({prev_fam}, {prev_prob}) vs new ({}, {})",
                        atom.atom_id, atom.law_family_digest, atom.max_prob_in_admitted_family
                    ),
                });
            }
        }
        Ok(())
    }

    pub(crate) fn insert_recorded_law_atom(&mut self, atom: RecordedLawAtomBound) {
        self.law_atoms_by_id.insert(
            atom.atom_id.clone(),
            (atom.law_family_digest, atom.max_prob_in_admitted_family),
        );
        self.recorded_law_atoms.insert(atom.record_seq, atom);
    }

    /// Look up a recorded constitutive law-family provenance-atom bound at `seq`.
    pub fn recorded_law_atom(&self, seq: Seq) -> Option<&RecordedLawAtomBound> {
        self.recorded_law_atoms.get(&seq)
    }

    pub fn recorded_law_atoms(&self) -> &BTreeMap<Seq, RecordedLawAtomBound> {
        &self.recorded_law_atoms
    }

    /// Look up a recorded constitutive pre-determination forecast statement at `seq`.
    pub fn recorded_forecast_statement(&self, seq: Seq) -> Option<&RecordedForecastStatement> {
        self.recorded_forecast_statements.get(&seq)
    }

    pub fn recorded_forecast_statements(&self) -> &BTreeMap<Seq, RecordedForecastStatement> {
        &self.recorded_forecast_statements
    }

    /// Look up a recorded constitutive `WeightBundle` authorization at `seq`.
    pub fn recorded_authorization(&self, seq: Seq) -> Option<&RecordedAuthorization> {
        self.recorded_authorizations.get(&seq)
    }

    pub fn recorded_authorizations(&self) -> &BTreeMap<Seq, RecordedAuthorization> {
        &self.recorded_authorizations
    }

    /// Look up a recorded constitutive semantic-block transform attestation at `seq`.
    pub fn recorded_transform(&self, seq: Seq) -> Option<&RecordedTransformAttestation> {
        self.recorded_transforms.get(&seq)
    }

    pub fn recorded_transforms(&self) -> &BTreeMap<Seq, RecordedTransformAttestation> {
        &self.recorded_transforms
    }

    /// Look up the uniquely attested `output_blocks_digest` for `(encoder_digest, payload_digest)`.
    pub fn verified_transform_output_digest(
        &self,
        encoder_digest: Digest,
        payload_digest: Digest,
    ) -> Option<Digest> {
        self.transforms_by_input
            .get(&(encoder_digest.0, payload_digest.0))
            .copied()
    }

    /// Pure read-only preview of `step_authenticated_cut` without mutating `self`.
    pub fn preview_step_authenticated_cut(
        &self,
        at: Stamp,
        what: &What,
    ) -> Result<Cut, DatasetError> {
        self.tape_cut
            .after(at, what)
            .ok_or_else(|| DatasetError::CutViolation {
                detail: "tape sequence space exhausted".to_owned(),
            })
    }

    /// Pure read-only validation of a batch of posings that will be inserted immediately after
    /// advancing the authenticated cut to `next_cut` (enables O(log N) atomic `Fold::step_record`
    /// with zero `Dataset` cloning).
    pub fn validate_posing_batch(
        &self,
        next_cut: Cut,
        posings: &[Posing],
    ) -> Result<(), DatasetError> {
        let mut batch_seen: BTreeMap<PosingId, &Posing> = BTreeMap::new();
        for posing in posings {
            if posing.input_cut != next_cut {
                self.assert_authenticated_cut(posing.input_cut)?;
            }
            if let Some(existing) = self.posings.get(&posing.id) {
                if existing != posing {
                    return Err(DatasetError::ContractViolation {
                        detail: format!(
                            "posing {} already registered with different definition",
                            posing.id.0
                        ),
                    });
                }
            }
            if let Some(prev) = batch_seen.get(&posing.id) {
                if *prev != posing {
                    return Err(DatasetError::ContractViolation {
                        detail: format!(
                            "duplicate conflicting posing {} in same fold step",
                            posing.id.0
                        ),
                    });
                }
            } else {
                batch_seen.insert(posing.id, posing);
            }
        }
        Ok(())
    }

    /// Advance the authenticated tape cut by exactly one record (`tape_cut.after(at, what)`).
    ///
    /// This is the ONLY way `tape_cut` advances, guaranteeing a single cryptographic chain of
    /// prefix digests — two distinct digests at the same ordinal can never both be accepted.
    pub fn step_authenticated_cut(&mut self, at: Stamp, what: &What) -> Result<Cut, DatasetError> {
        let next = self.preview_step_authenticated_cut(at, what)?;
        self.cut_history.insert(next.next, next.digest);
        self.tape_cut = next;
        Ok(next)
    }

    /// Verify that `cut` belongs to this dataset's authenticated tape prefix chain.
    pub fn assert_authenticated_cut(&self, cut: Cut) -> Result<(), DatasetError> {
        match self.cut_history.get(&cut.next) {
            Some(expected) if *expected == cut.digest => Ok(()),
            Some(expected) => Err(DatasetError::CutViolation {
                detail: format!(
                    "cut digest mismatch at ordinal {}: authenticated {expected}, got {}",
                    cut.next.0, cut.digest
                ),
            }),
            None => Err(DatasetError::CutViolation {
                detail: format!(
                    "cut ordinal {} is not authenticated on this dataset (head={})",
                    cut.next.0, self.tape_cut.next.0
                ),
            }),
        }
    }

    /// Look up the authenticated cut at ordinal `seq`, if folded.
    pub fn authenticated_cut_at(&self, seq: Seq) -> Option<Cut> {
        self.cut_history
            .get(&seq)
            .map(|&digest| Cut { next: seq, digest })
    }

    /// Register a posing at its authenticated `input_cut`.
    pub fn add_posing(&mut self, posing: Posing) -> Result<(), DatasetError> {
        self.assert_authenticated_cut(posing.input_cut)?;
        if let Some(existing) = self.posings.get(&posing.id) {
            if existing == &posing {
                return Ok(());
            }
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "posing {} already registered with different definition",
                    posing.id.0
                ),
            });
        }
        self.posings.insert(posing.id, posing);
        Ok(())
    }

    /// Register an issued forecast bound to a known posing and authenticated `publication_cut`.
    pub fn add_forecast(&mut self, forecast: Forecast) -> Result<(), DatasetError> {
        self.assert_authenticated_cut(forecast.publication_cut)?;
        let Some(posing) = self.posings.get(&forecast.posing_id) else {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "forecast {} references unknown posing {}",
                    forecast.id.0, forecast.posing_id.0
                ),
            });
        };
        if forecast.publication_cut.next < posing.input_cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "forecast {} publication_cut {} precedes posing {} input_cut {}",
                    forecast.id.0,
                    forecast.publication_cut.next.0,
                    posing.id.0,
                    posing.input_cut.next.0
                ),
            });
        }
        if forecast.credal_lower > forecast.point_estimate
            || forecast.point_estimate > forecast.credal_upper
        {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "forecast {} point estimate {} outside credal interval [{}, {}]",
                    forecast.id.0,
                    forecast.point_estimate,
                    forecast.credal_lower,
                    forecast.credal_upper
                ),
            });
        }
        if let Some(existing) = self.forecasts.get(&forecast.id) {
            if existing == &forecast {
                return Ok(());
            }
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "forecast {} already registered with different value",
                    forecast.id.0
                ),
            });
        }
        self.forecasts.insert(forecast.id, forecast);
        Ok(())
    }

    /// Record an assessment at authenticated `evaluation_cut` without mutating earlier cuts.
    pub fn add_assessment(&mut self, assessment: Assessment) -> Result<(), DatasetError> {
        self.assert_authenticated_cut(assessment.evaluation_cut)?;
        let Some(posing) = self.posings.get(&assessment.posing_id) else {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "assessment references unknown posing {}",
                    assessment.posing_id.0
                ),
            });
        };
        if assessment.evaluation_cut.next < posing.input_cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "assessment evaluation_cut {} precedes posing {} input_cut {}",
                    assessment.evaluation_cut.next.0, posing.id.0, posing.input_cut.next.0
                ),
            });
        }
        for seq in &assessment.evidence_seqs {
            if *seq >= assessment.evaluation_cut.next {
                return Err(DatasetError::CutViolation {
                    detail: format!(
                        "assessment at cut {} cites future evidence record {}",
                        assessment.evaluation_cut.next.0, seq.0
                    ),
                });
            }
        }
        if let AnswerSupport::Established { ref value, .. } = assessment.support {
            if !value.matches_type(&posing.query.answer_type) {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "established value {:?} does not match query answer_type {:?}",
                        value, posing.query.answer_type
                    ),
                });
            }
        }
        let key = (assessment.posing_id, assessment.evaluation_cut.next);
        if let Some(existing) = self.assessments.get(&key) {
            if existing == &assessment {
                return Ok(());
            }
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "attempted to mutate immutable assessment for posing {} at cut {}",
                    assessment.posing_id.0, assessment.evaluation_cut.next.0
                ),
            });
        }
        self.assessments.insert(key, assessment);
        Ok(())
    }

    pub fn add_identity_link(&mut self, link: IdentityLink) {
        self.identity_links.push(link);
    }

    pub fn posings(&self) -> &BTreeMap<PosingId, Posing> {
        &self.posings
    }

    pub fn forecasts(&self) -> &BTreeMap<ForecastId, Forecast> {
        &self.forecasts
    }

    pub fn identity_links(&self) -> &[IdentityLink] {
        &self.identity_links
    }

    /// Retrieve the exact assessment at `(posing_id, cut_seq)`, if recorded.
    pub fn assessment_at(&self, posing_id: PosingId, cut_seq: Seq) -> Option<&Assessment> {
        self.assessments.get(&(posing_id, cut_seq))
    }

    /// All assessments recorded for a posing in ascending evaluation-cut order.
    pub fn assessments_for(&self, posing_id: PosingId) -> Vec<&Assessment> {
        self.assessments
            .range((posing_id, Seq(0))..=(posing_id, Seq(u64::MAX)))
            .map(|(_, a)| a)
            .collect()
    }

    /// The least evaluation cut at or after `posing.input_cut` that establishes an answer
    /// (preliminary or final), per §2.
    pub fn first_establishing_assessment(&self, posing_id: PosingId) -> Option<&Assessment> {
        self.assessments_for(posing_id)
            .into_iter()
            .find(|a| matches!(a.support, AnswerSupport::Established { .. }))
    }

    /// The least evaluation cut that establishes a **final** answer under the authority's
    /// revision rule — distinct from [`Self::first_establishing_assessment`] when a ruling is
    /// initially preliminary or revised (§2).
    pub fn first_final_assessment(&self, posing_id: PosingId) -> Option<&Assessment> {
        self.assessments_for(posing_id).into_iter().find(|a| {
            matches!(
                a.support,
                AnswerSupport::Established {
                    finality: Finality::Final { .. },
                    ..
                }
            )
        })
    }

    /// Return a restricted prefix view of all posings and assessments with cut `<= prefix_cut.next`,
    /// after authenticating `prefix_cut` against this dataset's cut chain.
    pub fn restrict_to_cut(&self, prefix_cut: Cut) -> Result<Dataset, DatasetError> {
        self.assert_authenticated_cut(prefix_cut)?;
        let cut_history: BTreeMap<Seq, Digest> = self
            .cut_history
            .range(..=prefix_cut.next)
            .map(|(&s, &d)| (s, d))
            .collect();
        let mut sub = Dataset {
            tape_cut: prefix_cut,
            cut_history,
            evaluator_version_digest: self.evaluator_version_digest,
            posing_rule_digest: self.posing_rule_digest,
            projection_digest: self.projection_digest,
            posings: BTreeMap::new(),
            forecasts: BTreeMap::new(),
            assessments: BTreeMap::new(),
            identity_links: self.identity_links.clone(),
            recorded_authorizations: BTreeMap::new(),
            recorded_transforms: BTreeMap::new(),
            transforms_by_input: BTreeMap::new(),
            recorded_forecast_statements: BTreeMap::new(),
            recorded_law_atoms: BTreeMap::new(),
            law_atoms_by_id: BTreeMap::new(),
        };
        for (&seq, auth) in &self.recorded_authorizations {
            if seq < prefix_cut.next && auth.recorded_at_cut.next <= prefix_cut.next {
                sub.recorded_authorizations.insert(seq, auth.clone());
            }
        }
        for (&seq, att) in &self.recorded_transforms {
            if seq < prefix_cut.next && att.recorded_at_cut.next <= prefix_cut.next {
                sub.transforms_by_input.insert(
                    (att.encoder_digest.0, att.payload_digest.0),
                    att.output_blocks_digest,
                );
                sub.recorded_transforms.insert(seq, att.clone());
            }
        }
        for (&seq, stmt) in &self.recorded_forecast_statements {
            if seq < prefix_cut.next && stmt.recorded_at_cut.next <= prefix_cut.next {
                sub.recorded_forecast_statements.insert(seq, stmt.clone());
            }
        }
        for (&seq, atom) in &self.recorded_law_atoms {
            if seq < prefix_cut.next && atom.recorded_at_cut.next <= prefix_cut.next {
                sub.law_atoms_by_id.insert(
                    atom.atom_id.clone(),
                    (atom.law_family_digest, atom.max_prob_in_admitted_family),
                );
                sub.recorded_law_atoms.insert(seq, atom.clone());
            }
        }
        for (id, p) in &self.posings {
            if p.input_cut.next <= prefix_cut.next {
                sub.posings.insert(*id, p.clone());
            }
        }
        for (id, f) in &self.forecasts {
            if f.publication_cut.next <= prefix_cut.next && sub.posings.contains_key(&f.posing_id) {
                sub.forecasts.insert(*id, f.clone());
            }
        }
        for ((pid, cseq), a) in &self.assessments {
            if *cseq <= prefix_cut.next && sub.posings.contains_key(pid) {
                sub.assessments.insert((*pid, *cseq), a.clone());
            }
        }
        Ok(sub)
    }
}
