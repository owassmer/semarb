//! Kernel-native opaque entity identities and the five canonical fold objects
//! (`2026-12-07-dataset-fold.md` §2, `2026-12-07-lcf-kernel-spec.md` §3):
//! `EntityKey`, `Query`, `Posing`, `Forecast`, `Assessment`, and `Dataset`.
//!
//! Invariants enforced by construction:
//! - **Zero stringly-typed `SubjectId`:** every entity is an opaque [`EntityKey`] extracted
//!   directly from `exact::name::*` / `exact::history::Mechanism` (bytes used strictly for
//!   equality/routing — NEVER parsed as meaning, guaranteeing Gate §6.4 renaming equivariance!).
//! - **Zero `ExactRat` duplication:** every rational is arbitrary-precision `exact::num::Q`.
//! - **Explicit `revises: Opt<Scoped>` tracking:** `Dataset::revisions_of` preserves the full
//!   revision chain so an earlier `preliminary == Some(false)` entry is NEVER mistaken for final
//!   if later revised.
//! - **Immutable cut-indexed assessments:** later evidence adds assessments at its own cut and
//!   never mutates or erases earlier cuts.

use std::collections::BTreeMap;
use std::fmt;

use exact::history::Mechanism;
use exact::name::{Agreement, Asset, Party, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::ProvisionId;
use tape::record::{Cut, Digest, Seq, Stamp, What};

use crate::clock::{ClockInstant, TemporalOrder};
use crate::coverage::CoverageClaimId;
use crate::num_util::{q_gt, q_lt, q_to_ratio_string};
use crate::DatasetError;

/// Opaque `(registry, code)` bytes extracted from `exact::name::Scoped` solely for map indexing,
/// revision tracking, and lossless serialization (NEVER inspected as surface meaning!).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OpaqueScopedKey {
    registry: Vec<u8>,
    code: Vec<u8>,
}

impl OpaqueScopedKey {
    pub fn from_scoped(s: &Scoped) -> Self {
        OpaqueScopedKey {
            registry: s.registry().to_vec(),
            code: s.code().to_vec(),
        }
    }

    pub fn from_bytes(registry: impl Into<Vec<u8>>, code: impl Into<Vec<u8>>) -> Self {
        OpaqueScopedKey {
            registry: registry.into(),
            code: code.into(),
        }
    }

    pub fn registry(&self) -> &[u8] {
        &self.registry
    }

    pub fn code(&self) -> &[u8] {
        &self.code
    }
}

impl fmt::Debug for OpaqueScopedKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OpaqueScopedKey")
            .field("registry", &String::from_utf8_lossy(&self.registry))
            .field("code", &String::from_utf8_lossy(&self.code))
            .finish()
    }
}

/// Kind of entity addressed by an opaque [`EntityKey`], matching `exact::history::Mechanism` 1:1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EntityKind {
    VenueListing,
    Agreement,
    Account,
    Rail,
    Source,
    Asset,
    Party,
    PublisherQuantity,
    PowerProvision,
    Desk,
    Arrival,
    Reader,
}

impl EntityKind {
    pub fn as_tag(self) -> u8 {
        match self {
            EntityKind::VenueListing => 0,
            EntityKind::Agreement => 1,
            EntityKind::Account => 2,
            EntityKind::Rail => 3,
            EntityKind::Source => 4,
            EntityKind::Asset => 5,
            EntityKind::Party => 6,
            EntityKind::PublisherQuantity => 7,
            EntityKind::PowerProvision => 8,
            EntityKind::Desk => 9,
            EntityKind::Arrival => 10,
            EntityKind::Reader => 11,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            EntityKind::VenueListing => "VenueListing",
            EntityKind::Agreement => "Agreement",
            EntityKind::Account => "Account",
            EntityKind::Rail => "Rail",
            EntityKind::Source => "Source",
            EntityKind::Asset => "Asset",
            EntityKind::Party => "Party",
            EntityKind::PublisherQuantity => "PublisherQuantity",
            EntityKind::PowerProvision => "PowerProvision",
            EntityKind::Desk => "Desk",
            EntityKind::Arrival => "Arrival",
            EntityKind::Reader => "Reader",
        }
    }
}

/// Opaque entity identity replacing stringly-typed `SubjectId`: carries ONLY `EntityKind` and
/// opaque `exact::name` byte-pair keys for equality/routing (zero surface-string inspection!).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EntityKey {
    kind: EntityKind,
    primary: OpaqueScopedKey,
    secondary: Option<OpaqueScopedKey>,
}

impl EntityKey {
    pub fn opaque(
        kind: EntityKind,
        registry: impl Into<Vec<u8>>,
        code: impl Into<Vec<u8>>,
    ) -> Self {
        EntityKey {
            kind,
            primary: OpaqueScopedKey::from_bytes(registry, code),
            secondary: None,
        }
    }

    pub fn opaque_pair(
        kind: EntityKind,
        primary: OpaqueScopedKey,
        secondary: OpaqueScopedKey,
    ) -> Self {
        EntityKey {
            kind,
            primary,
            secondary: Some(secondary),
        }
    }

    pub fn from_agreement(kind: EntityKind, a: &Agreement) -> Self {
        EntityKey {
            kind,
            primary: OpaqueScopedKey::from_scoped(a.id()),
            secondary: None,
        }
    }

    pub fn from_source(s: &Source) -> Self {
        EntityKey {
            kind: EntityKind::Source,
            primary: OpaqueScopedKey::from_scoped(s.id()),
            secondary: None,
        }
    }

    pub fn from_asset(a: &Asset) -> Self {
        EntityKey {
            kind: EntityKind::Asset,
            primary: OpaqueScopedKey::from_scoped(a.id()),
            secondary: None,
        }
    }

    pub fn from_party(p: &Party) -> Self {
        EntityKey {
            kind: EntityKind::Party,
            primary: OpaqueScopedKey::from_scoped(p.id()),
            secondary: None,
        }
    }

    pub fn from_publisher(party: &Party, quantity: &Quantity) -> Self {
        EntityKey {
            kind: EntityKind::PublisherQuantity,
            primary: OpaqueScopedKey::from_scoped(party.id()),
            secondary: Some(OpaqueScopedKey::from_scoped(quantity.id())),
        }
    }

    pub fn from_power(agreement: &Agreement, provision: &ProvisionId) -> Self {
        EntityKey {
            kind: EntityKind::PowerProvision,
            primary: OpaqueScopedKey::from_scoped(agreement.id()),
            secondary: Some(OpaqueScopedKey::from_bytes(
                provision.source.id().code().to_vec(),
                provision.locator.bytes().to_vec(),
            )),
        }
    }

    /// Exhaustive 1:1 projection from `exact::history::Mechanism` (zero wildcards!).
    pub fn from_mechanism(m: &Mechanism) -> Self {
        match m {
            Mechanism::Publisher { party, quantity } => Self::from_publisher(party, quantity),
            Mechanism::Power {
                agreement,
                provision,
            } => Self::from_power(agreement, provision),
            Mechanism::Venue { listing } => Self::from_agreement(EntityKind::VenueListing, listing),
            Mechanism::Rail { rail_agreement } => {
                Self::from_agreement(EntityKind::Rail, rail_agreement)
            }
            Mechanism::Keeper { account } => Self::from_agreement(EntityKind::Account, account),
            Mechanism::Issuer { source } => Self::from_source(source),
            Mechanism::Parties { agreement } => {
                Self::from_agreement(EntityKind::Agreement, agreement)
            }
            Mechanism::Desk => {
                EntityKey::opaque(EntityKind::Desk, b"desk".to_vec(), b"self".to_vec())
            }
            Mechanism::Arrival => {
                EntityKey::opaque(EntityKind::Arrival, b"desk".to_vec(), b"arrival".to_vec())
            }
            Mechanism::Reader => {
                EntityKey::opaque(EntityKind::Reader, b"desk".to_vec(), b"reader".to_vec())
            }
        }
    }

    pub fn kind(&self) -> EntityKind {
        self.kind
    }

    pub fn primary(&self) -> &OpaqueScopedKey {
        &self.primary
    }

    pub fn secondary(&self) -> Option<&OpaqueScopedKey> {
        self.secondary.as_ref()
    }
}

/// Cross-source identity linkage status: constitutive evidence or explicit proposal (never string matching).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IdentityLink {
    Constitutive {
        lhs: EntityKey,
        rhs: EntityKey,
        authority_row: String,
        evidence_seqs: Vec<Seq>,
    },
    Proposed {
        lhs: EntityKey,
        rhs: EntityKey,
        proposal_ref: String,
    },
}

/// Which version/authority rule governs a posing's evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum VersionRule {
    FixedAtInputCut,
    GoverningTargetAtEvaluation { authority_rule_id: String },
}

/// Expected answer type of a typed schema query.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AnswerType {
    Boolean,
    /// Exact graded/scalar payoff in arbitrary-precision `exact::num::Q`.
    GradedRational {
        unit: String,
    },
    /// Exact timestamp on an explicit clock.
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

/// Typed answer value at the precision its writer states (arbitrary-precision `exact::num::Q`).
#[derive(Clone, PartialEq, Eq)]
pub enum AnswerValue {
    Boolean(bool),
    GradedRational { value: Q, unit: String },
    Instant(ClockInstant),
    Symbol { vocabulary: String, token: String },
    CashCompletionVector(Vec<Q>),
    Distribution(Vec<(String, Q)>),
}

impl fmt::Debug for AnswerValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AnswerValue::Boolean(b) => f.debug_tuple("Boolean").field(b).finish(),
            AnswerValue::GradedRational { value, unit } => f
                .debug_struct("GradedRational")
                .field("value", &q_to_ratio_string(value))
                .field("unit", unit)
                .finish(),
            AnswerValue::Instant(i) => f.debug_tuple("Instant").field(i).finish(),
            AnswerValue::Symbol { vocabulary, token } => f
                .debug_struct("Symbol")
                .field("vocabulary", vocabulary)
                .field("token", token)
                .finish(),
            AnswerValue::CashCompletionVector(v) => {
                let strs: Vec<String> = v.iter().map(q_to_ratio_string).collect();
                f.debug_tuple("CashCompletionVector").field(&strs).finish()
            }
            AnswerValue::Distribution(entries) => {
                let strs: Vec<(&str, String)> = entries
                    .iter()
                    .map(|(k, p)| (k.as_str(), q_to_ratio_string(p)))
                    .collect();
                f.debug_tuple("Distribution").field(&strs).finish()
            }
        }
    }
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
                let zero = Q::zero();
                let one = Q::one();
                let mut sum = Q::zero();
                for (lbl, p) in entries {
                    if !labels.iter().any(|allowed| allowed == lbl) {
                        return false;
                    }
                    if q_lt(p, &zero) || q_gt(p, &one) {
                        return false;
                    }
                    sum = sum.add(p);
                }
                sum == one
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
    AtInstant(ClockInstant),
    Determination {
        horizon_end: Option<ClockInstant>,
        authority_namespace: String,
    },
    Continuation {
        horizon_ns: Option<u64>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QueryId(pub u64);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PosingId(pub u64);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ForecastId(pub u64);

/// Typed query of the schema.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Query {
    pub id: QueryId,
    pub schema_kind: String,
    pub entities: Vec<EntityKey>,
    pub answer_type: AnswerType,
    pub target: ValidTimeTarget,
}

/// A query bound to an input cut, target, and applicable version rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Posing {
    pub id: PosingId,
    pub query: Query,
    pub input_cut: Cut,
    pub version_rule: VersionRule,
    pub posing_rule_id: String,
    pub posing_rule_version: String,
    pub desk_action: Option<DeskActionAttribution>,
}

/// Attribution when a desk action resolves or influences an assessment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeskActionAttribution {
    pub action_key: String,
    pub policy_key: String,
    pub policy_support_summary: String,
    pub act_seq: Seq,
}

/// A prediction issued by a model or baseline at an explicit publication cut (arbitrary-precision `Q`).
#[derive(Clone, PartialEq, Eq)]
pub struct Forecast {
    pub id: ForecastId,
    pub posing_id: PosingId,
    pub model_id: String,
    pub model_version: String,
    pub scope_id: String,
    pub publication_cut: Cut,
    pub point_estimate: Q,
    pub credal_lower: Q,
    pub credal_upper: Q,
    pub lineage_digest: Digest,
}

impl fmt::Debug for Forecast {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Forecast")
            .field("id", &self.id)
            .field("posing_id", &self.posing_id)
            .field("point_estimate", &q_to_ratio_string(&self.point_estimate))
            .field("credal_lower", &q_to_ratio_string(&self.credal_lower))
            .field("credal_upper", &q_to_ratio_string(&self.credal_upper))
            .finish()
    }
}

/// Finality status of an established answer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Finality {
    Preliminary {
        authority_rule: String,
        remaining_premise: String,
    },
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

/// What evidence at an evaluation cut establishes for a posing.
#[derive(Clone, PartialEq, Eq)]
pub enum AnswerSupport {
    Established {
        value: AnswerValue,
        finality: Finality,
    },
    Enclosure {
        lower: Option<Q>,
        upper: Option<Q>,
        compatible_values: Option<Vec<AnswerValue>>,
        open_premises: Vec<OpenPremise>,
    },
    Conflict {
        conflicting_seqs: Vec<Seq>,
        readback_job: String,
    },
}

impl fmt::Debug for AnswerSupport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AnswerSupport::Established { value, finality } => f
                .debug_struct("Established")
                .field("value", value)
                .field("finality", finality)
                .finish(),
            AnswerSupport::Enclosure {
                lower,
                upper,
                compatible_values,
                open_premises,
            } => f
                .debug_struct("Enclosure")
                .field("lower", &lower.as_ref().map(q_to_ratio_string))
                .field("upper", &upper.as_ref().map(q_to_ratio_string))
                .field("compatible_values", compatible_values)
                .field("open_premises", open_premises)
                .finish(),
            AnswerSupport::Conflict {
                conflicting_seqs,
                readback_job,
            } => f
                .debug_struct("Conflict")
                .field("conflicting_seqs", conflicting_seqs)
                .field("readback_job", readback_job)
                .finish(),
        }
    }
}

/// Censoring state of an observation at an evaluation cut.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Censoring {
    Uncensored,
    RightCensored {
        endpoint_cut: Cut,
        prior_absence_evidence: Option<Vec<CoverageClaimId>>,
        still_due_horizon: Option<ClockInstant>,
    },
    IntervalCensored {
        lower_cut: Cut,
        upper_cut: Cut,
        evidence_seqs: Vec<Seq>,
    },
}

/// Separate arrival record for one authoritative occurrence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OccurrenceArrival {
    pub occurrence: OpaqueScopedKey,
    pub record_seq: Seq,
    pub writer_origin: String,
    pub channel: String,
    pub source_instant: Option<ClockInstant>,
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
    pub temporal_order: TemporalOrder,
    pub authority_lineage: Vec<String>,
}

/// **Sealed** constitutive `WeightBundle` activation authorization witness recorded onto `Dataset`
/// strictly through `Fold::step_record`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedAuthorization {
    pub(crate) record_seq: Seq,
    pub(crate) recorded_at_cut: Cut,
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

/// **Sealed** constitutive semantic-block transform attestation witness recorded onto `Dataset`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedTransformAttestation {
    pub(crate) record_seq: Seq,
    pub(crate) recorded_at_cut: Cut,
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

/// **Sealed** recorded pre-determination forecast statement stored strictly by `Fold::step_record`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedForecastStatement {
    pub(crate) record_seq: Seq,
    pub(crate) recorded_at_cut: Cut,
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

/// **Sealed** constitutive law-family provenance-atom upper bound recorded onto `Dataset` in `exact::num::Q`.
#[derive(Clone, PartialEq, Eq)]
pub struct RecordedLawAtomBound {
    pub(crate) record_seq: Seq,
    pub(crate) recorded_at_cut: Cut,
    pub(crate) atom_id: String,
    pub(crate) law_family_digest: Digest,
    pub(crate) max_prob_in_admitted_family: Q,
}

impl fmt::Debug for RecordedLawAtomBound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RecordedLawAtomBound")
            .field("record_seq", &self.record_seq)
            .field("atom_id", &self.atom_id)
            .field(
                "max_prob_in_admitted_family",
                &q_to_ratio_string(&self.max_prob_in_admitted_family),
            )
            .finish()
    }
}

impl RecordedLawAtomBound {
    pub fn record_seq(&self) -> Seq {
        self.record_seq
    }

    pub fn recorded_at_cut(&self) -> Cut {
        self.recorded_at_cut
    }

    pub fn atom_id(&self) -> &str {
        &self.atom_id
    }

    pub fn law_family_digest(&self) -> Digest {
        self.law_family_digest
    }

    pub fn max_prob_in_admitted_family(&self) -> &Q {
        &self.max_prob_in_admitted_family
    }
}

/// **Sealed** tape-recorded pre-determination forecast issuance witness.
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

/// Offline / historical replay forecast computed retrospectively (NEVER convertible into `RecordedForecastIssuance`).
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

/// **Sealed** causal issuance record stamping a posing strictly at its actual posing transition cut.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PosingIssuance {
    posing_id: PosingId,
    issued_cut: Cut,
    issued_permitted_step: u64,
    issued_wall_ns: u64,
    last_observation_wall_ns: Option<u64>,
}

impl PosingIssuance {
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
                    "posing {} issuance cut ({}, {}) must equal posing.input_cut ({}, {}); backdating forbidden",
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

    pub fn observation_age_ns(&self) -> Option<u64> {
        self.last_observation_wall_ns
            .and_then(|obs| self.issued_wall_ns.checked_sub(obs))
    }
}

/// Causal epistemic role of a posing relative to a model checkpoint's `selection_cut`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CausalEvaluationRole {
    PriorToSelectionCut,
    OutOfSampleFromSelectionCut,
}

/// Cut-authenticated causal evaluation population bound to a posing rule and checkpoint `selection_cut`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecisionPopulation {
    pub population_id: String,
    pub posing_rule_digest: Digest,
    pub selection_cut: Cut,
    pub window_end_cut: Option<Cut>,
}

impl DecisionPopulation {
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

    pub fn assessment_visible_at_selection(&self, assessment: &Assessment) -> bool {
        assessment.evaluation_cut.next <= self.selection_cut.next
    }
}

/// One revision link recording that `revising_seq` / `revising_id` revised `target_id`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RevisionRecord {
    pub revising_seq: Seq,
    pub recorded_at_cut: Cut,
    pub revising_id: OpaqueScopedKey,
}

/// Immutable cut-indexed dataset binding its reconstruction inputs and revision chains.
#[derive(Clone, PartialEq, Eq)]
pub struct Dataset {
    pub tape_cut: Cut,
    cut_history: BTreeMap<Seq, Digest>,
    pub evaluator_version_digest: Digest,
    pub posing_rule_digest: Digest,
    pub projection_digest: Digest,
    posings: BTreeMap<PosingId, Posing>,
    forecasts: BTreeMap<ForecastId, Forecast>,
    assessments: BTreeMap<(PosingId, Seq), Assessment>,
    identity_links: Vec<IdentityLink>,
    recorded_authorizations: BTreeMap<Seq, RecordedAuthorization>,
    recorded_transforms: BTreeMap<Seq, RecordedTransformAttestation>,
    transforms_by_input: BTreeMap<([u8; 32], [u8; 32]), Digest>,
    recorded_forecast_statements: BTreeMap<Seq, RecordedForecastStatement>,
    recorded_law_atoms: BTreeMap<Seq, RecordedLawAtomBound>,
    law_atoms_by_id: BTreeMap<String, (Digest, Q)>,
    /// Explicit revision chain `superseded_occurrence_id -> Vec<RevisionRecord>` populated from
    /// `exact::history::ReportEntry.revises` and `ExerciseEntry::Fix.revises` (so an earlier
    /// entry claiming `preliminary == Some(false)` is never mistaken for final once revised!).
    revisions_by_target: BTreeMap<OpaqueScopedKey, Vec<RevisionRecord>>,
}

impl fmt::Debug for Dataset {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Dataset")
            .field("tape_cut", &self.tape_cut)
            .field("posings", &self.posings.len())
            .field("forecasts", &self.forecasts.len())
            .field("assessments", &self.assessments.len())
            .field("revisions_by_target", &self.revisions_by_target.len())
            .finish()
    }
}

impl Dataset {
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
            revisions_by_target: BTreeMap::new(),
        }
    }

    pub(crate) fn record_revision(&mut self, target: OpaqueScopedKey, record: RevisionRecord) {
        let list = self.revisions_by_target.entry(target).or_default();
        if !list.iter().any(|r| r == &record) {
            list.push(record);
        }
    }

    /// All recorded revisions superseding `target` up to `self.tape_cut`.
    pub fn revisions_of(&self, target: &OpaqueScopedKey) -> &[RevisionRecord] {
        match self.revisions_by_target.get(target) {
            Some(v) => v.as_slice(),
            None => &[],
        }
    }

    /// True iff any recorded entry has revised `target` at or before `self.tape_cut`.
    pub fn is_revised(&self, target: &OpaqueScopedKey) -> bool {
        !self.revisions_of(target).is_empty()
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
            let q0 = Q::zero();
            let q1 = Q::one();
            let mut sum = Q::zero();
            for (lbl, p) in entries {
                if lbl.is_empty() || q_lt(p, &q0) || q_gt(p, &q1) {
                    return Err(DatasetError::ContractViolation {
                        detail: format!(
                            "RecordedForecastStatement invalid Distribution entry ({lbl:?}, {})",
                            q_to_ratio_string(p)
                        ),
                    });
                }
                sum = sum.add(p);
            }
            if sum != q1 {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "RecordedForecastStatement Distribution sums to {}, expected 1",
                        q_to_ratio_string(&sum)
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
        let q0 = Q::zero();
        let q1 = Q::one();
        if q_lt(&atom.max_prob_in_admitted_family, &q0)
            || q_gt(&atom.max_prob_in_admitted_family, &q1)
        {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "RecordedLawAtomBound `{}` probability {} outside [0, 1]",
                    atom.atom_id,
                    q_to_ratio_string(&atom.max_prob_in_admitted_family)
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
        if let Some((prev_fam, prev_prob)) = self.law_atoms_by_id.get(&atom.atom_id) {
            if *prev_fam != atom.law_family_digest || *prev_prob != atom.max_prob_in_admitted_family
            {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "conflicting RecordedLawAtomBound for atom `{}`: existing ({prev_fam}, {}) vs new ({}, {})",
                        atom.atom_id,
                        q_to_ratio_string(prev_prob),
                        atom.law_family_digest,
                        q_to_ratio_string(&atom.max_prob_in_admitted_family)
                    ),
                });
            }
        }
        Ok(())
    }

    pub(crate) fn insert_recorded_law_atom(&mut self, atom: RecordedLawAtomBound) {
        self.law_atoms_by_id.insert(
            atom.atom_id.clone(),
            (
                atom.law_family_digest,
                atom.max_prob_in_admitted_family.clone(),
            ),
        );
        self.recorded_law_atoms.insert(atom.record_seq, atom);
    }

    pub fn recorded_law_atom(&self, seq: Seq) -> Option<&RecordedLawAtomBound> {
        self.recorded_law_atoms.get(&seq)
    }

    pub fn recorded_law_atoms(&self) -> &BTreeMap<Seq, RecordedLawAtomBound> {
        &self.recorded_law_atoms
    }

    pub fn recorded_forecast_statement(&self, seq: Seq) -> Option<&RecordedForecastStatement> {
        self.recorded_forecast_statements.get(&seq)
    }

    pub fn recorded_forecast_statements(&self) -> &BTreeMap<Seq, RecordedForecastStatement> {
        &self.recorded_forecast_statements
    }

    pub fn recorded_authorization(&self, seq: Seq) -> Option<&RecordedAuthorization> {
        self.recorded_authorizations.get(&seq)
    }

    pub fn recorded_authorizations(&self) -> &BTreeMap<Seq, RecordedAuthorization> {
        &self.recorded_authorizations
    }

    pub fn recorded_transform(&self, seq: Seq) -> Option<&RecordedTransformAttestation> {
        self.recorded_transforms.get(&seq)
    }

    pub fn recorded_transforms(&self) -> &BTreeMap<Seq, RecordedTransformAttestation> {
        &self.recorded_transforms
    }

    pub fn verified_transform_output_digest(
        &self,
        encoder_digest: Digest,
        payload_digest: Digest,
    ) -> Option<Digest> {
        self.transforms_by_input
            .get(&(encoder_digest.0, payload_digest.0))
            .copied()
    }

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

    pub fn step_authenticated_cut(&mut self, at: Stamp, what: &What) -> Result<Cut, DatasetError> {
        let next = self.preview_step_authenticated_cut(at, what)?;
        self.cut_history.insert(next.next, next.digest);
        self.tape_cut = next;
        Ok(next)
    }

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

    pub fn authenticated_cut_at(&self, seq: Seq) -> Option<Cut> {
        self.cut_history
            .get(&seq)
            .map(|&digest| Cut { next: seq, digest })
    }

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
        if q_gt(&forecast.credal_lower, &forecast.point_estimate)
            || q_gt(&forecast.point_estimate, &forecast.credal_upper)
        {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "forecast {} point estimate {} outside credal interval [{}, {}]",
                    forecast.id.0,
                    q_to_ratio_string(&forecast.point_estimate),
                    q_to_ratio_string(&forecast.credal_lower),
                    q_to_ratio_string(&forecast.credal_upper)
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

    pub fn assessment_at(&self, posing_id: PosingId, cut_seq: Seq) -> Option<&Assessment> {
        self.assessments.get(&(posing_id, cut_seq))
    }

    pub fn assessments_for(&self, posing_id: PosingId) -> Vec<&Assessment> {
        self.assessments
            .range((posing_id, Seq(0))..=(posing_id, Seq(u64::MAX)))
            .map(|(_, a)| a)
            .collect()
    }

    pub fn first_establishing_assessment(&self, posing_id: PosingId) -> Option<&Assessment> {
        self.assessments_for(posing_id)
            .into_iter()
            .find(|a| matches!(a.support, AnswerSupport::Established { .. }))
    }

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
            revisions_by_target: BTreeMap::new(),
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
                    (
                        atom.law_family_digest,
                        atom.max_prob_in_admitted_family.clone(),
                    ),
                );
                sub.recorded_law_atoms.insert(seq, atom.clone());
            }
        }
        for (target, revs) in &self.revisions_by_target {
            let kept: Vec<RevisionRecord> = revs
                .iter()
                .filter(|r| {
                    r.revising_seq < prefix_cut.next && r.recorded_at_cut.next <= prefix_cut.next
                })
                .cloned()
                .collect();
            if !kept.is_empty() {
                sub.revisions_by_target.insert(target.clone(), kept);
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
