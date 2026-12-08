//! Kernel-native custody evaluator and restricted assessor contracts
//! (`2026-12-07-lcf-kernel-spec.md` §5, `2026-12-07-dataset-fold.md` §§6, 11).
//!
//! Total purge of duplicate counterparty ontology & dataset-forged force:
//! - Counterparty world history enters **unmodified** as [`AssertionPayload::World`] carrying
//!   `exact::history::Occurrence` (all 7 independent mechanisms: `Publisher`, `Power`, `Venue`,
//!   `Rail`, `Keeper`, `Issuer`, `Parties`) — ZERO translation layer, ZERO legacy book/trade/
//!   settlement/account variants, ZERO `i128` `ExactRat` truncation!
//! - Force (`Constitutive` vs. `Reportive`) and `usable_from_cut` are supplied strictly via
//!   [`ViewAttribution`] from `exact::view` — NEVER computed or guessed inside `dataset`!
//! - `revises: Opt<exact::name::Scoped>` is extracted directly from `Occurrence` so `Dataset`
//!   maintains exact revision chains without mistaking a revised entry for final.

use std::fmt;

use exact::evidence::Assertion as KernelAssertion;
use exact::history::{ExerciseEntry, Occurrence, ReportEntry, Written};
use exact::num::{Int, Q};
use exact::opt::Opt;
use tape::record::{Cut, Digest, Opened, Record, Run, Seq};

use crate::clock::{ClockId, ClockInstant};
use crate::coverage::{CoverageClaimId, KeepClass, ProjectionSpec, TimeWindow};
use crate::num_util::{int_to_decimal_string, q_to_ratio_string};
use crate::objects::{
    AnswerValue, EntityKey, ForecastId, OccurrenceArrival, OpaqueScopedKey, OpenPremise, PosingId,
    Query, VersionRule,
};
use crate::permission::InformationTerm;
use crate::DatasetError;

/// The five MECE epistemic provenance strata (`lean/S1/WorkspaceProvenance.lean`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProvenanceStratum {
    RecordObs,
    CorpusDecl,
    DefEq,
    NormConseq,
    QueryHyp,
}

impl ProvenanceStratum {
    pub fn as_tag(self) -> u8 {
        match self {
            ProvenanceStratum::RecordObs => 0,
            ProvenanceStratum::CorpusDecl => 1,
            ProvenanceStratum::DefEq => 2,
            ProvenanceStratum::NormConseq => 3,
            ProvenanceStratum::QueryHyp => 4,
        }
    }

    pub fn flows_to(self, target: Self) -> bool {
        match (self, target) {
            (ProvenanceStratum::RecordObs, ProvenanceStratum::RecordObs)
            | (ProvenanceStratum::RecordObs, ProvenanceStratum::DefEq)
            | (ProvenanceStratum::RecordObs, ProvenanceStratum::NormConseq)
            | (ProvenanceStratum::RecordObs, ProvenanceStratum::QueryHyp)
            | (ProvenanceStratum::CorpusDecl, ProvenanceStratum::CorpusDecl)
            | (ProvenanceStratum::CorpusDecl, ProvenanceStratum::DefEq)
            | (ProvenanceStratum::CorpusDecl, ProvenanceStratum::NormConseq)
            | (ProvenanceStratum::CorpusDecl, ProvenanceStratum::QueryHyp)
            | (ProvenanceStratum::DefEq, ProvenanceStratum::DefEq)
            | (ProvenanceStratum::DefEq, ProvenanceStratum::NormConseq)
            | (ProvenanceStratum::DefEq, ProvenanceStratum::QueryHyp)
            | (ProvenanceStratum::NormConseq, ProvenanceStratum::NormConseq)
            | (ProvenanceStratum::NormConseq, ProvenanceStratum::QueryHyp)
            | (ProvenanceStratum::QueryHyp, ProvenanceStratum::QueryHyp) => true,
            (ProvenanceStratum::RecordObs, ProvenanceStratum::CorpusDecl)
            | (ProvenanceStratum::CorpusDecl, ProvenanceStratum::RecordObs)
            | (
                ProvenanceStratum::DefEq,
                ProvenanceStratum::RecordObs | ProvenanceStratum::CorpusDecl,
            )
            | (
                ProvenanceStratum::NormConseq,
                ProvenanceStratum::RecordObs
                | ProvenanceStratum::CorpusDecl
                | ProvenanceStratum::DefEq,
            )
            | (
                ProvenanceStratum::QueryHyp,
                ProvenanceStratum::RecordObs
                | ProvenanceStratum::CorpusDecl
                | ProvenanceStratum::DefEq
                | ProvenanceStratum::NormConseq,
            ) => false,
        }
    }
}

/// View-derived force of an assertion (`lean/SemArb/World/Evidence.lean` `forceOf`).
/// Supplied strictly by `exact::view` — NEVER computed by string comparison inside `dataset`!
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AssertionForce {
    /// The record's speaker is the constitutive writer of the target mechanism's log.
    Constitutive,
    /// Relayed or secondary report from a speaker other than the mechanism's constitutive writer.
    Reportive,
}

impl AssertionForce {
    pub fn as_tag(self) -> u8 {
        match self {
            AssertionForce::Constitutive => 0,
            AssertionForce::Reportive => 1,
        }
    }
}

/// Entry-origin sourcing & provenance metadata derived from `exact::evidence::Assertion` /
/// `exact::establish::Given` and the sourced row stamp. Kept strictly separate from
/// [`ViewAttribution`] ("each thing exists once") so entry origin and view force can never disagree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntryOrigin {
    /// Valid-time instant licensed by the entry (`Assertion::valid()` / `Given.valid`).
    pub valid_time: Option<ClockInstant>,
    /// Stable sourced row stamp `(row_id, row_version)`.
    pub row_id: String,
    pub row_version: String,
    pub stratum: ProvenanceStratum,
    pub lineage: Vec<String>,
    /// Speaking party when established by `exact::evidence::Assertion::party()`.
    pub party: Option<OpaqueScopedKey>,
}

/// Explicit view-supplied attribution for an assertion — carries STRICTLY what `exact::view`
/// determines (`force`, `usable_from_cut`, `releases_condition`), NEVER duplicating entry origin
/// and NEVER computed or guessed inside `dataset`!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ViewAttribution {
    pub force: AssertionForce,
    /// Least cut sequence at which this assertion becomes usable (`usable_from_cut >= record_seq + 1`).
    pub usable_from_cut: Seq,
    /// Named release event (e.g. established RFQ closure/trade under Rule 5.3(n)(vii)).
    pub releases_condition: Option<String>,
}

/// Custody-free checkpoint summary exposed inside [`PermittedStreamCoverage`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedCheckpointSummary {
    pub subscription_id: u64,
    pub first_seq: u64,
    pub last_seq: u64,
    pub frames_observed: u64,
    pub breaks: u64,
    pub unsequenced_frames: u64,
    pub sequence_law_ref: String,
    pub licenses_whole: bool,
}

/// Protocol coverage, clock-bridge, and transport observations emitted by `exact::establish`
/// apart from counterparty `exact::history::Written`.
#[derive(Clone, PartialEq, Eq)]
pub enum ProtocolObservation {
    CoverageUpdate {
        projection: ProjectionSpec,
        window: TimeWindow,
        checkpoint: PermittedCheckpointSummary,
    },
    ClockBridgeUpdate {
        from_clock: ClockId,
        to_clock: ClockId,
        min_offset_ns: Int,
        max_offset_ns: Int,
    },
    /// Transport notice `(code, detail)` emitted by a wire/protocol frame apart from `Written`.
    TransportNotice { code: String, detail: String },
    /// Frame was NOT as described (`exact::evidence::Establishes::NotAsDescribed`):
    /// emitted into the permitted stream so `Z*` widens epistemic uncertainty instead of
    /// training on false negatives while `CoverageState` breaks stream coverage from this record onward.
    UndescribedFrame {
        origin: String,
        channel: String,
        of: String,
        place: String,
    },
}

impl fmt::Debug for ProtocolObservation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProtocolObservation::CoverageUpdate {
                projection,
                window,
                checkpoint,
            } => f
                .debug_struct("CoverageUpdate")
                .field("projection", projection)
                .field("window", window)
                .field("checkpoint", checkpoint)
                .finish(),
            ProtocolObservation::ClockBridgeUpdate {
                from_clock,
                to_clock,
                min_offset_ns,
                max_offset_ns,
            } => f
                .debug_struct("ClockBridgeUpdate")
                .field("from_clock", from_clock)
                .field("to_clock", to_clock)
                .field("min_offset_ns", &int_to_decimal_string(min_offset_ns))
                .field("max_offset_ns", &int_to_decimal_string(max_offset_ns))
                .finish(),
            ProtocolObservation::TransportNotice { code, detail } => f
                .debug_struct("TransportNotice")
                .field("code", code)
                .field("detail", detail)
                .finish(),
            ProtocolObservation::UndescribedFrame {
                origin,
                channel,
                of,
                place,
            } => f
                .debug_struct("UndescribedFrame")
                .field("origin", origin)
                .field("channel", channel)
                .field("of", of)
                .field("place", place)
                .finish(),
        }
    }
}

/// Desk & Reader records (`exact::history` comments: *"still to come in `history`"* — shaped 1:1
/// to drop straight into `exact::history::{DeskEntry, ReaderEntry}` the moment `delta` adds them!).
#[derive(Clone, PartialEq, Eq)]
pub enum DeskReaderRecord {
    /// Typed scalar value (`Boolean`, `GradedRational`, `Instant`, `Symbol`).
    Scalar(AnswerValue),
    /// Graded multi-claim cash completion vector `y in C(omega) subset Q^n`.
    CashCompletion {
        claim_entities: Vec<EntityKey>,
        world_id: String,
        payout_vector: Vec<Q>,
    },
    /// Governing source payload binding (what the reader enters for an issuer's `SourceVersion`).
    SourcePayloadBinding {
        source: EntityKey,
        version_id: String,
        payload_digest: Digest,
        valid_from: Option<ClockInstant>,
        valid_until: Option<ClockInstant>,
        precedence: u32,
    },
    /// Governing source payload withdrawal recorded by the reader.
    SourcePayloadWithdrawal {
        source: EntityKey,
        version_id: String,
        reason: String,
    },
    /// Constitutive ontology projection schema backing conservative question framing.
    OntologySchema {
        schema_tag: String,
        canonical_bytes: Vec<u8>,
    },
    /// Constitutive authorization activating a specific `WeightBundle` for an authorized scope.
    WeightActivationAuthorization {
        bundle_digest: Digest,
        authorized_scope: String,
        authorization_digest: Digest,
    },
    /// Constitutive attestation recording a deterministic semantic-block transform.
    TransformAttestation {
        encoder_digest: Digest,
        payload_digest: Digest,
        output_blocks_digest: Digest,
        transform_digest: Digest,
    },
    /// Tape-recorded System One decision-model reply (`bison-1` / `groundhog-1`).
    SystemOneReply {
        question_digest: Digest,
        request_digest: Digest,
        reply_digest: Digest,
        deployment_id: String,
        model_version: String,
        payload_bytes: Vec<u8>,
    },
    /// Constitutive live pre-determination forecast recorded onto tape.
    ForecastIssuance {
        posing_id: PosingId,
        forecast_id: ForecastId,
        model_bundle_digest: Digest,
        scope_id: String,
        predicted_answer: AnswerValue,
        credal_family_digest: Digest,
        lineage_digest: Digest,
    },
    /// Constitutive law-family probability upper bound on an atomic provenance event.
    LawFamilyAtomBound {
        atom_id: String,
        law_family_digest: Digest,
        max_prob_in_admitted_family: Q,
    },
    /// Constitutive exact-core verification or CEGIS counterexample refutation recorded onto tape.
    ExactCoreVerdict {
        proposal_digest: Digest,
        scope_id: String,
        established: bool,
        verified_lower_bound: Option<Q>,
        verified_upper_bound: Option<Q>,
        witness_world_id: Option<String>,
        witness_payout_vector: Vec<Q>,
    },
}

impl fmt::Debug for DeskReaderRecord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DeskReaderRecord::Scalar(v) => f.debug_tuple("Scalar").field(v).finish(),
            DeskReaderRecord::CashCompletion {
                claim_entities,
                world_id,
                payout_vector,
            } => {
                let p: Vec<String> = payout_vector.iter().map(q_to_ratio_string).collect();
                f.debug_struct("CashCompletion")
                    .field("claim_entities", claim_entities)
                    .field("world_id", world_id)
                    .field("payout_vector", &p)
                    .finish()
            }
            DeskReaderRecord::SourcePayloadBinding {
                source,
                version_id,
                payload_digest,
                ..
            } => f
                .debug_struct("SourcePayloadBinding")
                .field("source", source)
                .field("version_id", version_id)
                .field("payload_digest", payload_digest)
                .finish(),
            DeskReaderRecord::SourcePayloadWithdrawal {
                source,
                version_id,
                reason,
            } => f
                .debug_struct("SourcePayloadWithdrawal")
                .field("source", source)
                .field("version_id", version_id)
                .field("reason", reason)
                .finish(),
            DeskReaderRecord::OntologySchema { schema_tag, .. } => f
                .debug_struct("OntologySchema")
                .field("schema_tag", schema_tag)
                .finish(),
            DeskReaderRecord::WeightActivationAuthorization {
                bundle_digest,
                authorized_scope,
                ..
            } => f
                .debug_struct("WeightActivationAuthorization")
                .field("bundle_digest", bundle_digest)
                .field("authorized_scope", authorized_scope)
                .finish(),
            DeskReaderRecord::TransformAttestation {
                encoder_digest,
                payload_digest,
                output_blocks_digest,
                ..
            } => f
                .debug_struct("TransformAttestation")
                .field("encoder_digest", encoder_digest)
                .field("payload_digest", payload_digest)
                .field("output_blocks_digest", output_blocks_digest)
                .finish(),
            DeskReaderRecord::SystemOneReply {
                question_digest,
                reply_digest,
                deployment_id,
                ..
            } => f
                .debug_struct("SystemOneReply")
                .field("question_digest", question_digest)
                .field("reply_digest", reply_digest)
                .field("deployment_id", deployment_id)
                .finish(),
            DeskReaderRecord::ForecastIssuance {
                posing_id,
                forecast_id,
                scope_id,
                ..
            } => f
                .debug_struct("ForecastIssuance")
                .field("posing_id", posing_id)
                .field("forecast_id", forecast_id)
                .field("scope_id", scope_id)
                .finish(),
            DeskReaderRecord::LawFamilyAtomBound {
                atom_id,
                max_prob_in_admitted_family,
                ..
            } => f
                .debug_struct("LawFamilyAtomBound")
                .field("atom_id", atom_id)
                .field(
                    "max_prob_in_admitted_family",
                    &q_to_ratio_string(max_prob_in_admitted_family),
                )
                .finish(),
            DeskReaderRecord::ExactCoreVerdict {
                scope_id,
                established,
                verified_lower_bound,
                verified_upper_bound,
                ..
            } => f
                .debug_struct("ExactCoreVerdict")
                .field("scope_id", scope_id)
                .field("established", established)
                .field(
                    "verified_lower_bound",
                    &verified_lower_bound.as_ref().map(q_to_ratio_string),
                )
                .field(
                    "verified_upper_bound",
                    &verified_upper_bound.as_ref().map(q_to_ratio_string),
                )
                .finish(),
        }
    }
}

/// ONE canonical assertion payload (zero duplicate counterparty ontology, zero lossy bridge!).
#[derive(Clone, PartialEq, Eq)]
pub enum AssertionPayload {
    /// Unmodified counterparty occurrence from `exact::history::Occurrence` (all 7 mechanisms:
    /// `Publisher | Power | Venue | Rail | Keeper | Issuer | Parties`).
    World(Box<Occurrence>),
    /// Protocol coverage, clock-bridge, or transport notice emitted apart from `Written`.
    Protocol(ProtocolObservation),
    /// Desk / Reader statement (`exact::history::{Desk, Reader}` pending addition in `exact`).
    DeskReader(DeskReaderRecord),
}

impl fmt::Debug for AssertionPayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AssertionPayload::World(occ) => f
                .debug_struct("World")
                .field("key_id", &OpaqueScopedKey::from_scoped(&occ.key.id))
                .field(
                    "entity",
                    &EntityKey::from_mechanism(&occ.written.mechanism()),
                )
                .finish(),
            AssertionPayload::Protocol(obs) => f.debug_tuple("Protocol").field(obs).finish(),
            AssertionPayload::DeskReader(rec) => f.debug_tuple("DeskReader").field(rec).finish(),
        }
    }
}

/// Extract `(occurrence_id, revises_target)` directly from an `exact::history::Occurrence`
/// (zero wildcards across all 7 mechanisms!).
pub fn occurrence_revision_links(occ: &Occurrence) -> (OpaqueScopedKey, Option<OpaqueScopedKey>) {
    let occ_id = OpaqueScopedKey::from_scoped(&occ.key.id);
    let revises = match &occ.written {
        Written::Publisher {
            entry: ReportEntry { revises, .. },
            ..
        } => match revises {
            Opt::None => None,
            Opt::Some { value } => Some(OpaqueScopedKey::from_scoped(value)),
        },
        Written::Power { entry, .. } => match entry {
            ExerciseEntry::Fix { revises, .. } => match revises {
                Opt::None => None,
                Opt::Some { value } => Some(OpaqueScopedKey::from_scoped(value)),
            },
            ExerciseEntry::Convert { .. }
            | ExerciseEntry::Halt { .. }
            | ExerciseEntry::Bust { .. }
            | ExerciseEntry::Liquidate { .. }
            | ExerciseEntry::Amend { .. }
            | ExerciseEntry::Terminate { .. } => None,
        },
        Written::Venue { .. }
        | Written::Rail { .. }
        | Written::Keeper { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => None,
    };
    (occ_id, revises)
}

/// One licensed assertion emitted by [`RawRecordEvaluator`] at the custody boundary.
///
/// Entry origin ([`EntryOrigin`]) and view attribution ([`ViewAttribution`]) are kept strictly
/// separate ("each thing exists once"); force and usable cut come strictly from `exact::view`!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EstablishedAssertion {
    pub record_seq: Seq,
    pub origin: EntryOrigin,
    pub view: ViewAttribution,
    pub entity: EntityKey,
    pub payload: AssertionPayload,
    pub occurrence_id: Option<OpaqueScopedKey>,
    pub revises: Option<OpaqueScopedKey>,
    pub arrival: Option<OccurrenceArrival>,
}

impl EstablishedAssertion {
    /// Construct from an unmodified `exact::history::Occurrence` + [`EntryOrigin`] +
    /// [`ViewAttribution`], deriving `entity`, `occurrence_id`, `revises`, and fallback
    /// `valid_time` canonically!
    pub fn from_world_occurrence(
        record_seq: Seq,
        mut origin: EntryOrigin,
        view: ViewAttribution,
        occurrence: Occurrence,
        arrival: Option<OccurrenceArrival>,
    ) -> Self {
        let entity = EntityKey::from_mechanism(&occurrence.written.mechanism());
        let (occ_id, revises) = occurrence_revision_links(&occurrence);
        if origin.valid_time.is_none() {
            if let Opt::Some { value } = &occurrence.key.at_utc {
                origin.valid_time = Some(ClockInstant::from_utc(value));
            }
        }
        EstablishedAssertion {
            record_seq,
            origin,
            view,
            entity,
            payload: AssertionPayload::World(Box::new(occurrence)),
            occurrence_id: Some(occ_id),
            revises,
            arrival,
        }
    }

    /// Construct directly from an LCF-sealed `exact::evidence::Assertion` + row stamp +
    /// `exact::view` attribution — reading `occurrence()`, `valid()`, and `party()` directly!
    #[allow(clippy::too_many_arguments)]
    pub fn from_kernel_assertion(
        record_seq: Seq,
        assertion: &KernelAssertion,
        row_id: String,
        row_version: String,
        stratum: ProvenanceStratum,
        lineage: Vec<String>,
        view: ViewAttribution,
        arrival: Option<OccurrenceArrival>,
    ) -> Self {
        let valid_time = match assertion.valid() {
            Opt::Some { value } => Some(ClockInstant::from_utc(value)),
            Opt::None => None,
        };
        let origin = EntryOrigin {
            valid_time,
            row_id,
            row_version,
            stratum,
            lineage,
            party: Some(OpaqueScopedKey::from_scoped(assertion.party().id())),
        };
        Self::from_world_occurrence(
            record_seq,
            origin,
            view,
            assertion.occurrence().clone(),
            arrival,
        )
    }

    pub fn force(&self) -> AssertionForce {
        self.view.force
    }

    pub fn is_usable_at(&self, cut: Cut) -> bool {
        self.origin.stratum != ProvenanceStratum::QueryHyp
            && self.record_seq < cut.next
            && self.view.usable_from_cut <= cut.next
    }
}

/// **LCF-sealed** permitted assertion exposed to restricted consumers (`PosingRule`,
/// `RestrictedAssessor`, `rust/latent`, `model/`): ONE `pub(crate)` constructor strictly inside
/// `dataset::fold::Fold`, ZERO raw tape `Seq`/`Cut`, ZERO forged force!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedAssertion {
    pub(crate) projected_index: u64,
    pub(crate) exposed_at_permitted_step: u64,
    pub(crate) newly_visible_at_cut: bool,
    pub(crate) force: AssertionForce,
    pub(crate) row_id: String,
    pub(crate) row_version: String,
    pub(crate) stratum: ProvenanceStratum,
    pub(crate) lineage: Vec<String>,
    pub(crate) valid_time: Option<ClockInstant>,
    pub(crate) party: Option<OpaqueScopedKey>,
    pub(crate) entity: EntityKey,
    pub(crate) payload: AssertionPayload,
    pub(crate) occurrence_id: Option<OpaqueScopedKey>,
    pub(crate) revises: Option<OpaqueScopedKey>,
    pub(crate) releases_condition: Option<String>,
}

impl PermittedAssertion {
    pub(crate) fn from_established(
        projected_index: u64,
        exposed_at_permitted_step: u64,
        a: &EstablishedAssertion,
    ) -> Self {
        PermittedAssertion {
            projected_index,
            exposed_at_permitted_step,
            newly_visible_at_cut: true,
            force: a.view.force,
            row_id: a.origin.row_id.clone(),
            row_version: a.origin.row_version.clone(),
            stratum: a.origin.stratum,
            lineage: a.origin.lineage.clone(),
            valid_time: a.origin.valid_time.clone(),
            party: a.origin.party.clone(),
            entity: a.entity.clone(),
            payload: a.payload.clone(),
            occurrence_id: a.occurrence_id.clone(),
            revises: a.revises.clone(),
            releases_condition: a.view.releases_condition.clone(),
        }
    }

    pub fn projected_index(&self) -> u64 {
        self.projected_index
    }

    pub fn exposed_at_permitted_step(&self) -> u64 {
        self.exposed_at_permitted_step
    }

    pub fn newly_visible_at_cut(&self) -> bool {
        self.newly_visible_at_cut
    }

    pub fn force(&self) -> AssertionForce {
        self.force
    }

    pub fn row_id(&self) -> &str {
        &self.row_id
    }

    pub fn row_version(&self) -> &str {
        &self.row_version
    }

    pub fn stratum(&self) -> ProvenanceStratum {
        self.stratum
    }

    pub fn lineage(&self) -> &[String] {
        &self.lineage
    }

    pub fn valid_time(&self) -> Option<&ClockInstant> {
        self.valid_time.as_ref()
    }

    pub fn party(&self) -> Option<&OpaqueScopedKey> {
        self.party.as_ref()
    }

    pub fn entity(&self) -> &EntityKey {
        &self.entity
    }

    pub fn payload(&self) -> &AssertionPayload {
        &self.payload
    }

    pub fn occurrence_id(&self) -> Option<&OpaqueScopedKey> {
        self.occurrence_id.as_ref()
    }

    pub fn revises(&self) -> Option<&OpaqueScopedKey> {
        self.revises.as_ref()
    }

    pub fn releases_condition(&self) -> Option<&str> {
        self.releases_condition.as_deref()
    }
}

/// Sealed, structurally filtered view passed into restricted consumers by [`crate::fold::Fold`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedAssertionView<'a> {
    term: &'a InformationTerm,
    permitted_step: u64,
    projection_digest: Digest,
    entries: &'a [PermittedAssertion],
    newly_visible_start: usize,
}

impl<'a> PermittedAssertionView<'a> {
    pub(crate) fn new(
        term: &'a InformationTerm,
        permitted_step: u64,
        projection_digest: Digest,
        entries: &'a [PermittedAssertion],
        newly_visible_start: usize,
    ) -> Self {
        PermittedAssertionView {
            term,
            permitted_step,
            projection_digest,
            entries,
            newly_visible_start: newly_visible_start.min(entries.len()),
        }
    }

    pub fn term(&self) -> &InformationTerm {
        self.term
    }

    pub fn permitted_step(&self) -> u64 {
        self.permitted_step
    }

    pub fn projection_digest(&self) -> Digest {
        self.projection_digest
    }

    pub fn entries(&self) -> &[PermittedAssertion] {
        self.entries
    }

    pub fn newly_visible(&self) -> &[PermittedAssertion] {
        &self.entries[self.newly_visible_start..]
    }
}

/// Custody-free per-stream coverage summary carrying full licensed evidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedStreamCoverage {
    pub projected_stream_id: u64,
    pub origin: String,
    pub channel: String,
    pub keep_class: KeepClass,
    pub has_attested_basis: bool,
    /// Number of `NotAsDescribed` frames encountered on this stream (nonzero breaks unbroken
    /// coverage from the first undescribed record onward!).
    pub undescribed_frames: u64,
    pub licensed_projections: Vec<ProjectionSpec>,
    pub licensed_windows: Vec<TimeWindow>,
    pub licensed_checkpoints: Vec<PermittedCheckpointSummary>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PermittedCoverageSummary {
    pub streams: Vec<PermittedStreamCoverage>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedDeskAction {
    pub action_key: String,
    pub policy_key: String,
    pub policy_support_summary: String,
    pub action_permitted_step: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PosingProposal {
    pub id: PosingId,
    pub query: Query,
    pub version_rule: VersionRule,
    pub posing_rule_id: String,
    pub posing_rule_version: String,
    pub desk_action: Option<PermittedDeskAction>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PermittedFinality {
    Preliminary {
        authority_rule: String,
        remaining_premise: String,
    },
    Final {
        authority_rule: String,
        finality_projected_indices: Vec<u64>,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub enum PermittedSupport {
    Established {
        value: AnswerValue,
        finality: PermittedFinality,
    },
    Enclosure {
        lower: Option<Q>,
        upper: Option<Q>,
        compatible_values: Option<Vec<AnswerValue>>,
        open_premises: Vec<OpenPremise>,
    },
    Conflict {
        conflicting_projected_indices: Vec<u64>,
        readback_job: String,
    },
}

impl fmt::Debug for PermittedSupport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PermittedSupport::Established { value, finality } => f
                .debug_struct("Established")
                .field("value", value)
                .field("finality", finality)
                .finish(),
            PermittedSupport::Enclosure {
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
            PermittedSupport::Conflict {
                conflicting_projected_indices,
                readback_job,
            } => f
                .debug_struct("Conflict")
                .field(
                    "conflicting_projected_indices",
                    conflicting_projected_indices,
                )
                .field("readback_job", readback_job)
                .finish(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PermittedCensoring {
    Uncensored,
    RightCensored {
        prior_absence_evidence: Option<Vec<CoverageClaimId>>,
        still_due_horizon: Option<ClockInstant>,
    },
    IntervalCensored {
        lower_projected_index: u64,
        upper_projected_index: u64,
        evidence_projected_indices: Vec<u64>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvaluatedPermittedQuery {
    pub support: PermittedSupport,
    pub censoring: PermittedCensoring,
    pub coverage_refs: Vec<CoverageClaimId>,
    pub evidence_projected_indices: Vec<u64>,
    pub authority_lineage: Vec<String>,
}

/// Positive 2-valued MECE evaluation of one raw tape record, matching
/// `exact::evidence::Establishes` 1:1 (NO `Unread` kind!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordEvaluation {
    /// The record was as described and established these assertions (possibly empty for
    /// non-asserting records such as heartbeats or lifecycle frames).
    What(Vec<EstablishedAssertion>),
    /// The record was NOT as described at `of` / `place`: breaks stream coverage from this record
    /// onward, counts per `(origin, channel)`, and surfaces `ProtocolObservation::UndescribedFrame`
    /// into `Z*` so epistemic uncertainty widens rather than training on false negatives.
    NotAsDescribed { of: String, place: String },
}

/// Custody-side raw record evaluator (`exact::evidence` / `exact::view` boundary).
pub trait RawRecordEvaluator {
    fn version_digest(&self) -> Digest;

    fn evaluate_record(
        &self,
        record: &Record,
        run: Option<&Run>,
        stream: Option<&Opened>,
        cut_after_record: Cut,
    ) -> Result<RecordEvaluation, DatasetError>;
}

/// Factored restricted assessment capability (sees ONLY sealed `PermittedAssertionView` & `PermittedCoverageSummary`).
pub trait RestrictedAssessor {
    fn assessor_digest(&self) -> Digest;

    fn assess_posing(
        &self,
        posing: &PosingProposal,
        posing_permitted_step: u64,
        permitted_view: &PermittedAssertionView<'_>,
        permitted_coverage: &PermittedCoverageSummary,
    ) -> Result<EvaluatedPermittedQuery, DatasetError>;
}

/// Prefix-only posing rule (receives ZERO raw tape `Cut` or `Seq`).
pub trait PosingRule {
    fn rule_id(&self) -> &str;
    fn rule_version(&self) -> &str;
    fn rule_digest(&self) -> Digest;

    fn propose_posings(
        &self,
        permitted_view: &PermittedAssertionView<'_>,
        next_posing_id: &mut u64,
    ) -> Result<Vec<PosingProposal>, DatasetError>;
}
