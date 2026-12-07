//! Separated custody-side [`RawRecordEvaluator`] and factored [`RestrictedAssessor`] contracts
//! (`2026-12-07-dataset-fold.md` §§6, 11; aligned 1:1 with `lean/SemArb/World/Evidence.lean`,
//! `lean/S1/WorkspaceProvenance.lean`, and `reviews/sierra-centre-08cdd4e.md`).
//!
//! Key structural invariants enforced by types:
//! - **Full typed schema content on permitted assertions (`sierra-centre-08cdd4e.md` §1):**
//!   [`PermittedAssertion`] carries the actual typed [`AssertionContent`] (scalars, graded cash
//!   completions, settlements, book levels, trades, coverage/clock updates, or structured schema
//!   payloads), its [`OccurrenceId`], optional revision key, and permitted [`Instant`] — never
//!   forcing consumers to smuggle values inside `row_id`!
//! - **Full licensed coverage projections (not Booleans):** [`PermittedStreamCoverage`] carries
//!   actual `(ProjectionSpec, TimeWindow, PermittedCheckpointSummary)` evidence, and coverage
//!   updates emit their own permitted transitions.
//! - **Separated evaluator vs. assessor capabilities (`sierra-centre-08cdd4e.md` §2):**
//!   [`RawRecordEvaluator`] decodes raw tape records at the custody boundary; [`RestrictedAssessor`]
//!   reads ONLY the sealed [`PermittedAssertionView`] and [`PermittedCoverageSummary`] (with ZERO
//!   shared raw-record state, ZERO raw `Cut`/`Seq`/`StreamId`, and ZERO barred counts).
//! - **Desk actions as permitted handles:** [`PosingProposal`] carries [`PermittedDeskAction`]
//!   without raw `act_seq`; [`crate::fold::Fold`] binds custody `Seq`/`Cut` at the verifier boundary.

use tape::record::{Cut, Digest, Opened, Record, Run, Seq};

use crate::clock::{ClockDomain, Instant};
use crate::coverage::{CoverageClaimId, KeepClass, ProjectionSpec, TimeWindow};
use crate::objects::{
    AnswerValue, ForecastId, OccurrenceArrival, OccurrenceId, OpenPremise, PosingId, Query,
    SubjectId, VersionRule,
};
use crate::permission::InformationTerm;
use crate::rat::ExactRat;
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

    /// Information-flow partial order `self <= target` (`S1.stratumLe`): no downward flow into
    /// `RecordObs`, and `RecordObs` is orthogonal to `CorpusDecl`.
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

/// Derived force of an assertion (`lean/SemArb/World/Evidence.lean` `forceOf`).
/// NEVER stored on a row; always computed from writer attribution.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AssertionForce {
    /// The record's writer is the constitutive writer of the target mechanism's log.
    Constitutive,
    /// Relayed or secondary report from a writer other than the mechanism's constitutive writer.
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

/// Typed resting order-book side (eliminates downstream surface-string matching).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BookSide {
    Bid,
    Ask,
}

impl BookSide {
    pub fn as_tag(self) -> u8 {
        match self {
            BookSide::Bid => 0,
            BookSide::Ask => 1,
        }
    }
}

/// Typed executed trade aggressor side (eliminates downstream surface-string matching).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TradeSide {
    Buy,
    Sell,
}

impl TradeSide {
    pub fn as_tag(self) -> u8 {
        match self {
            TradeSide::Buy => 0,
            TradeSide::Sell => 1,
        }
    }
}

/// Custody-free checkpoint summary exposed inside [`PermittedStreamCoverage`] (carries sequence
/// span & wholeness status with ZERO raw tape `Seq` or `Cut`!).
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

/// Full typed schema content carried on both [`EstablishedAssertion`] and [`PermittedAssertion`]
/// (`reviews/sierra-centre-08cdd4e.md` §1: fixed production `row_id`s distinguish distinct values,
/// settlements, cash completions, books, trades, and covered windows strictly through typed content!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AssertionContent {
    /// Typed scalar value (`Boolean`, `GradedRational`, `Instant`, `Symbol`).
    Scalar(AnswerValue),
    /// Graded multi-claim cash completion vector `y in C(omega) subset Q^n`.
    CashCompletion {
        claim_ids: Vec<String>,
        world_id: String,
        payout_vector: Vec<ExactRat>,
    },
    /// Venue/authority settlement determination (keeps `is_preliminary` strictly `Option<bool>`!).
    Settlement {
        method: String,
        is_preliminary: Option<bool>,
        payout: ExactRat,
        unit: String,
    },
    /// Order-book level update in exact rationals with typed [`BookSide`].
    OrderBookLevel {
        side: BookSide,
        price: ExactRat,
        size: ExactRat,
    },
    /// Executed trade print in exact rationals with optional typed [`TradeSide`].
    TradePrint {
        price: ExactRat,
        size: ExactRat,
        aggressor_side: Option<TradeSide>,
    },
    /// Coverage projection / window / checkpoint attestation on a permitted stream.
    CoverageUpdate {
        projection: ProjectionSpec,
        window: TimeWindow,
        checkpoint: PermittedCheckpointSummary,
    },
    /// Attested clock-offset interval between two clock domains.
    ClockBridgeUpdate {
        from_domain: ClockDomain,
        to_domain: ClockDomain,
        min_offset_ns: i128,
        max_offset_ns: i128,
    },
    /// Typed posing or lifecycle trigger with content digest.
    Trigger {
        trigger_kind: String,
        payload_digest: Digest,
    },
    /// Extensible canonical schema payload for arbitrary new instrument/source forms.
    StructuredSchema {
        schema_tag: String,
        canonical_bytes: Vec<u8>,
    },
    /// Constitutive authorization activating a specific `WeightBundle` for an authorized scope
    /// (`sierra-centre-a399a10.md` §2: recorded on tape as an explicit statement, never `What::Began`!).
    WeightActivationAuthorization {
        bundle_digest: Digest,
        authorized_scope: String,
        authorization_digest: Digest,
    },
    /// Constitutive attestation recording a deterministic semantic-block transform from an
    /// identified encoder on exact input bytes (`sierra-centre-a399a10.md` §2).
    TransformAttestation {
        encoder_digest: Digest,
        payload_digest: Digest,
        output_blocks_digest: Digest,
        transform_digest: Digest,
    },
    /// Governing source version admission (binding writer-scoped identity to admitted payload digest
    /// and valid-time window strictly at its own permitted cut).
    SourceBindingAdmission {
        authority: String,
        source_key: String,
        version_id: String,
        payload_digest: Digest,
        valid_from: Option<Instant>,
        valid_until: Option<Instant>,
        precedence: u32,
    },
    /// Governing source version withdrawal strictly at its own permitted cut.
    SourceWithdrawal {
        authority: String,
        source_key: String,
        version_id: String,
        reason: String,
    },
    /// Tape-recorded System One decision-model reply (`bison-1` / `groundhog-1`) binding question,
    /// request, reply digests, deployment metadata, and exact response payload bytes.
    SystemOneReply {
        question_digest: Digest,
        request_digest: Digest,
        reply_digest: Digest,
        deployment_id: String,
        model_version: String,
        payload_bytes: Vec<u8>,
    },
    /// Full two-sided order-book ladder snapshot in exact rationals (`(price, size)` per level)
    /// carrying explicit price unit (never conflated with `TradePrint`!).
    OrderBookSnapshot {
        bids: Vec<(ExactRat, ExactRat)>,
        asks: Vec<(ExactRat, ExactRat)>,
        unit: String,
    },
    /// Primary-source / cross-asset reference measurement (e.g. CFB 5Hz / 60s avg, Coinbase spot,
    /// Treasury yields, NWS temperature, option IV) with explicit unit & metric kind — never
    /// colliding with `[0, 1]` binary contract price channels!
    ReferenceQuote {
        value: ExactRat,
        unit: String,
        metric_kind: String,
    },
    /// Private account cash/reserve statement reconciled from venue/keeper evidence.
    AccountStatement {
        account_key: String,
        currency: String,
        free_cash: ExactRat,
        reserved_cash: ExactRat,
        statement_digest: Digest,
    },
    /// Private venue order lifecycle event (submission ack, working remainder, cancel, terminal).
    OrderEvent {
        account_key: String,
        client_order_id: String,
        venue_order_id: Option<String>,
        instrument_id: String,
        side: String,
        limit_price: ExactRat,
        requested_qty: ExactRat,
        filled_qty: ExactRat,
        remaining_qty: ExactRat,
        status: String,
    },
    /// Private venue fill and cash-posting debit/credit record.
    FillPosting {
        account_key: String,
        client_order_id: String,
        fill_id: String,
        instrument_id: String,
        side: String,
        fill_price: ExactRat,
        fill_qty: ExactRat,
        fee_charged: ExactRat,
        balance_delta: ExactRat,
        currency: String,
    },
    /// Constitutive live forecast recorded onto tape BEFORE determination (`sierra-centre-a399a10` §1,
    /// LCF Rule 3: distinct from offline `HistoricalReplayForecast` so `TrajectoryLawTransportCertificate`
    /// accepts ONLY tape-recorded pre-determination forecast issuances across arbitrary typed answer
    /// spaces — zero binary-only ceiling!).
    ForecastIssuance {
        posing_id: PosingId,
        forecast_id: ForecastId,
        model_bundle_digest: Digest,
        scope_id: String,
        predicted_answer: AnswerValue,
        credal_family_digest: Digest,
        lineage_digest: Digest,
    },
    /// Constitutive law-family probability upper bound on an atomic provenance event recorded onto
    /// tape (LCF-seals `reading::tail::ProvenanceAtom` strictly against `Dataset`, refusing
    /// caller-supplied probabilities or unauthenticated law strings!).
    LawFamilyAtomBound {
        atom_id: String,
        law_family_digest: Digest,
        max_prob_in_admitted_family: ExactRat,
    },
    /// Constitutive exact-core verification or CEGIS counterexample refutation recorded onto tape
    /// (`NORTH_STAR_AND_REALITY.md` §2: every counterexample world the exact core proves becomes
    /// first-class permanent supervision for `RecurrentReasoner` and `Z*`!).
    ExactCoreVerdict {
        proposal_digest: Digest,
        scope_id: String,
        /// `true` = `Established` certified bracket; `false` = `Refuted` counterexample witness!
        established: bool,
        verified_lower_bound: Option<ExactRat>,
        verified_upper_bound: Option<ExactRat>,
        witness_world_id: Option<String>,
        witness_payout_vector: Vec<ExactRat>,
    },
}

/// One licensed assertion emitted by [`RawRecordEvaluator`] from a raw tape record (custody-side).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EstablishedAssertion {
    /// Tape sequence index where the record arrived (`receipt`).
    pub record_seq: Seq,
    /// Least cut sequence at which this assertion becomes usable (`available_at >= record_seq + 1`).
    pub available_at: Seq,
    /// Stable sourced row identifier (e.g. `"pmus.settlement.v1"` — never carries smuggled values!).
    pub row_id: String,
    /// Full typed schema content of the assertion.
    pub content: AssertionContent,
    /// Optional authoritative occurrence identity so repeated arrivals keep one identity.
    pub occurrence_id: Option<OccurrenceId>,
    /// Optional revision identifier under the writer's revision rule.
    pub revision_key: Option<String>,
    /// Optional permitted source-clock instant & precision licensed by the writer.
    pub permitted_source_instant: Option<Instant>,
    /// Origin/writer that emitted the record.
    pub authority: String,
    /// Constitutive writer attributed to the target mechanism (`force()` compares `authority == target_mechanism_writer`).
    pub target_mechanism_writer: String,
    pub stratum: ProvenanceStratum,
    pub lineage: Vec<String>,
    pub subject: SubjectId,
    /// Custody-only arrival locator (physical `record_seq` stays in custody!).
    pub arrival: Option<OccurrenceArrival>,
    /// Named release event (e.g. established RFQ closure/trade under Rule 5.3(n)(vii)) if this
    /// record establishes a permission-release condition at this cut.
    pub releases_condition: Option<String>,
}

impl EstablishedAssertion {
    /// Derive constitutive vs. reportive force strictly from writer attribution (`forceOf`).
    pub fn force(&self) -> AssertionForce {
        if self.authority == self.target_mechanism_writer {
            AssertionForce::Constitutive
        } else {
            AssertionForce::Reportive
        }
    }

    /// True iff this assertion is public (not `QueryHyp`), received before `cut`, and usable by `cut`
    /// (`World/Evidence.lean` + `reviews/sierra-world-b3ff4b5.md` public-stratum guard).
    pub fn is_usable_at(&self, cut: Cut) -> bool {
        self.stratum != ProvenanceStratum::QueryHyp
            && self.record_seq < cut.next
            && self.available_at <= cut.next
    }
}

/// **Sealed** permitted assertion exposed to restricted consumers (`PosingRule`,
/// `RestrictedAssessor`, `rust/latent`, `model/`): carries full typed schema content,
/// occurrence/revision identity, permitted clock bounds, and provenance — with ZERO raw tape
/// `Seq`/`Cut` and **ONE** `pub(crate)` constructor strictly inside `dataset::fold::Fold`!
///
/// External crates CANNOT hand-fabricate a `PermittedAssertion` or smuggle a book quote as a
/// `TradePrint` (compile-time LCF enforcement!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedAssertion {
    /// Dense index within the permitted assertion stream (`0, 1, 2, ...` — leaks zero barred count!).
    pub(crate) projected_index: u64,
    /// Dense permitted transition step at which this assertion first became usable & permitted.
    pub(crate) exposed_at_permitted_step: u64,
    /// True iff this permitted assertion became newly visible on the latest permitted transition.
    pub(crate) newly_visible_at_cut: bool,
    pub(crate) row_id: String,
    pub(crate) content: AssertionContent,
    pub(crate) occurrence_id: Option<OccurrenceId>,
    pub(crate) revision_key: Option<String>,
    pub(crate) permitted_source_instant: Option<Instant>,
    pub(crate) authority: String,
    pub(crate) target_mechanism_writer: String,
    pub(crate) stratum: ProvenanceStratum,
    pub(crate) lineage: Vec<String>,
    pub(crate) subject: SubjectId,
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
            row_id: a.row_id.clone(),
            content: a.content.clone(),
            occurrence_id: a.occurrence_id.clone(),
            revision_key: a.revision_key.clone(),
            permitted_source_instant: a.permitted_source_instant.clone(),
            authority: a.authority.clone(),
            target_mechanism_writer: a.target_mechanism_writer.clone(),
            stratum: a.stratum,
            lineage: a.lineage.clone(),
            subject: a.subject.clone(),
            releases_condition: a.releases_condition.clone(),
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

    pub fn row_id(&self) -> &str {
        &self.row_id
    }

    pub fn content(&self) -> &AssertionContent {
        &self.content
    }

    pub fn occurrence_id(&self) -> Option<&OccurrenceId> {
        self.occurrence_id.as_ref()
    }

    pub fn revision_key(&self) -> Option<&str> {
        self.revision_key.as_deref()
    }

    pub fn permitted_source_instant(&self) -> Option<&Instant> {
        self.permitted_source_instant.as_ref()
    }

    pub fn authority(&self) -> &str {
        &self.authority
    }

    pub fn target_mechanism_writer(&self) -> &str {
        &self.target_mechanism_writer
    }

    pub fn stratum(&self) -> ProvenanceStratum {
        self.stratum
    }

    pub fn lineage(&self) -> &[String] {
        &self.lineage
    }

    pub fn subject(&self) -> &SubjectId {
        &self.subject
    }

    pub fn releases_condition(&self) -> Option<&str> {
        self.releases_condition.as_deref()
    }

    pub fn force(&self) -> AssertionForce {
        if self.authority == self.target_mechanism_writer {
            AssertionForce::Constitutive
        } else {
            AssertionForce::Reportive
        }
    }
}

/// Sealed, structurally filtered view passed into restricted consumers (`PosingRule`,
/// `RestrictedAssessor`, `rust/latent`, `model/`) by [`crate::fold::Fold`].
///
/// Contains ZERO raw tape `Cut`, ZERO raw `Seq`, and ZERO barred record counts; `permitted_step`
/// advances ONLY on permitted assertion or coverage transitions and `projection_digest` commits
/// to EVERY visible semantic field including typed content and coverage projections.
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

    /// Dense monotonic counter of permitted transitions (`0, 1, 2, ...`) — invariant to inserting
    /// any number of barred records!
    pub fn permitted_step(&self) -> u64 {
        self.permitted_step
    }

    /// Digest derived strictly from `(term, permitted entries, permitted coverage transitions)`
    /// covering EVERY visible semantic field!
    pub fn projection_digest(&self) -> Digest {
        self.projection_digest
    }

    pub fn entries(&self) -> &[PermittedAssertion] {
        self.entries
    }

    /// Contiguous tail slice of permitted assertions that became newly visible on this permitted
    /// transition (O(Δ) access without scanning the entire history!).
    pub fn newly_visible(&self) -> &[PermittedAssertion] {
        &self.entries[self.newly_visible_start..]
    }
}

/// Custody-free per-stream coverage summary carrying full licensed `(ProjectionSpec, TimeWindow,
/// PermittedCheckpointSummary)` evidence (NOT a stripped Boolean!) with dense permitted-only
/// `projected_stream_id` and ZERO raw `StreamId`/`RunId`/`Seq`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedStreamCoverage {
    pub projected_stream_id: u64,
    pub origin: String,
    pub channel: String,
    pub keep_class: KeepClass,
    pub has_attested_basis: bool,
    pub licensed_projections: Vec<ProjectionSpec>,
    pub licensed_windows: Vec<TimeWindow>,
    pub licensed_checkpoints: Vec<PermittedCheckpointSummary>,
}

/// Custody-free coverage summary passed into [`RestrictedAssessor::assess_posing`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PermittedCoverageSummary {
    pub streams: Vec<PermittedStreamCoverage>,
}

/// Custody-free desk-action handle carried inside [`PosingProposal`] (`sierra-centre-08cdd4e.md` §2:
/// carries ZERO raw `act_seq: Seq`; [`crate::fold::Fold`] binds physical `act_seq` at custody!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedDeskAction {
    pub action_key: String,
    pub policy_key: String,
    pub policy_support_summary: String,
    pub action_permitted_step: u64,
}

/// Cut-free posing proposal emitted by a restricted [`PosingRule`].
///
/// [`crate::fold::Fold`] attaches custody `input_cut` and physical `act_seq` strictly at the
/// verification boundary outside the restricted rule!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PosingProposal {
    pub id: PosingId,
    pub query: Query,
    pub version_rule: VersionRule,
    pub posing_rule_id: String,
    pub posing_rule_version: String,
    pub desk_action: Option<PermittedDeskAction>,
}

/// Finality result inside a custody-free [`EvaluatedPermittedQuery`] referencing dense
/// `projected_index` entries instead of raw `Seq` ordinals.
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

/// Custody-free answer support emitted by [`RestrictedAssessor::assess_posing`]; [`crate::fold::Fold`]
/// resolves every `projected_index` to its authenticated `Seq` at the verification boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PermittedSupport {
    Established {
        value: AnswerValue,
        finality: PermittedFinality,
    },
    Enclosure {
        lower: Option<ExactRat>,
        upper: Option<ExactRat>,
        compatible_values: Option<Vec<AnswerValue>>,
        open_premises: Vec<OpenPremise>,
    },
    Conflict {
        conflicting_projected_indices: Vec<u64>,
        readback_job: String,
    },
}

/// Custody-free censoring status emitted by [`RestrictedAssessor::assess_posing`]; [`crate::fold::Fold`]
/// binds custody `endpoint_cut` strictly at the verification boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PermittedCensoring {
    Uncensored,
    RightCensored {
        prior_absence_evidence: Option<Vec<CoverageClaimId>>,
        still_due_horizon: Option<Instant>,
    },
    IntervalCensored {
        lower_projected_index: u64,
        upper_projected_index: u64,
        evidence_projected_indices: Vec<u64>,
    },
}

/// Custody-free output of evaluating a posing against [`PermittedAssertionView`] and
/// [`PermittedCoverageSummary`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvaluatedPermittedQuery {
    pub support: PermittedSupport,
    pub censoring: PermittedCensoring,
    pub coverage_refs: Vec<CoverageClaimId>,
    pub evidence_projected_indices: Vec<u64>,
    pub authority_lineage: Vec<String>,
}

/// Custody-side raw record evaluator (`Establishes` row decoder).
///
/// Structurally separated from [`RestrictedAssessor`] so raw tape records can NEVER share mutable
/// state with restricted assessment (`reviews/sierra-centre-08cdd4e.md` §2).
pub trait RawRecordEvaluator {
    /// Cryptographic digest identifying the exact set of sourced rows and evaluator version.
    fn version_digest(&self) -> Digest;

    /// Map one raw tape record (plus its live `Run` and optional `Opened` stream metadata) into
    /// zero or more typed licensed assertions, without mutating earlier cuts.
    fn evaluate_record(
        &self,
        record: &Record,
        run: Option<&Run>,
        stream: Option<&Opened>,
        cut_after_record: Cut,
    ) -> Result<Vec<EstablishedAssertion>, DatasetError>;
}

/// Factored restricted assessment capability (`sierra-centre-08cdd4e.md` §2).
///
/// Sees ONLY the sealed [`PermittedAssertionView`] and [`PermittedCoverageSummary`] — NEVER raw
/// tape records, raw `Cut`, raw `Seq`, or barred metadata!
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

/// A prefix-only posing rule: invoked by [`crate::fold::Fold`] ONLY when a permitted transition
/// advances `permitted_view`, receiving ZERO raw tape `Cut` or `Seq`!
pub trait PosingRule {
    fn rule_id(&self) -> &str;
    fn rule_version(&self) -> &str;
    fn rule_digest(&self) -> Digest;

    /// Propose cut-free [`PosingProposal`]s strictly from `permitted_view`.
    fn propose_posings(
        &self,
        permitted_view: &PermittedAssertionView<'_>,
        next_posing_id: &mut u64,
    ) -> Result<Vec<PosingProposal>, DatasetError>;
}
