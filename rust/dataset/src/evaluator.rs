//! Single injected `Establishes` boundary (`2026-12-07-dataset-fold.md` §§6, 11; aligned 1:1 with
//! `lean/SemArb/World/Evidence.lean`, `lean/S1/WorkspaceProvenance.lean`, and
//! `reviews/sierra-centre-3a26ad9c.md`).
//!
//! Key invariants enforced by types:
//! - `dataset` grows **zero private `Establishes` evaluator** and **zero venue-specific decoders**.
//! - Receipt (`record_seq`) and usability (`available_at`) are kept strictly separate; question-local
//!   `ProvenanceStratum::QueryHyp` is rejected from public usability.
//! - Assertion force (`Constitutive` vs. `Reportive`) is derived strictly from comparing
//!   `authority` against `target_mechanism_writer`.
//! - **Strict custody / restricted-consumer separation (`sierra-centre-3a26ad9c.md` §1):**
//!   Neither [`PosingRule::propose_posings`] nor [`EvidenceEvaluator::assess_posing`] receives a
//!   raw tape `Cut`, raw `Seq`, raw `StreamId`, or barred record counts! Both consume strictly the
//!   dense exposure-order [`PermittedAssertionView`] and [`PermittedCoverageSummary`]; [`crate::fold::Fold`]
//!   resolves projected indices back to custody `Seq`/`Cut` strictly at the verification boundary.

use tape::record::{Cut, Digest, Opened, Record, Run, Seq};

use crate::clock::Instant;
use crate::coverage::{CoverageClaimId, KeepClass};
use crate::objects::{
    AnswerValue, DeskActionAttribution, OccurrenceArrival, OpenPremise, PosingId, Query, SubjectId,
    VersionRule,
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

/// One licensed assertion emitted by the single `Establishes` evaluator from a tape record
/// (custody-side representation; restricted consumers see only [`PermittedAssertion`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EstablishedAssertion {
    /// Tape sequence index where the record arrived (`receipt`).
    pub record_seq: Seq,
    /// Least cut sequence at which this assertion becomes usable (`available_at >= record_seq + 1`).
    pub available_at: Seq,
    pub row_id: String,
    /// Origin/writer that emitted the record.
    pub authority: String,
    /// Constitutive writer attributed to the target mechanism (`force()` compares `authority == target_mechanism_writer`).
    pub target_mechanism_writer: String,
    pub stratum: ProvenanceStratum,
    pub lineage: Vec<String>,
    pub subject: SubjectId,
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

/// One permitted assertion exposed to restricted consumers (`PosingRule`, `assess_posing`,
/// `rust/latent`, `model/`): carries ZERO raw tape `Seq`/`Cut`, using dense exposure-order
/// `projected_index` and `exposed_at_permitted_step` instead.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedAssertion {
    /// Dense index within the permitted assertion stream (`0, 1, 2, ...` — leaks zero barred count!).
    pub projected_index: u64,
    /// Dense permitted transition step at which this assertion first became usable & permitted.
    pub exposed_at_permitted_step: u64,
    /// True iff this permitted assertion became newly visible on the latest permitted transition.
    pub newly_visible_at_cut: bool,
    pub row_id: String,
    pub authority: String,
    pub target_mechanism_writer: String,
    pub stratum: ProvenanceStratum,
    pub lineage: Vec<String>,
    pub subject: SubjectId,
    pub releases_condition: Option<String>,
}

impl PermittedAssertion {
    pub fn force(&self) -> AssertionForce {
        if self.authority == self.target_mechanism_writer {
            AssertionForce::Constitutive
        } else {
            AssertionForce::Reportive
        }
    }
}

/// Structurally filtered view passed into restricted consumers (`PosingRule`, `assess_posing`,
/// `rust/latent`, `model/`) by [`crate::fold::Fold`].
///
/// Contains ZERO raw tape `Cut`, ZERO raw `Seq`, and ZERO barred record counts; `permitted_step`
/// advances ONLY on permitted transitions and `projection_digest` commits to EVERY visible field.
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

    /// Digest derived strictly from `(term, permitted entries)` covering EVERY visible semantic
    /// field (`projected_index`, `exposed_at_permitted_step`, `row_id`, `authority`,
    /// `target_mechanism_writer`, `force`, `stratum`, `lineage`, `subject`, `releases_condition`).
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

/// Custody-free per-stream coverage summary exposed to restricted consumers (dense permitted-only
/// `projected_stream_id`, ZERO raw `StreamId`/`RunId`/`Seq` or barred streams).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedStreamCoverage {
    pub projected_stream_id: u64,
    pub origin: String,
    pub channel: String,
    pub keep_class: KeepClass,
    pub has_attested_basis: bool,
    pub has_contiguous_sequence: bool,
}

/// Custody-free coverage summary passed into [`EvidenceEvaluator::assess_posing`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PermittedCoverageSummary {
    pub streams: Vec<PermittedStreamCoverage>,
}

/// Cut-free posing proposal emitted by a restricted [`PosingRule`].
///
/// [`crate::fold::Fold`] attaches the custody `input_cut` strictly at the verification boundary
/// outside the restricted rule so the rule can never observe or branch on raw tape ordinals!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PosingProposal {
    pub id: PosingId,
    pub query: Query,
    pub version_rule: VersionRule,
    pub posing_rule_id: String,
    pub posing_rule_version: String,
    pub desk_action: Option<DeskActionAttribution>,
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

/// Custody-free answer support emitted by [`EvidenceEvaluator::assess_posing`]; [`crate::fold::Fold`]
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

/// Custody-free censoring status emitted by [`EvidenceEvaluator::assess_posing`]; [`crate::fold::Fold`]
/// binds the custody `endpoint_cut` strictly at the verification boundary.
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

/// The single `Establishes` contract consumed by [`crate::fold::Fold`].
///
/// Implemented by `exact`'s proved evaluator in production, and by independent specification
/// oracles and perturbed-row failing controls in verification suites.
pub trait EvidenceEvaluator {
    /// Cryptographic digest identifying the exact set of sourced rows and evaluator version.
    fn version_digest(&self) -> Digest;

    /// Map one raw tape record (plus its live `Run` and optional `Opened` stream metadata) into
    /// zero or more licensed assertions, without mutating earlier cuts.
    fn evaluate_record(
        &self,
        record: &Record,
        run: Option<&Run>,
        stream: Option<&Opened>,
        cut_after_record: Cut,
    ) -> Result<Vec<EstablishedAssertion>, DatasetError>;

    /// Assess `posing` reading STRICTLY the custody-free [`PermittedAssertionView`] and
    /// [`PermittedCoverageSummary`] (ZERO raw tape `Cut`, `Seq`, `StreamId`, or barred metadata).
    ///
    /// `posing_permitted_step` is the dense permitted transition step at which `posing` was created.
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
