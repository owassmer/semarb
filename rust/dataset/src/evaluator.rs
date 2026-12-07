//! Single injected `Establishes` boundary (`2026-12-07-dataset-fold.md` §§6, 11; aligned 1:1 with
//! `lean/SemArb/World/Evidence.lean` and `lean/S1/WorkspaceProvenance.lean`).
//!
//! `dataset` grows **zero private `Establishes` evaluator** and **zero venue-specific row
//! decoders**. Every reading of raw tape bytes into established facts, warranted enclosures, or
//! open premises crosses this single trait boundary so `exact`'s Lean-verified evaluator plugs
//! directly in once `World/Evidence.lean` and `rust/exact` land.
//!
//! Key invariants enforced by types:
//! - Receipt (`record_seq`) and usability (`available_at`) are kept strictly separate.
//! - Assertion force (`Constitutive` vs. `Reportive`) is NEVER stored on an `Establishes` row; it
//!   is derived strictly from comparing `authority` against `target_mechanism_writer`.
//! - `PosingRule::propose_posings` receives ONLY a [`PermittedAssertionView`] filtered through the
//!   fold's active `InformationTerm` — never the raw unfiltered assertion stream.

use tape::record::{Cut, Digest, Opened, Record, Run, Seq};

use crate::coverage::{CoverageClaimId, CoverageState};
use crate::objects::{AnswerSupport, Censoring, OccurrenceArrival, Posing, SubjectId, VersionRule};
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

/// One licensed assertion emitted by the single `Establishes` evaluator from a tape record.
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

/// One permitted assertion exposed to a restricted [`PosingRule`]: raw tape `Seq` gaps from
/// barred records are hidden behind a dense `projected_index` and an arrival flag (`arrived_at_cut`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedAssertion {
    /// Dense index within the permitted assertion stream (0, 1, 2, ... — leaks zero barred count!).
    pub projected_index: u64,
    /// True iff this permitted assertion became newly visible at the current cut.
    pub newly_visible_at_cut: bool,
    pub row_id: String,
    pub authority: String,
    pub target_mechanism_writer: String,
    pub stratum: ProvenanceStratum,
    pub lineage: Vec<String>,
    pub subject: SubjectId,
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

/// Structurally filtered view passed into [`PosingRule::propose_posings`] by [`crate::fold::Fold`].
///
/// Guarantees that a posing rule NEVER observes barred records (neither their payloads, nor their
/// existence, nor raw sequence gaps caused by them).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedAssertionView<'a> {
    term: &'a InformationTerm,
    projection_digest: Digest,
    entries: &'a [PermittedAssertion],
    newly_visible_start: usize,
}

impl<'a> PermittedAssertionView<'a> {
    pub(crate) fn new(
        term: &'a InformationTerm,
        projection_digest: Digest,
        entries: &'a [PermittedAssertion],
        newly_visible_start: usize,
    ) -> Self {
        PermittedAssertionView {
            term,
            projection_digest,
            entries,
            newly_visible_start: newly_visible_start.min(entries.len()),
        }
    }

    pub fn term(&self) -> &InformationTerm {
        self.term
    }

    /// Digest derived strictly from `(term, permitted entries)` — invariant to barred records.
    pub fn projection_digest(&self) -> Digest {
        self.projection_digest
    }

    pub fn entries(&self) -> &[PermittedAssertion] {
        self.entries
    }

    /// Contiguous tail slice of permitted assertions that became newly visible at this cut
    /// (O(Δ) access without scanning the entire history!).
    pub fn newly_visible(&self) -> &[PermittedAssertion] {
        &self.entries[self.newly_visible_start..]
    }
}

/// Output of evaluating a single posing against the accumulated licensed evidence at `evaluation_cut`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvaluatedQuery {
    pub support: AnswerSupport,
    pub censoring: Censoring,
    pub coverage_refs: Vec<CoverageClaimId>,
    pub evidence_seqs: Vec<Seq>,
    pub arrivals: Vec<OccurrenceArrival>,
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

    /// Assess `posing` using ONLY usable permitted assertions at `evaluation_cut` and the coverage
    /// state through `evaluation_cut`, respecting `version_rule`.
    fn assess_posing(
        &self,
        posing: &Posing,
        version_rule: &VersionRule,
        evaluation_cut: Cut,
        usable_permitted_assertions: &[EstablishedAssertion],
        coverage_through_cut: &CoverageState,
    ) -> Result<EvaluatedQuery, DatasetError>;
}

/// A prefix-only posing rule: decides what new queries (if any) to pose at `input_cut` reading
/// strictly the [`PermittedAssertionView`] permitted by the fold's active [`InformationTerm`].
pub trait PosingRule {
    fn rule_id(&self) -> &str;
    fn rule_version(&self) -> &str;
    fn rule_digest(&self) -> Digest;

    /// Decide posings emitted at `input_cut` using ONLY permitted assertions in `permitted_view`.
    fn propose_posings(
        &self,
        input_cut: Cut,
        permitted_view: &PermittedAssertionView<'_>,
        next_posing_id: &mut u64,
    ) -> Result<Vec<Posing>, DatasetError>;
}
