//! Single injected `Establishes` boundary (`2026-12-07-dataset-fold.md` §§6, 11).
//!
//! `dataset` grows **zero private `Establishes` evaluator** and **zero venue-specific row
//! decoders**. Every reading of raw tape bytes into established facts, warranted enclosures, or
//! open premises crosses this single trait boundary so `exact`'s Lean-verified evaluator plugs
//! directly in once `World/Evidence.lean` lands.

use tape::record::{Cut, Digest, Opened, Record, Run, Seq};

use crate::coverage::CoverageState;
use crate::objects::{AnswerSupport, Censoring, OccurrenceArrival, Posing, SubjectId, VersionRule};
use crate::DatasetError;

/// One licensed assertion emitted by the single `Establishes` evaluator from a tape record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EstablishedAssertion {
    pub record_seq: Seq,
    pub row_id: String,
    pub authority: String,
    pub subject: SubjectId,
    pub arrival: Option<OccurrenceArrival>,
    /// Named release event (e.g. established RFQ closure/trade under Rule 5.3(n)(vii)) if this
    /// record establishes a permission-release condition at this cut.
    pub releases_condition: Option<String>,
}

/// Output of evaluating a single posing against the accumulated licensed evidence at `evaluation_cut`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvaluatedQuery {
    pub support: AnswerSupport,
    pub censoring: Censoring,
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

    /// Assess `posing` using ONLY assertions whose `record_seq < evaluation_cut.next` and the
    /// coverage state through `evaluation_cut`, respecting `version_rule`.
    fn assess_posing(
        &self,
        posing: &Posing,
        version_rule: &VersionRule,
        evaluation_cut: Cut,
        assertions_through_cut: &[EstablishedAssertion],
        coverage_through_cut: &CoverageState,
    ) -> Result<EvaluatedQuery, DatasetError>;
}

/// A prefix-only posing rule: decides what new queries (if any) to pose at `input_cut` reading
/// strictly the permitted assertions through `input_cut`.
pub trait PosingRule {
    fn rule_id(&self) -> &str;
    fn rule_version(&self) -> &str;
    fn rule_digest(&self) -> Digest;

    /// Decide posings emitted at `input_cut` using ONLY permitted assertions at `< input_cut.next`.
    fn propose_posings(
        &self,
        input_cut: Cut,
        permitted_assertions: &[EstablishedAssertion],
        next_posing_id: &mut u64,
    ) -> Result<Vec<Posing>, DatasetError>;
}
