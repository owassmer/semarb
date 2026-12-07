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
}

/// Typed answer value at the precision its writer states.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AnswerValue {
    Boolean(bool),
    GradedRational { value: ExactRat, unit: String },
    Instant(Instant),
    Symbol { vocabulary: String, token: String },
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
                AnswerValue::Boolean(_),
                AnswerType::GradedRational { .. } | AnswerType::Instant | AnswerType::Symbol { .. },
            )
            | (
                AnswerValue::GradedRational { .. },
                AnswerType::Boolean | AnswerType::Instant | AnswerType::Symbol { .. },
            )
            | (
                AnswerValue::Instant(_),
                AnswerType::Boolean | AnswerType::GradedRational { .. } | AnswerType::Symbol { .. },
            )
            | (
                AnswerValue::Symbol { .. },
                AnswerType::Boolean | AnswerType::GradedRational { .. } | AnswerType::Instant,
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

/// Immutable cut-indexed dataset binding its reconstruction inputs (`2026-12-07-dataset-fold.md` §2).
///
/// Holds references (`Cut`, `Seq`) to tape evidence — never copies raw payloads into feature rows.
/// Maintains an authenticated cut chain (`cut_history: BTreeMap<Seq, Digest>`) so every posing,
/// forecast, and assessment cut is authenticated along one tape prefix: two distinct digests at
/// the same ordinal are impossible by construction.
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
        }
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
        };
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
