//! Kernel-native polymorphic `QueryUniverse`, checked-enclosure `GovernedAnswer`, 3-way
//! `CheckerVerdict`, 3-direction `DiscoveryTrigger`, 4-kind `ProposalKind`, and unified
//! meta-agency `DeskMove` on opaque [`EntityKey`] identities and arbitrary-precision
//! `exact::num::Q` (`lean/SemArb/Realization/Latent.lean` §§1, 3, 6).

use std::fmt;

use dataset::num_util::{q_ge, q_gt, q_le, q_to_ratio_string};
use dataset::objects::{
    AnswerSupport, AnswerType, AnswerValue, Dataset, EntityKey, OpenPremise, PosingId,
};
use dataset::scoring::{
    CertifiedBinaryKlEnclosure, LikelihoodKlBallCertificate, TrajectoryLawTransportCertificate,
};
use exact::num::Q;
use reading::closure::ClosureResult;
use reading::compose::CashCompletionCorrespondence;
use reading::passage::{Passage, PayloadStore, SourceBindingMap, WriterScopedSourceId};
use tape::record::{Cut, Digest};

use crate::bridge::entity_qid;
use crate::LatentError;

/// Every admissible move competing under one long-run bankroll-growth objective in `Z*`.
#[derive(Clone, PartialEq, Eq)]
pub enum DeskMove {
    VenueAct {
        intent_id: String,
        subjects: Vec<EntityKey>,
        estimated_cost_usd: Q,
    },
    AcquireSource {
        job_id: String,
        subjects: Vec<EntityKey>,
        premise: OpenPremise,
        estimated_cost_usd: Q,
    },
    ReasonStep {
        scope_id: String,
        subjects: Vec<EntityKey>,
        step_index: u64,
        latency_decay_usd: Q,
    },
    VerifyWithExact {
        scope_id: String,
        subjects: Vec<EntityKey>,
        proposal_kind: ProposalKind,
        compute_cost_usd: Q,
    },
    TrainOrScaleModel {
        target_model_id: String,
        subjects: Vec<EntityKey>,
        cost_asset: String,
        cost_usd: Q,
    },
}

impl fmt::Debug for DeskMove {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DeskMove::VenueAct {
                intent_id,
                subjects,
                estimated_cost_usd,
            } => f
                .debug_struct("VenueAct")
                .field("intent_id", intent_id)
                .field("subjects", subjects)
                .field("estimated_cost_usd", &q_to_ratio_string(estimated_cost_usd))
                .finish(),
            DeskMove::AcquireSource {
                job_id,
                subjects,
                premise,
                estimated_cost_usd,
            } => f
                .debug_struct("AcquireSource")
                .field("job_id", job_id)
                .field("subjects", subjects)
                .field("premise", premise)
                .field("estimated_cost_usd", &q_to_ratio_string(estimated_cost_usd))
                .finish(),
            DeskMove::ReasonStep {
                scope_id,
                subjects,
                step_index,
                latency_decay_usd,
            } => f
                .debug_struct("ReasonStep")
                .field("scope_id", scope_id)
                .field("subjects", subjects)
                .field("step_index", step_index)
                .field("latency_decay_usd", &q_to_ratio_string(latency_decay_usd))
                .finish(),
            DeskMove::VerifyWithExact {
                scope_id,
                subjects,
                proposal_kind,
                compute_cost_usd,
            } => f
                .debug_struct("VerifyWithExact")
                .field("scope_id", scope_id)
                .field("subjects", subjects)
                .field("proposal_kind", proposal_kind)
                .field("compute_cost_usd", &q_to_ratio_string(compute_cost_usd))
                .finish(),
            DeskMove::TrainOrScaleModel {
                target_model_id,
                subjects,
                cost_asset,
                cost_usd,
            } => f
                .debug_struct("TrainOrScaleModel")
                .field("target_model_id", target_model_id)
                .field("subjects", subjects)
                .field("cost_asset", cost_asset)
                .field("cost_usd", &q_to_ratio_string(cost_usd))
                .finish(),
        }
    }
}

/// The three live discovery directions in `Z*`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiscoveryTrigger {
    NewListing {
        listing: EntityKey,
        governing_source: WriterScopedSourceId,
        terms: Vec<Passage>,
    },
    SourceArrival {
        version: WriterScopedSourceId,
    },
    JointUniverse {
        focus: Vec<EntityKey>,
    },
}

/// Every exact-checkable primal or dual object `Z*` proposes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProposalKind {
    PrimalAndDual,
    AdversarialMixture,
    FundingInvariant,
    Custom(String),
}

/// Positive MECE 3-way verdict returned by `exact`.
#[derive(Clone, PartialEq, Eq)]
pub enum CheckerVerdict {
    Established {
        certificate_digest: Digest,
        verified_lower_bound: Q,
        verified_upper_bound: Q,
    },
    Refuted {
        witness_id: String,
        violated_claim: String,
        witness_payout_vector: Vec<Q>,
        witness_digest: Digest,
    },
    Rejected {
        reason: String,
        open_jobs: Vec<OpenPremise>,
    },
}

impl fmt::Debug for CheckerVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CheckerVerdict::Established {
                certificate_digest,
                verified_lower_bound,
                verified_upper_bound,
            } => f
                .debug_struct("Established")
                .field("certificate_digest", certificate_digest)
                .field(
                    "verified_lower_bound",
                    &q_to_ratio_string(verified_lower_bound),
                )
                .field(
                    "verified_upper_bound",
                    &q_to_ratio_string(verified_upper_bound),
                )
                .finish(),
            CheckerVerdict::Refuted {
                witness_id,
                violated_claim,
                witness_payout_vector,
                witness_digest,
            } => {
                let pv: Vec<String> = witness_payout_vector
                    .iter()
                    .map(q_to_ratio_string)
                    .collect();
                f.debug_struct("Refuted")
                    .field("witness_id", witness_id)
                    .field("violated_claim", violated_claim)
                    .field("witness_payout_vector", &pv)
                    .field("witness_digest", witness_digest)
                    .finish()
            }
            CheckerVerdict::Rejected { reason, open_jobs } => f
                .debug_struct("Rejected")
                .field("reason", reason)
                .field("open_jobs", open_jobs)
                .finish(),
        }
    }
}

/// Exact-checkable proposal extracted from `RecurrentReasoner`.
#[derive(Clone, PartialEq, Eq)]
pub struct ExactCheckableProposal {
    pub proposal_id: String,
    pub scope_id: String,
    pub kind: ProposalKind,
    pub claim_ids: Vec<String>,
    pub weights: Vec<Q>,
    pub candidate_world_payouts: Vec<(String, Vec<Q>)>,
    pub proposed_margin: Q,
    pub supporting_hypothesis_ids: Vec<String>,
}

impl fmt::Debug for ExactCheckableProposal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ws: Vec<String> = self.weights.iter().map(q_to_ratio_string).collect();
        f.debug_struct("ExactCheckableProposal")
            .field("proposal_id", &self.proposal_id)
            .field("scope_id", &self.scope_id)
            .field("kind", &self.kind)
            .field("claim_ids", &self.claim_ids)
            .field("weights", &ws)
            .field("proposed_margin", &q_to_ratio_string(&self.proposed_margin))
            .finish()
    }
}

/// Discovered economic scope returned by 3-direction `discover`.
#[derive(Clone, PartialEq, Eq)]
pub struct DiscoveredScope {
    pub scope_id: String,
    pub subjects: Vec<EntityKey>,
    pub governing_sources: Vec<WriterScopedSourceId>,
    pub coupling_score: Q,
    pub estimated_opportunity: Q,
    pub trigger_kind: String,
}

impl fmt::Debug for DiscoveredScope {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DiscoveredScope")
            .field("scope_id", &self.scope_id)
            .field("subjects", &self.subjects)
            .field("coupling_score", &q_to_ratio_string(&self.coupling_score))
            .field(
                "estimated_opportunity",
                &q_to_ratio_string(&self.estimated_opportunity),
            )
            .field("trigger_kind", &self.trigger_kind)
            .finish()
    }
}

/// One open-vocabulary semantic candidate label with pretrained semantic block embeddings.
#[derive(Debug, Clone, PartialEq)]
pub struct SemanticLabelCandidate {
    pub label: String,
    pub semantic_blocks: Vec<Vec<f32>>,
}

/// Open polymorphic query universe of `Z*`.
#[derive(Debug, Clone, PartialEq)]
#[allow(clippy::large_enum_variant)]
pub enum LatentQuery {
    ScalarLeaf {
        question_id: String,
        subject: EntityKey,
        answer_type: AnswerType,
    },
    SemanticDistribution {
        question_id: String,
        subject: EntityKey,
        candidates: Vec<SemanticLabelCandidate>,
    },
    CashCompletion {
        scope_id: String,
        subjects: Vec<EntityKey>,
    },
    CredalDistribution {
        scope_id: String,
        subject: EntityKey,
        kl_certificate: Option<LikelihoodKlBallCertificate>,
        trajectory_certificate: Option<TrajectoryLawTransportCertificate>,
    },
    ContinuationValue {
        policy_id: String,
        subject: EntityKey,
        policy_features_millis: Vec<i64>,
    },
    FundedVoI {
        desk_move: DeskMove,
    },
    ArbitraryArityScope {
        scope_id: String,
        subjects: Vec<EntityKey>,
    },
    DualProposal {
        scope_id: String,
        subjects: Vec<EntityKey>,
        kind: ProposalKind,
    },
}

impl LatentQuery {
    pub fn query_id(&self) -> String {
        match self {
            LatentQuery::ScalarLeaf { question_id, .. } => question_id.clone(),
            LatentQuery::SemanticDistribution { question_id, .. } => {
                format!("semdist:{question_id}")
            }
            LatentQuery::CashCompletion { scope_id, .. } => format!("cash:{scope_id}"),
            LatentQuery::CredalDistribution { scope_id, .. } => format!("credal:{scope_id}"),
            LatentQuery::ContinuationValue { policy_id, .. } => format!("cont:{policy_id}"),
            LatentQuery::FundedVoI { desk_move } => match desk_move {
                DeskMove::VenueAct { intent_id, .. } => format!("move:venue:{intent_id}"),
                DeskMove::AcquireSource { job_id, .. } => format!("move:acquire:{job_id}"),
                DeskMove::ReasonStep {
                    scope_id,
                    step_index,
                    ..
                } => format!("move:reason:{scope_id}:{step_index}"),
                DeskMove::VerifyWithExact { scope_id, .. } => format!("move:verify:{scope_id}"),
                DeskMove::TrainOrScaleModel {
                    target_model_id, ..
                } => format!("move:train:{target_model_id}"),
            },
            LatentQuery::ArbitraryArityScope { scope_id, .. } => format!("scope:{scope_id}"),
            LatentQuery::DualProposal { scope_id, .. } => format!("proposal:{scope_id}"),
        }
    }

    pub fn primary_subject(&self) -> Option<&EntityKey> {
        match self {
            LatentQuery::ScalarLeaf { subject, .. }
            | LatentQuery::SemanticDistribution { subject, .. }
            | LatentQuery::CredalDistribution { subject, .. }
            | LatentQuery::ContinuationValue { subject, .. } => Some(subject),
            LatentQuery::CashCompletion { subjects, .. }
            | LatentQuery::ArbitraryArityScope { subjects, .. }
            | LatentQuery::DualProposal { subjects, .. } => subjects.first(),
            LatentQuery::FundedVoI { desk_move } => match desk_move {
                DeskMove::VenueAct { subjects, .. }
                | DeskMove::AcquireSource { subjects, .. }
                | DeskMove::ReasonStep { subjects, .. }
                | DeskMove::VerifyWithExact { subjects, .. }
                | DeskMove::TrainOrScaleModel { subjects, .. } => subjects.first(),
            },
        }
    }
}

/// Polymorphic typed answer family `QU.Answer q` returned by `Z*` on arbitrary-precision `Q`.
#[derive(Clone, PartialEq, Eq)]
pub enum LatentAnswer {
    Scalar(AnswerValue),
    CashCorrespondence(CashCompletionCorrespondence),
    CredalProbability {
        point_p_yes: Q,
        outer_lo: Q,
        outer_hi: Q,
        kl_enclosure: Option<Box<CertifiedBinaryKlEnclosure>>,
    },
    Continuation {
        continuation_value: Q,
        capital_velocity: Q,
    },
    MoveValue(Q),
    JointScopeAssessment {
        scope_id: String,
        implied_fair_values: Vec<Q>,
        pairwise_coupling_mean: Q,
        estimated_surplus: Q,
    },
    Proposal(ExactCheckableProposal),
}

impl fmt::Debug for LatentAnswer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LatentAnswer::Scalar(v) => f.debug_tuple("Scalar").field(v).finish(),
            LatentAnswer::CashCorrespondence(c) => {
                f.debug_tuple("CashCorrespondence").field(c).finish()
            }
            LatentAnswer::CredalProbability {
                point_p_yes,
                outer_lo,
                outer_hi,
                kl_enclosure,
            } => f
                .debug_struct("CredalProbability")
                .field("point_p_yes", &q_to_ratio_string(point_p_yes))
                .field("outer_lo", &q_to_ratio_string(outer_lo))
                .field("outer_hi", &q_to_ratio_string(outer_hi))
                .field("kl_enclosure", kl_enclosure)
                .finish(),
            LatentAnswer::Continuation {
                continuation_value,
                capital_velocity,
            } => f
                .debug_struct("Continuation")
                .field("continuation_value", &q_to_ratio_string(continuation_value))
                .field("capital_velocity", &q_to_ratio_string(capital_velocity))
                .finish(),
            LatentAnswer::MoveValue(v) => f
                .debug_tuple("MoveValue")
                .field(&q_to_ratio_string(v))
                .finish(),
            LatentAnswer::JointScopeAssessment {
                scope_id,
                implied_fair_values,
                pairwise_coupling_mean,
                estimated_surplus,
            } => {
                let fv: Vec<String> = implied_fair_values.iter().map(q_to_ratio_string).collect();
                f.debug_struct("JointScopeAssessment")
                    .field("scope_id", scope_id)
                    .field("implied_fair_values", &fv)
                    .field(
                        "pairwise_coupling_mean",
                        &q_to_ratio_string(pairwise_coupling_mean),
                    )
                    .field("estimated_surplus", &q_to_ratio_string(estimated_surplus))
                    .finish()
            }
            LatentAnswer::Proposal(p) => f.debug_tuple("Proposal").field(p).finish(),
        }
    }
}

impl LatentAnswer {
    pub fn matches_query(&self, query: &LatentQuery) -> bool {
        match (query, self) {
            (LatentQuery::ScalarLeaf { answer_type, .. }, LatentAnswer::Scalar(val)) => {
                val.matches_type(answer_type)
            }
            (LatentQuery::SemanticDistribution { candidates, .. }, LatentAnswer::Scalar(val)) => {
                let labels: Vec<String> = candidates.iter().map(|c| c.label.clone()).collect();
                val.matches_type(&AnswerType::Distribution { labels })
            }
            (
                LatentQuery::CashCompletion { subjects, .. },
                LatentAnswer::CashCorrespondence(corr),
            ) => {
                corr.claim_ids.len() == subjects.len()
                    && corr
                        .claim_ids
                        .iter()
                        .zip(subjects.iter())
                        .all(|(cid, subj)| cid == &entity_qid(subj))
            }
            (LatentQuery::CredalDistribution { .. }, LatentAnswer::CredalProbability { .. })
            | (LatentQuery::ContinuationValue { .. }, LatentAnswer::Continuation { .. })
            | (LatentQuery::FundedVoI { .. }, LatentAnswer::MoveValue(_))
            | (
                LatentQuery::ArbitraryArityScope { .. },
                LatentAnswer::JointScopeAssessment { .. },
            )
            | (LatentQuery::DualProposal { .. }, LatentAnswer::Proposal(_)) => true,
            (
                LatentQuery::ScalarLeaf { .. } | LatentQuery::SemanticDistribution { .. },
                LatentAnswer::CashCorrespondence(_)
                | LatentAnswer::CredalProbability { .. }
                | LatentAnswer::Continuation { .. }
                | LatentAnswer::MoveValue(_)
                | LatentAnswer::JointScopeAssessment { .. }
                | LatentAnswer::Proposal(_),
            )
            | (
                LatentQuery::CashCompletion { .. },
                LatentAnswer::Scalar(_)
                | LatentAnswer::CredalProbability { .. }
                | LatentAnswer::Continuation { .. }
                | LatentAnswer::MoveValue(_)
                | LatentAnswer::JointScopeAssessment { .. }
                | LatentAnswer::Proposal(_),
            )
            | (
                LatentQuery::CredalDistribution { .. },
                LatentAnswer::Scalar(_)
                | LatentAnswer::CashCorrespondence(_)
                | LatentAnswer::Continuation { .. }
                | LatentAnswer::MoveValue(_)
                | LatentAnswer::JointScopeAssessment { .. }
                | LatentAnswer::Proposal(_),
            )
            | (
                LatentQuery::ContinuationValue { .. },
                LatentAnswer::Scalar(_)
                | LatentAnswer::CashCorrespondence(_)
                | LatentAnswer::CredalProbability { .. }
                | LatentAnswer::MoveValue(_)
                | LatentAnswer::JointScopeAssessment { .. }
                | LatentAnswer::Proposal(_),
            )
            | (
                LatentQuery::FundedVoI { .. },
                LatentAnswer::Scalar(_)
                | LatentAnswer::CashCorrespondence(_)
                | LatentAnswer::CredalProbability { .. }
                | LatentAnswer::Continuation { .. }
                | LatentAnswer::JointScopeAssessment { .. }
                | LatentAnswer::Proposal(_),
            )
            | (
                LatentQuery::ArbitraryArityScope { .. },
                LatentAnswer::Scalar(_)
                | LatentAnswer::CashCorrespondence(_)
                | LatentAnswer::CredalProbability { .. }
                | LatentAnswer::Continuation { .. }
                | LatentAnswer::MoveValue(_)
                | LatentAnswer::Proposal(_),
            )
            | (
                LatentQuery::DualProposal { .. },
                LatentAnswer::Scalar(_)
                | LatentAnswer::CashCorrespondence(_)
                | LatentAnswer::CredalProbability { .. }
                | LatentAnswer::Continuation { .. }
                | LatentAnswer::MoveValue(_)
                | LatentAnswer::JointScopeAssessment { .. },
            ) => false,
        }
    }
}

/// Checked exact enclosure constraining learned predictions on open queries.
#[derive(Clone, PartialEq, Eq)]
pub enum AnswerEnclosure {
    RationalInterval {
        lo: Q,
        hi: Q,
    },
    CashBounds {
        min_per_claim: Vec<Q>,
        max_per_claim: Vec<Q>,
    },
    UnboundedOpen,
}

impl fmt::Debug for AnswerEnclosure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AnswerEnclosure::RationalInterval { lo, hi } => f
                .debug_struct("RationalInterval")
                .field("lo", &q_to_ratio_string(lo))
                .field("hi", &q_to_ratio_string(hi))
                .finish(),
            AnswerEnclosure::CashBounds {
                min_per_claim,
                max_per_claim,
            } => {
                let mn: Vec<String> = min_per_claim.iter().map(q_to_ratio_string).collect();
                let mx: Vec<String> = max_per_claim.iter().map(q_to_ratio_string).collect();
                f.debug_struct("CashBounds")
                    .field("min_per_claim", &mn)
                    .field("max_per_claim", &mx)
                    .finish()
            }
            AnswerEnclosure::UnboundedOpen => f.write_str("UnboundedOpen"),
        }
    }
}

impl AnswerEnclosure {
    pub fn contains(&self, ans: &LatentAnswer) -> bool {
        match (self, ans) {
            (AnswerEnclosure::UnboundedOpen, _) => true,
            (
                AnswerEnclosure::RationalInterval { lo, hi },
                LatentAnswer::Scalar(AnswerValue::GradedRational { value: v, .. }),
            ) => q_ge(v, lo) && q_le(v, hi),
            (
                AnswerEnclosure::RationalInterval { lo, hi },
                LatentAnswer::CredalProbability {
                    point_p_yes,
                    outer_lo,
                    outer_hi,
                    ..
                },
            ) => {
                q_ge(outer_lo, lo)
                    && q_le(outer_hi, hi)
                    && q_ge(point_p_yes, lo)
                    && q_le(point_p_yes, hi)
            }
            (
                AnswerEnclosure::RationalInterval { lo, hi },
                LatentAnswer::Continuation {
                    continuation_value, ..
                },
            ) => q_ge(continuation_value, lo) && q_le(continuation_value, hi),
            (AnswerEnclosure::RationalInterval { lo, hi }, LatentAnswer::MoveValue(v)) => {
                q_ge(v, lo) && q_le(v, hi)
            }
            (
                AnswerEnclosure::CashBounds {
                    min_per_claim,
                    max_per_claim,
                },
                LatentAnswer::CashCorrespondence(corr),
            ) => {
                if corr.claim_ids.len() != min_per_claim.len()
                    || corr.claim_ids.len() != max_per_claim.len()
                {
                    return false;
                }
                corr.admissible_completions.iter().all(|w| {
                    w.payout_vector
                        .iter()
                        .enumerate()
                        .all(|(i, y)| q_ge(y, &min_per_claim[i]) && q_le(y, &max_per_claim[i]))
                })
            }
            (
                AnswerEnclosure::RationalInterval { .. },
                LatentAnswer::Scalar(
                    AnswerValue::Boolean(_)
                    | AnswerValue::Instant(_)
                    | AnswerValue::Symbol { .. }
                    | AnswerValue::CashCompletionVector(_)
                    | AnswerValue::Distribution(_),
                )
                | LatentAnswer::CashCorrespondence(_)
                | LatentAnswer::JointScopeAssessment { .. }
                | LatentAnswer::Proposal(_),
            )
            | (
                AnswerEnclosure::CashBounds { .. },
                LatentAnswer::Scalar(_)
                | LatentAnswer::CredalProbability { .. }
                | LatentAnswer::Continuation { .. }
                | LatentAnswer::MoveValue(_)
                | LatentAnswer::JointScopeAssessment { .. }
                | LatentAnswer::Proposal(_),
            ) => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GovernedAnswer<A> {
    Exact(A),
    WithinEnclosure(A),
    RejectedOutsideEnclosure { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadResult<A> {
    pub raw_learned: A,
    pub governed: GovernedAnswer<A>,
}

/// **LCF-sealed** checker-bound exact answer minted strictly from authenticated [`Dataset`]
/// `AnswerSupport::Established`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedExactAnswer {
    query_id: String,
    permitted_step: u64,
    projection_digest: Digest,
    answer: LatentAnswer,
    source_digest: Digest,
}

impl CheckedExactAnswer {
    pub fn from_established_assessment(
        dataset: &Dataset,
        posing_id: PosingId,
        evaluation_cut: Cut,
        query: &LatentQuery,
        permitted_step: u64,
        projection_digest: Digest,
    ) -> Result<Self, LatentError> {
        dataset.assert_authenticated_cut(evaluation_cut)?;
        let Some(assessment) = dataset.assessment_at(posing_id, evaluation_cut.next) else {
            return Err(LatentError::QueryError {
                detail: format!(
                    "no authenticated Assessment for posing {} at cut {}",
                    posing_id.0, evaluation_cut.next.0
                ),
            });
        };
        let AnswerSupport::Established { ref value, .. } = assessment.support else {
            return Err(LatentError::QueryError {
                detail: format!(
                    "Assessment for posing {} at cut {} is not Established",
                    posing_id.0, evaluation_cut.next.0
                ),
            });
        };
        let answer = LatentAnswer::Scalar(value.clone());
        if !answer.matches_query(query) {
            return Err(LatentError::QueryError {
                detail: format!(
                    "established Assessment value {:?} does not match query `{}` answer family",
                    value,
                    query.query_id()
                ),
            });
        }
        Ok(CheckedExactAnswer {
            query_id: query.query_id(),
            permitted_step,
            projection_digest,
            answer,
            source_digest: evaluation_cut.digest,
        })
    }

    pub fn query_id(&self) -> &str {
        &self.query_id
    }

    pub fn permitted_step(&self) -> u64 {
        self.permitted_step
    }

    pub fn projection_digest(&self) -> Digest {
        self.projection_digest
    }

    pub fn answer(&self) -> &LatentAnswer {
        &self.answer
    }

    pub fn source_digest(&self) -> Digest {
        self.source_digest
    }
}

/// **LCF-sealed** checker-bound enclosure bound to `(permitted_step, projection_digest)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedAnswerEnclosure {
    enclosure: AnswerEnclosure,
    permitted_step: u64,
    projection_digest: Digest,
    source_digest: Digest,
}

impl CheckedAnswerEnclosure {
    pub fn unbounded_open(permitted_step: u64, projection_digest: Digest) -> Self {
        CheckedAnswerEnclosure {
            enclosure: AnswerEnclosure::UnboundedOpen,
            permitted_step,
            projection_digest,
            source_digest: projection_digest,
        }
    }

    pub fn from_dataset_assessment(
        dataset: &Dataset,
        posing_id: PosingId,
        evaluation_cut: Cut,
        permitted_step: u64,
        projection_digest: Digest,
    ) -> Result<Self, LatentError> {
        dataset.assert_authenticated_cut(evaluation_cut)?;
        let Some(assessment) = dataset.assessment_at(posing_id, evaluation_cut.next) else {
            return Err(LatentError::QueryError {
                detail: format!(
                    "no authenticated Assessment for posing {} at cut {}",
                    posing_id.0, evaluation_cut.next.0
                ),
            });
        };
        let enclosure = match &assessment.support {
            AnswerSupport::Enclosure {
                lower: Some(lo),
                upper: Some(hi),
                ..
            } => {
                if q_gt(lo, hi) {
                    return Err(LatentError::QueryError {
                        detail: format!(
                            "inverted dataset enclosure [{}, {}]",
                            q_to_ratio_string(lo),
                            q_to_ratio_string(hi)
                        ),
                    });
                }
                AnswerEnclosure::RationalInterval {
                    lo: lo.clone(),
                    hi: hi.clone(),
                }
            }
            AnswerSupport::Established {
                value: AnswerValue::GradedRational { value, .. },
                ..
            } => AnswerEnclosure::RationalInterval {
                lo: value.clone(),
                hi: value.clone(),
            },
            AnswerSupport::Enclosure { .. }
            | AnswerSupport::Established { .. }
            | AnswerSupport::Conflict { .. } => AnswerEnclosure::UnboundedOpen,
        };
        Ok(CheckedAnswerEnclosure {
            enclosure,
            permitted_step,
            projection_digest,
            source_digest: evaluation_cut.digest,
        })
    }

    pub fn from_checked_correspondence(
        correspondence: &CashCompletionCorrespondence,
        payloads: &PayloadStore,
        bindings: &SourceBindingMap,
        closure: &ClosureResult,
        permitted_step: u64,
        projection_digest: Digest,
    ) -> Result<Self, LatentError> {
        let zeros = vec![Q::zero(); correspondence.claim_ids.len()];
        let _ = correspondence.evaluate_checked_provenance_bracket(
            &zeros,
            &Q::zero(),
            payloads,
            bindings,
            closure,
        )?;
        let n = correspondence.claim_ids.len();
        let mut mins = correspondence.admissible_completions[0]
            .payout_vector
            .clone();
        let mut maxs = mins.clone();
        for w in &correspondence.admissible_completions[1..] {
            for i in 0..n {
                mins[i] = mins[i].min(&w.payout_vector[i]);
                maxs[i] = maxs[i].max(&w.payout_vector[i]);
            }
        }
        Ok(CheckedAnswerEnclosure {
            enclosure: AnswerEnclosure::CashBounds {
                min_per_claim: mins,
                max_per_claim: maxs,
            },
            permitted_step,
            projection_digest,
            source_digest: bindings.state_digest(),
        })
    }

    pub fn enclosure(&self) -> &AnswerEnclosure {
        &self.enclosure
    }

    pub fn permitted_step(&self) -> u64 {
        self.permitted_step
    }

    pub fn projection_digest(&self) -> Digest {
        self.projection_digest
    }

    pub fn source_digest(&self) -> Digest {
        self.source_digest
    }
}

pub fn govern_answer(
    enclosure: &CheckedAnswerEnclosure,
    exact_opt: Option<CheckedExactAnswer>,
    raw_learned: LatentAnswer,
) -> ReadResult<LatentAnswer> {
    let governed = match exact_opt {
        Some(exact_val) => GovernedAnswer::Exact(exact_val.answer),
        None => {
            if enclosure.enclosure.contains(&raw_learned) {
                GovernedAnswer::WithinEnclosure(raw_learned.clone())
            } else {
                GovernedAnswer::RejectedOutsideEnclosure {
                    reason: "raw learned answer fell outside checked exact enclosure".to_owned(),
                }
            }
        }
    };
    ReadResult {
        raw_learned,
        governed,
    }
}

/// Action- and exogenous-branch-conditioned successor latent distribution `P_phi(z_t, a_t, u_t, delta)`.
#[derive(Clone, PartialEq)]
pub struct PredictedLatentDist {
    pub subject: EntityKey,
    pub horizon_secs: f32,
    pub mean_latent: Vec<f32>,
    pub variance: Vec<f32>,
    pub predicted_p_yes: Q,
}

impl fmt::Debug for PredictedLatentDist {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PredictedLatentDist")
            .field("subject", &self.subject)
            .field("horizon_secs", &self.horizon_secs)
            .field("predicted_p_yes", &q_to_ratio_string(&self.predicted_p_yes))
            .finish()
    }
}
