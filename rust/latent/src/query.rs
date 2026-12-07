//! Open polymorphic `QueryUniverse`, checked-enclosure `GovernedAnswer`, 3-way `CheckerVerdict`,
//! 3-direction `DiscoveryTrigger`, 4-kind `ProposalKind`, and unified meta-agency `DeskMove`
//! (`lean/SemArb/Realization/Latent.lean` §§1, 3, 6).

use dataset::objects::{AnswerType, AnswerValue, OpenPremise, SubjectId};
use dataset::rat::ExactRat;
use dataset::scoring::{CertifiedBinaryKlEnclosure, LikelihoodKlBallCertificate};
use reading::compose::CashCompletionCorrespondence;
use reading::passage::{Passage, WriterScopedSourceId};
use tape::record::Digest;

/// Every admissible move competing under one long-run bankroll-growth objective in `Z*`
/// (`Latent.lean:183`, `NORTH_STAR_AND_REALITY.md` §2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeskMove {
    /// Venue/account execution intent (orders, cancels, transfers, collateral moves).
    VenueAct {
        intent_id: String,
        subjects: Vec<SubjectId>,
        estimated_cost_usd: ExactRat,
    },
    /// Acquire missing governing text, authoritative settlement read-back, or market stream.
    AcquireSource {
        job_id: String,
        premise: OpenPremise,
        estimated_cost_usd: ExactRat,
    },
    /// Execute one additional test-time recurrent CEGIS reasoning step on a scope.
    ReasonStep {
        scope_id: String,
        step_index: u64,
        latency_decay_usd: ExactRat,
    },
    /// Submit a typed proposal to `exact` for machine-checked verification.
    VerifyWithExact {
        scope_id: String,
        proposal_kind: ProposalKind,
        compute_cost_usd: ExactRat,
    },
    /// Train, adapt, or scale model weights / compute capacity on earned capital.
    TrainOrScaleModel {
        target_model_id: String,
        cost_asset: String,
        cost_usd: ExactRat,
    },
}

/// The three live discovery directions in `Z*` (`Latent.lean:197`, `NORTH_STAR_AND_REALITY.md` §2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiscoveryTrigger {
    /// Minute-one reach from a newly listed contract to every governing text and related claim.
    NewListing {
        listing: SubjectId,
        governing_source: WriterScopedSourceId,
        terms: Vec<Passage>,
    },
    /// Impact propagation from an arriving source, amendment, ruling, or filing to every exposure.
    SourceArrival { version: WriterScopedSourceId },
    /// Arbitrary-arity multi-claim configuration discovery across venues and asset classes.
    JointUniverse { focus: Vec<SubjectId> },
}

/// Every exact-checkable primal or dual object `Z*` proposes (`Latent.lean:205`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProposalKind {
    PrimalAndDual,
    AdversarialMixture,
    FundingInvariant,
    Custom(String),
}

/// Positive MECE 3-way verdict returned by `exact` (`Latent.lean:535`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckerVerdict {
    /// Claim proved and certified on `(view, constraints)`.
    Established {
        certificate_digest: Digest,
        verified_lower_bound: ExactRat,
        verified_upper_bound: ExactRat,
    },
    /// Admissible counterexample history violates the proposed claim — feeds directly back into
    /// `RecurrentReasoner` (test-time CEGIS) and off-path co-training supervision!
    Refuted {
        witness_id: String,
        violated_claim: String,
        witness_payout_vector: Vec<ExactRat>,
        witness_digest: Digest,
    },
    /// Submission failed to check; establishes NOTHING about the claim and names concrete jobs.
    Rejected {
        reason: String,
        open_jobs: Vec<OpenPremise>,
    },
}

/// Exact-checkable proposal extracted from `RecurrentReasoner` (`Latent.lean:226`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExactCheckableProposal {
    pub proposal_id: String,
    pub scope_id: String,
    pub kind: ProposalKind,
    pub claim_ids: Vec<String>,
    /// Proposed portfolio weights (for `PrimalAndDual`) or world mixture weights (for `AdversarialMixture`).
    pub weights: Vec<ExactRat>,
    /// Candidate adversarial world completions (when proposing an upper-bound witness or clash).
    pub candidate_world_payouts: Vec<(String, Vec<ExactRat>)>,
    /// Predicted certified surplus or invariant margin (for exact verification — NEVER trusted unverified!).
    pub proposed_margin: ExactRat,
    pub supporting_hypothesis_ids: Vec<String>,
}

/// Discovered economic scope returned by 3-direction `discover` (`Latent.lean:276`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveredScope {
    pub scope_id: String,
    pub subjects: Vec<SubjectId>,
    pub governing_sources: Vec<WriterScopedSourceId>,
    /// Continuous semantic/economic coupling score converted to exact rational (`[0, 1]`).
    pub coupling_score: ExactRat,
    /// Estimated mispricing / continuation-value priority across the scope.
    pub estimated_opportunity: ExactRat,
    pub trigger_kind: String,
}

/// Open polymorphic query universe of `Z*` (`Latent.lean:69–98`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum LatentQuery {
    /// Embedded `ScalarLeafUniverse` (`Boolean | GradedRational | Instant | Symbol`).
    ScalarLeaf {
        question_id: String,
        subject: SubjectId,
        answer_type: AnswerType,
    },
    /// Graded set-valued cash-completion correspondence `C : Omega => Q^n`.
    CashCompletion {
        scope_id: String,
        subjects: Vec<SubjectId>,
    },
    /// Scoped credal probability distribution with optional certified KL-ball outer enclosure.
    CredalDistribution {
        scope_id: String,
        subject: SubjectId,
        kl_certificate: Option<LikelihoodKlBallCertificate>,
    },
    /// Continuation value and capital velocity under an admissible policy feature vector.
    ContinuationValue {
        policy_id: String,
        subject: SubjectId,
        policy_features_millis: Vec<i64>,
    },
    /// Funded value of information / move value for any [`DeskMove`].
    FundedVoI { desk_move: DeskMove },
    /// Arbitrary-arity multi-claim joint mispricing and coupling query.
    ArbitraryArityScope {
        scope_id: String,
        subjects: Vec<SubjectId>,
    },
    /// Exact-checkable primal, dual, adversarial, or funding-invariant proposal request.
    DualProposal {
        scope_id: String,
        subjects: Vec<SubjectId>,
        kind: ProposalKind,
    },
}

impl LatentQuery {
    pub fn query_id(&self) -> String {
        match self {
            LatentQuery::ScalarLeaf { question_id, .. } => question_id.clone(),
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

    pub fn primary_subject(&self) -> Option<&SubjectId> {
        match self {
            LatentQuery::ScalarLeaf { subject, .. }
            | LatentQuery::CredalDistribution { subject, .. }
            | LatentQuery::ContinuationValue { subject, .. } => Some(subject),
            LatentQuery::CashCompletion { subjects, .. }
            | LatentQuery::ArbitraryArityScope { subjects, .. }
            | LatentQuery::DualProposal { subjects, .. } => subjects.first(),
            LatentQuery::FundedVoI { desk_move } => match desk_move {
                DeskMove::VenueAct { subjects, .. } => subjects.first(),
                DeskMove::AcquireSource { .. }
                | DeskMove::ReasonStep { .. }
                | DeskMove::VerifyWithExact { .. }
                | DeskMove::TrainOrScaleModel { .. } => None,
            },
        }
    }
}

/// Polymorphic typed answer family `QU.Answer q` returned by `Z*` (`Latent.lean:71`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LatentAnswer {
    Scalar(AnswerValue),
    CashCorrespondence(CashCompletionCorrespondence),
    CredalProbability {
        point_p_yes: ExactRat,
        /// Certified outer interval `[lo, hi]` widened by KL-ball certificate and/or clock uncertainty.
        outer_lo: ExactRat,
        outer_hi: ExactRat,
        kl_enclosure: Option<CertifiedBinaryKlEnclosure>,
    },
    Continuation {
        continuation_value: ExactRat,
        capital_velocity: ExactRat,
    },
    MoveValue(ExactRat),
    JointScopeAssessment {
        scope_id: String,
        implied_fair_values: Vec<ExactRat>,
        pairwise_coupling_mean: ExactRat,
        estimated_surplus: ExactRat,
    },
    Proposal(ExactCheckableProposal),
}

impl LatentAnswer {
    /// Positive type check matching `self` against the authored [`LatentQuery`]'s answer family
    /// (`sierra-centre-4170bd1.md` §3: prevents a Boolean from overriding a CredalDistribution!).
    pub fn matches_query(&self, query: &LatentQuery) -> bool {
        match (query, self) {
            (LatentQuery::ScalarLeaf { answer_type, .. }, LatentAnswer::Scalar(val)) => {
                val.matches_type(answer_type)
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
                        .all(|(cid, subj)| cid == &subj.key)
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
                LatentQuery::ScalarLeaf { .. },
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

/// Checked exact enclosure constraining learned predictions on open queries (`Latent.lean:502`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AnswerEnclosure {
    /// Open probability / scalar rational interval `[lo, hi]` established by `exact`.
    RationalInterval { lo: ExactRat, hi: ExactRat },
    /// Exact correspondence `C : Omega => Q^n` constraining every claim's payout range.
    CashBounds {
        min_per_claim: Vec<ExactRat>,
        max_per_claim: Vec<ExactRat>,
    },
    /// Unconstrained open scope (explicitly attested when `exact` imposes no tighter bound yet).
    UnboundedOpen,
}

impl AnswerEnclosure {
    /// Exact decidable membership predicate `enclosure a` (`Latent.lean:510`, `sierra-centre-4170bd1.md` §3):
    /// for credal probability answers, requires the **FULL credal support** `[outer_lo, outer_hi]`
    /// to lie inside `[lo, hi]`, NOT just the point prediction!
    pub fn contains(&self, ans: &LatentAnswer) -> bool {
        match (self, ans) {
            (AnswerEnclosure::UnboundedOpen, _) => true,
            (
                AnswerEnclosure::RationalInterval { lo, hi },
                LatentAnswer::Scalar(AnswerValue::GradedRational { value: v, .. }),
            ) => v >= lo && v <= hi,
            (
                AnswerEnclosure::RationalInterval { lo, hi },
                LatentAnswer::CredalProbability {
                    point_p_yes,
                    outer_lo,
                    outer_hi,
                    ..
                },
            ) => outer_lo >= lo && outer_hi <= hi && point_p_yes >= lo && point_p_yes <= hi,
            (
                AnswerEnclosure::RationalInterval { lo, hi },
                LatentAnswer::Continuation {
                    continuation_value, ..
                },
            ) => continuation_value >= lo && continuation_value <= hi,
            (AnswerEnclosure::RationalInterval { lo, hi }, LatentAnswer::MoveValue(v)) => {
                v >= lo && v <= hi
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
                        .all(|(i, y)| y >= &min_per_claim[i] && y <= &max_per_claim[i])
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

/// Checked-enclosure governed answer (`Latent.lean:502` `GovernedAnswer`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GovernedAnswer<A> {
    Exact(A),
    WithinEnclosure(A),
    RejectedOutsideEnclosure { reason: String },
}

/// Combined non-disturbing readout preserving `raw_learned` BEFORE exact override (for honest Eq.
/// 2 scoring!) alongside the governed decision output (`sierra-centre-3a26ad9c.md` §2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadResult<A> {
    pub raw_learned: A,
    pub governed: GovernedAnswer<A>,
}

/// Realizes `Latent.lean:510` `governingAnswer`: exact governs unconditionally when established;
/// on an open query, `learned` is admitted iff `enclosure.contains(&learned)`.
pub fn govern_answer(
    enclosure: &AnswerEnclosure,
    exact_opt: Option<LatentAnswer>,
    raw_learned: LatentAnswer,
) -> ReadResult<LatentAnswer> {
    let governed = match exact_opt {
        Some(exact_val) => GovernedAnswer::Exact(exact_val),
        None => {
            if enclosure.contains(&raw_learned) {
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
#[derive(Debug, Clone, PartialEq)]
pub struct PredictedLatentDist {
    pub subject: SubjectId,
    pub horizon_secs: f32,
    pub mean_latent: Vec<f32>,
    pub variance: Vec<f32>,
    pub predicted_p_yes: ExactRat,
}
