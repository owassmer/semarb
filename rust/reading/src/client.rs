//! Well-posed typed question generation, desk-recorded decision-model transport, and
//! prefix-authenticated `JudgmentPublication` (`lean/SemArb/World/Judgment.lean`,
//! `reviews/sierra-centre-3a26ad9c.md` §§2, 4 & Release).
//!
//! Enforces:
//! - Questions are indexed by their typed answer family `A` and enforce positive conservative
//!   framing (`WellPosed` / `FramingConservative`, rejecting counterfactual leading assumptions).
//! - Decision-model calls (`bison-1` / `groundhog-1`) cross [`DecisionModelTransport`], carrying
//!   recorded authorization, request/reply digests, deployment ID, and exact rational probability
//!   grids — preserving exact ties as multi-alternative [`TextDisposition::NotSettledByText`]
//!   rather than breaking ties arbitrarily to option 0!
//! - [`JudgmentPublication`] authenticates `input_cut` as an actual prefix of `availability_cut`
//!   against the folded [`Dataset`] cut chain (NOT ordinal comparison alone!).

use std::marker::PhantomData;

use dataset::clock::Instant;
use dataset::objects::{Dataset, SubjectId};
use dataset::rat::ExactRat;
use sha2::{Digest as _, Sha256};
use tape::record::{Cut, Digest};

use crate::compose::{LeafJudgment, TextDisposition};
use crate::passage::Passage;
use crate::ReadingError;

/// Positive structural witness certifying that a question's framing is conservative on `Γ(view, cs)`
/// (`World/Judgment.lean` `FramingConservative` / `S1.IsConservative`: every admissible history
/// satisfies the framing, with zero heuristic string blacklists!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FramingConservativity {
    /// Framing is generated directly from an ontology projection whose disposition space is
    /// positively MECE over `Γ(view, cs)`, bound by its schema/witness digest.
    OntologyGrounded {
        ontology_projection_id: String,
        witness_digest: Digest,
    },
    /// Framing has not been certified conservative (e.g. contains ungrounded assumptions or
    /// counterfactual narrowings): refused from constructing a [`WellPosedQuestion`].
    Unverified { reason: String },
}

/// Typed question generated from the ontology in writer-scoped identities (`World/Judgment.lean`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WellPosedQuestion<A> {
    pub question_id: String,
    pub subjects: Vec<SubjectId>,
    pub source_context: Vec<Passage>,
    pub projection: String,
    pub prompt_text: String,
    pub conservativity: FramingConservativity,
    pub valid_time_target: Option<Instant>,
    pub permitted_step: u64,
    pub conditioning: Vec<String>,
    _answer_type: PhantomData<A>,
}

impl<A> WellPosedQuestion<A> {
    /// Construct a positively certified conservative, non-empty-context typed question.
    ///
    /// Refuses empty `subjects`, empty `source_context`, or unverified framing
    /// (`FramingConservativity::Unverified`).
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        question_id: impl Into<String>,
        subjects: Vec<SubjectId>,
        source_context: Vec<Passage>,
        projection: impl Into<String>,
        prompt_text: impl Into<String>,
        conservativity: FramingConservativity,
        valid_time_target: Option<Instant>,
        permitted_step: u64,
        conditioning: Vec<String>,
    ) -> Result<Self, ReadingError> {
        if subjects.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "WellPosedQuestion requires at least one writer-scoped subject".to_owned(),
            });
        }
        if source_context.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "WellPosedQuestion requires non-empty cited source_context".to_owned(),
            });
        }
        match &conservativity {
            FramingConservativity::OntologyGrounded {
                ontology_projection_id,
                ..
            } => {
                if ontology_projection_id.is_empty() {
                    return Err(ReadingError::NonConservativeFraming {
                        detail: "ontology_projection_id cannot be empty".to_owned(),
                    });
                }
            }
            FramingConservativity::Unverified { reason } => {
                return Err(ReadingError::NonConservativeFraming {
                    detail: format!("framing lacks conservativity witness: {reason}"),
                });
            }
        }
        Ok(WellPosedQuestion {
            question_id: question_id.into(),
            subjects,
            source_context,
            projection: projection.into(),
            prompt_text: prompt_text.into(),
            conservativity,
            valid_time_target,
            permitted_step,
            conditioning,
            _answer_type: PhantomData,
        })
    }

    /// Canonical SHA-256 over the question's COMPLETE typed identity, passages (including
    /// writer-scoped source binding identity!), projection, prompt, valid-time target, and
    /// conditioning (`sierra-centre-c1ddd7d.md` §2).
    pub fn question_digest(&self) -> Digest {
        let mut h = Sha256::new();
        hash_str(&mut h, &self.question_id);
        hash_str(&mut h, &self.projection);
        hash_str(&mut h, &self.prompt_text);
        h.update(self.permitted_step.to_le_bytes());
        match &self.valid_time_target {
            Some(inst) => {
                h.update([1u8]);
                h.update(inst.value_ns.to_le_bytes());
                let p_tag = match inst.precision {
                    dataset::clock::TimePrecision::Seconds => 0u8,
                    dataset::clock::TimePrecision::Milliseconds => 1u8,
                    dataset::clock::TimePrecision::Microseconds => 2u8,
                    dataset::clock::TimePrecision::Nanoseconds => 3u8,
                };
                h.update([p_tag]);
            }
            None => h.update([0u8]),
        }
        let cond_len = u64::try_from(self.conditioning.len()).expect("len fits u64");
        h.update(cond_len.to_le_bytes());
        for c in &self.conditioning {
            hash_str(&mut h, c);
        }
        for s in &self.subjects {
            hash_str(&mut h, &s.namespace);
            hash_str(&mut h, &s.key);
        }
        for p in &self.source_context {
            hash_str(&mut h, &p.binding_id.authority);
            hash_str(&mut h, &p.binding_id.source_key);
            hash_str(&mut h, &p.binding_id.version_id);
            h.update(p.payload_digest.0);
            h.update(p.start_byte.to_le_bytes());
            h.update(p.end_byte.to_le_bytes());
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&h.finalize());
        Digest(out)
    }
}

/// Recorded desk request envelope sent across [`DecisionModelTransport`] (mirrors the desk's
/// recorded authorization & handoff contract).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedModelRequest {
    pub authorization_digest: Digest,
    pub model_id: String,
    pub question_digest: Digest,
    pub prompt_text: String,
    pub candidate_labels: Vec<String>,
}

impl RecordedModelRequest {
    /// Canonical SHA-256 committing to authorization, model, question identity, prompt, and the
    /// exact ordered candidate labels (`sierra-centre-c1ddd7d.md` §2).
    pub fn canonical_digest(&self) -> Digest {
        let mut h = Sha256::new();
        h.update(self.authorization_digest.0);
        hash_str(&mut h, &self.model_id);
        h.update(self.question_digest.0);
        hash_str(&mut h, &self.prompt_text);
        let n = u64::try_from(self.candidate_labels.len()).expect("len fits u64");
        h.update(n.to_le_bytes());
        for lbl in &self.candidate_labels {
            hash_str(&mut h, lbl);
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&h.finalize());
        Digest(out)
    }
}

/// Recorded reply returned by [`DecisionModelTransport`] after tape-recorded receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedModelReply {
    pub deployment_id: String,
    pub model_version: String,
    pub request_digest: Digest,
    pub reply_digest: Digest,
    /// Exact rational probability grid aligned 1:1 with `candidate_labels` (sum == 1).
    pub probability_grid: Vec<ExactRat>,
    /// Optional abstention / not-settled mass directly reported by a trained-abstention model (e.g. bison-1).
    pub abstention_mass: ExactRat,
}

/// Abstract desk-recorded transport for hosted decision models (`bison-1` / `groundhog-1`),
/// realized over `wire::http1` + `tape::receipt` in `desk` and exact replay fixtures in tests.
pub trait DecisionModelTransport {
    fn invoke(&self, request: &RecordedModelRequest) -> Result<RecordedModelReply, ReadingError>;
}

/// Convert a [`RecordedModelReply`] into a normalized [`LeafJudgment<String>`] while strictly
/// binding the reply to the authored [`WellPosedQuestion`] and [`RecordedModelRequest`], and
/// keeping equal-probability rival settled alternatives DISTINCT from affirmative textual
/// indeterminacy (`sierra-centre-c1ddd7d.md` §2)!
///
/// - Refuses any reply whose `request_digest` does not match `request.canonical_digest()` or
///   whose `request.question_digest` does not match `question.question_digest()`;
/// - Preserves EVERY positive-probability settled label intact in `outcomes` (so an exact tie like
///   `3/8` vs `3/8` over two rival settled meanings remains a genuine distribution over those two
///   settled dispositions rather than collapsing to option 0 OR fabricating affirmative textual
///   indeterminacy!);
/// - Emits `TextDisposition::NotSettledByText` strictly for the model's explicit `abstention_mass`.
pub fn leaf_judgment_from_reply(
    question: &WellPosedQuestion<String>,
    request: &RecordedModelRequest,
    reply: &RecordedModelReply,
    lineage_classes: Vec<String>,
) -> Result<LeafJudgment<String>, ReadingError> {
    let expected_q = question.question_digest();
    if request.question_digest != expected_q {
        return Err(ReadingError::Transport {
            detail: format!(
                "request.question_digest {} != authored question digest {expected_q}",
                request.question_digest
            ),
        });
    }
    let expected_req = request.canonical_digest();
    if reply.request_digest != expected_req {
        return Err(ReadingError::Transport {
            detail: format!(
                "reply.request_digest {} != authorized request digest {expected_req}",
                reply.request_digest
            ),
        });
    }
    let candidate_labels = &request.candidate_labels;
    if candidate_labels.is_empty() || candidate_labels.len() != reply.probability_grid.len() {
        return Err(ReadingError::Transport {
            detail: format!(
                "candidate_labels len {} != probability_grid len {}",
                candidate_labels.len(),
                reply.probability_grid.len()
            ),
        });
    }
    if reply.abstention_mass < ExactRat::ZERO || reply.abstention_mass > ExactRat::ONE {
        return Err(ReadingError::InvalidProbability {
            detail: format!("abstention_mass {} outside [0, 1]", reply.abstention_mass),
        });
    }

    let mut grid_sum = ExactRat::ZERO;
    for &p in &reply.probability_grid {
        if p < ExactRat::ZERO || p > ExactRat::ONE {
            return Err(ReadingError::InvalidProbability {
                detail: format!("grid entry {p} outside [0, 1]"),
            });
        }
        grid_sum = grid_sum.checked_add(p)?;
    }
    let grand_total = grid_sum.checked_add(reply.abstention_mass)?;
    if grand_total != ExactRat::ONE {
        return Err(ReadingError::InvalidProbability {
            detail: format!(
                "probability_grid ({grid_sum}) + abstention_mass ({}) = {grand_total}, expected 1",
                reply.abstention_mass
            ),
        });
    }

    // Keep the full reported distribution intact over every positive settled label — never pick
    // option 0 on a tie AND never conflate rival settled meanings with affirmative textual
    // indeterminacy (`NotSettledByText` comes strictly from explicit trained `abstention_mass`)!
    let mut outcomes: Vec<(TextDisposition<String>, ExactRat)> = Vec::new();
    for (idx, &p) in reply.probability_grid.iter().enumerate() {
        if p > ExactRat::ZERO {
            outcomes.push((TextDisposition::Settled(candidate_labels[idx].clone()), p));
        }
    }

    if reply.abstention_mass > ExactRat::ZERO {
        outcomes.push((
            TextDisposition::not_settled(candidate_labels.to_vec())?,
            reply.abstention_mass,
        ));
    }

    LeafJudgment::new(
        question.question_id.clone(),
        outcomes,
        question.source_context.clone(),
        reply.deployment_id.clone(),
        reply.model_version.clone(),
        lineage_classes,
    )
}

/// Prefix-authenticated publication of a System One judgment (`World/Judgment.lean`
/// `JudgmentPublication`, hardened per `reviews/sierra-centre-3a26ad9c.md` §2 to authenticate
/// `input_cut` and `availability_cut` on the same tape prefix chain rather than comparing ordinals!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JudgmentPublication {
    pub judgment_id: String,
    pub question_digest: Digest,
    pub answer_digest: Digest,
    pub determining_inputs: Vec<Digest>,
    pub input_cut: Cut,
    pub availability_cut: Cut,
    pub source_classes: Vec<String>,
}

impl JudgmentPublication {
    /// Construct and verify a `JudgmentPublication` strictly against `dataset`'s authenticated
    /// cut chain (`input_cut` and `availability_cut` MUST both authenticate on `dataset` AND
    /// satisfy `input_cut.next <= availability_cut.next`!).
    #[allow(clippy::too_many_arguments)]
    pub fn authenticated(
        dataset: &Dataset,
        judgment_id: impl Into<String>,
        question_digest: Digest,
        answer_digest: Digest,
        determining_inputs: Vec<Digest>,
        input_cut: Cut,
        availability_cut: Cut,
        source_classes: Vec<String>,
    ) -> Result<Self, ReadingError> {
        dataset.assert_authenticated_cut(input_cut).map_err(|e| {
            ReadingError::CausalPrefixViolation {
                detail: format!("unauthenticated input_cut: {e}"),
            }
        })?;
        dataset
            .assert_authenticated_cut(availability_cut)
            .map_err(|e| ReadingError::CausalPrefixViolation {
                detail: format!("unauthenticated availability_cut: {e}"),
            })?;
        if availability_cut.next < input_cut.next {
            return Err(ReadingError::CausalPrefixViolation {
                detail: format!(
                    "availability_cut {} precedes question input_cut {}",
                    availability_cut.next.0, input_cut.next.0
                ),
            });
        }
        Ok(JudgmentPublication {
            judgment_id: judgment_id.into(),
            question_digest,
            answer_digest,
            determining_inputs,
            input_cut,
            availability_cut,
            source_classes,
        })
    }
}

fn hash_str(h: &mut Sha256, s: &str) {
    let len = u64::try_from(s.len()).expect("len fits u64");
    h.update(len.to_le_bytes());
    h.update(s.as_bytes());
}
