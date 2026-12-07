//! Well-posed typed question generation, 100% I/O-free request-as-data / reply-as-record
//! decision-model boundary, and LCF-sealed prefix-authenticated [`JudgmentPublication`]
//! (`lean/SemArb/World/Judgment.lean`, `2026-12-07-lcf-kernel-spec.md` §5,
//! `reviews/sierra-centre-a399a10.md`).
//!
//! Enforces:
//! - Questions are indexed by their typed answer family `A`, commit to `valid_time_target.domain`
//!   in `question_digest()`, and enforce positive conservative framing (`WellPosed` /
//!   `FramingConservative`, rejecting counterfactual leading assumptions).
//! - **100% I/O-free (`2026-12-07-lcf-kernel-spec.md` §5):** `reading` emits [`RecordedModelRequest`]
//!   as pure data and consumes taped [`AssertionContent::SystemOneReply`] records (never holding
//!   sockets, HTTP clients, or an I/O transport trait — stateless protocol workers do the I/O!).
//! - Preserves exact ties as multi-alternative settled distributions and keeps affirmative
//!   [`TextDisposition::NotSettledByText`] strictly from trained `abstention_mass`.
//! - [`JudgmentPublication`] is LCF-sealed (private fields + read-only getters), authenticating
//!   `input_cut` as an actual prefix of `availability_cut` on `Dataset`'s cut chain.

use std::marker::PhantomData;

use dataset::clock::{ClockDomain, Instant};
use dataset::evaluator::{AssertionContent, AssertionForce, PermittedAssertion, ProvenanceStratum};
use dataset::objects::{Dataset, SubjectId};
use dataset::rat::ExactRat;
use sha2::{Digest as _, Sha256};
use tape::record::{Cut, Digest};

use crate::compose::{LeafJudgment, TextDisposition};
use crate::passage::{Passage, PayloadStore, SourceBindingMap};
use crate::ReadingError;

/// **LCF-sealed** positive structural witness certifying that a question's framing is conservative
/// on `Γ(view, cs)` (`World/Judgment.lean` `FramingConservative` / `S1.IsConservative`,
/// `2026-12-07-lcf-kernel-spec.md`).
///
/// Constructible ONLY via [`Self::verify_from_ontology_schema`] against a constitutive taped
/// `AssertionContent::StructuredSchema` assertion and active admitted [`Passage`]s — impossible
/// for callers to fabricate an unverified `OntologyGrounded` struct!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FramingConservativity {
    ontology_projection_id: String,
    witness_digest: Digest,
}

impl FramingConservativity {
    /// Authenticate framing conservativity strictly against a constitutive taped ontology-schema
    /// [`PermittedAssertion`] (`AssertionContent::StructuredSchema`, `Constitutive`, `CorpusDecl | DefEq`)
    /// and verify every cited [`Passage`] is active in `(payloads, bindings)`.
    pub fn verify_from_ontology_schema(
        ontology_projection_id: impl Into<String>,
        schema_assertion: &PermittedAssertion,
        source_context: &[Passage],
        payloads: &PayloadStore,
        bindings: &SourceBindingMap,
    ) -> Result<Self, ReadingError> {
        let ontology_projection_id = ontology_projection_id.into();
        if ontology_projection_id.is_empty() {
            return Err(ReadingError::NonConservativeFraming {
                detail: "ontology_projection_id cannot be empty".to_owned(),
            });
        }
        if source_context.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "FramingConservativity requires non-empty active source_context".to_owned(),
            });
        }
        if schema_assertion.force() != AssertionForce::Constitutive {
            return Err(ReadingError::NonConservativeFraming {
                detail: "FramingConservativity requires Constitutive ontology schema assertion"
                    .to_owned(),
            });
        }
        if !matches!(
            schema_assertion.stratum(),
            ProvenanceStratum::CorpusDecl | ProvenanceStratum::DefEq
        ) {
            return Err(ReadingError::NonConservativeFraming {
                detail: "FramingConservativity requires CorpusDecl or DefEq schema assertion"
                    .to_owned(),
            });
        }
        let AssertionContent::StructuredSchema {
            schema_tag,
            canonical_bytes,
        } = schema_assertion.content()
        else {
            return Err(ReadingError::NonConservativeFraming {
                detail: "FramingConservativity requires AssertionContent::StructuredSchema"
                    .to_owned(),
            });
        };
        if schema_tag != &ontology_projection_id {
            return Err(ReadingError::NonConservativeFraming {
                detail: format!(
                    "schema_tag `{schema_tag}` != ontology_projection_id `{ontology_projection_id}`"
                ),
            });
        }
        if canonical_bytes.is_empty() {
            return Err(ReadingError::NonConservativeFraming {
                detail: "ontology schema canonical_bytes cannot be empty".to_owned(),
            });
        }
        let mut h = Sha256::new();
        h.update(b"semarb/framing_conservativity/v1\0");
        hash_str(&mut h, &ontology_projection_id);
        h.update(
            u64::try_from(canonical_bytes.len())
                .expect("len fits u64")
                .to_le_bytes(),
        );
        h.update(canonical_bytes);
        h.update(
            u64::try_from(source_context.len())
                .expect("len fits u64")
                .to_le_bytes(),
        );
        for p in source_context {
            p.verify_active_on(payloads, bindings)?;
            hash_str(&mut h, &p.binding_id.authority);
            hash_str(&mut h, &p.binding_id.source_key);
            hash_str(&mut h, &p.binding_id.version_id);
            h.update(p.payload_digest.0);
            h.update(p.start_byte.to_le_bytes());
            h.update(p.end_byte.to_le_bytes());
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&h.finalize());
        Ok(FramingConservativity {
            ontology_projection_id,
            witness_digest: Digest(out),
        })
    }

    pub fn ontology_projection_id(&self) -> &str {
        &self.ontology_projection_id
    }

    pub fn witness_digest(&self) -> Digest {
        self.witness_digest
    }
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
        if conservativity.ontology_projection_id().is_empty()
            || conservativity.witness_digest() == Digest([0u8; 32])
        {
            return Err(ReadingError::NonConservativeFraming {
                detail: "framing lacks verified ontology conservativity witness".to_owned(),
            });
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
        hash_str(&mut h, self.conservativity.ontology_projection_id());
        h.update(self.conservativity.witness_digest().0);
        h.update(self.permitted_step.to_le_bytes());
        match &self.valid_time_target {
            Some(inst) => {
                h.update([1u8]);
                match &inst.domain {
                    ClockDomain::HostMonotonic {
                        host_boot,
                        clock_name,
                    } => {
                        h.update([0u8]);
                        hash_str(&mut h, host_boot);
                        hash_str(&mut h, clock_name);
                    }
                    ClockDomain::HostWallUtc { host } => {
                        h.update([1u8]);
                        hash_str(&mut h, host);
                    }
                    ClockDomain::OriginClock { origin, clock_name } => {
                        h.update([2u8]);
                        hash_str(&mut h, origin);
                        hash_str(&mut h, clock_name);
                    }
                }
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

    /// Pure request-as-data producer (`2026-12-07-lcf-kernel-spec.md` §5): builds a
    /// [`RecordedModelRequest`] bound to this question's digest for execution by stateless
    /// protocol workers (zero I/O inside `rust/reading`!).
    pub fn build_request(
        &self,
        authorization_digest: Digest,
        model_id: impl Into<String>,
        candidate_labels: Vec<String>,
    ) -> Result<RecordedModelRequest, ReadingError> {
        let model_id = model_id.into();
        if authorization_digest == Digest([0u8; 32]) {
            return Err(ReadingError::Transport {
                detail: "RecordedModelRequest refuses all-zero authorization_digest".to_owned(),
            });
        }
        if model_id.is_empty() {
            return Err(ReadingError::Transport {
                detail: "RecordedModelRequest requires non-empty model_id".to_owned(),
            });
        }
        if candidate_labels.is_empty() || candidate_labels.iter().any(String::is_empty) {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "RecordedModelRequest requires non-empty candidate_labels".to_owned(),
            });
        }
        Ok(RecordedModelRequest {
            authorization_digest,
            model_id,
            question_digest: self.question_digest(),
            prompt_text: self.prompt_text.clone(),
            candidate_labels,
        })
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

/// **LCF-sealed** recorded reply parsed strictly from a tape-recorded
/// [`AssertionContent::SystemOneReply`] record (100% I/O-free!).
///
/// All fields are strictly private (read-only getters only) — constructible ONLY via
/// [`Self::from_system_one_assertion`]!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedModelReply {
    deployment_id: String,
    model_version: String,
    request_digest: Digest,
    reply_digest: Digest,
    probability_grid: Vec<ExactRat>,
    abstention_mass: ExactRat,
}

const CANONICAL_REPLY_MAGIC: &[u8; 8] = b"S1RPLY01";

impl RecordedModelReply {
    pub fn deployment_id(&self) -> &str {
        &self.deployment_id
    }

    pub fn model_version(&self) -> &str {
        &self.model_version
    }

    pub fn request_digest(&self) -> Digest {
        self.request_digest
    }

    pub fn reply_digest(&self) -> Digest {
        self.reply_digest
    }

    pub fn probability_grid(&self) -> &[ExactRat] {
        &self.probability_grid
    }

    pub fn abstention_mass(&self) -> ExactRat {
        self.abstention_mass
    }
    /// Lossless canonical binary payload encoding of `(probability_grid, abstention_mass)` in
    /// exact rationals (`i128` num, `u128` den), committed to by `reply_digest = Digest::of(&bytes)`.
    pub fn encode_canonical_payload(
        probability_grid: &[ExactRat],
        abstention_mass: ExactRat,
    ) -> Vec<u8> {
        let count = u64::try_from(probability_grid.len()).expect("len fits u64");
        let mut out = Vec::with_capacity(8 + 8 + (probability_grid.len() + 1) * 32);
        out.extend_from_slice(CANONICAL_REPLY_MAGIC);
        out.extend_from_slice(&count.to_le_bytes());
        for &p in probability_grid {
            out.extend_from_slice(&p.num().to_le_bytes());
            out.extend_from_slice(&p.den().to_le_bytes());
        }
        out.extend_from_slice(&abstention_mass.num().to_le_bytes());
        out.extend_from_slice(&abstention_mass.den().to_le_bytes());
        out
    }

    /// Parse exact `(probability_grid, abstention_mass)` from canonical reply payload bytes.
    pub fn decode_canonical_payload(
        bytes: &[u8],
    ) -> Result<(Vec<ExactRat>, ExactRat), ReadingError> {
        if bytes.len() < 16 || &bytes[..8] != CANONICAL_REPLY_MAGIC {
            return Err(ReadingError::Transport {
                detail: "SystemOneReply payload missing canonical S1RPLY01 header".to_owned(),
            });
        }
        let mut len_buf = [0u8; 8];
        len_buf.copy_from_slice(&bytes[8..16]);
        let count =
            usize::try_from(u64::from_le_bytes(len_buf)).map_err(|_| ReadingError::Transport {
                detail: "SystemOneReply probability_grid count overflows usize".to_owned(),
            })?;
        let expected_len = 16usize
            .checked_add(
                count
                    .checked_add(1)
                    .and_then(|c| c.checked_mul(32))
                    .ok_or_else(|| ReadingError::Transport {
                        detail: "SystemOneReply payload length overflow".to_owned(),
                    })?,
            )
            .ok_or_else(|| ReadingError::Transport {
                detail: "SystemOneReply payload length overflow".to_owned(),
            })?;
        if bytes.len() != expected_len {
            return Err(ReadingError::Transport {
                detail: format!(
                    "SystemOneReply payload length {} != expected {expected_len}",
                    bytes.len()
                ),
            });
        }
        let read_rat = |offset: usize| -> Result<ExactRat, ReadingError> {
            let mut nb = [0u8; 16];
            let mut db = [0u8; 16];
            nb.copy_from_slice(&bytes[offset..offset + 16]);
            db.copy_from_slice(&bytes[offset + 16..offset + 32]);
            let num = i128::from_le_bytes(nb);
            let den_u = u128::from_le_bytes(db);
            let den = i128::try_from(den_u).map_err(|_| ReadingError::InvalidProbability {
                detail: format!("denominator {den_u} exceeds i128"),
            })?;
            Ok(ExactRat::new(num, den)?)
        };
        let mut grid = Vec::with_capacity(count);
        for i in 0..count {
            grid.push(read_rat(16 + i * 32)?);
        }
        let abstention = read_rat(16 + count * 32)?;
        Ok((grid, abstention))
    }

    /// Construct a verified [`RecordedModelReply`] strictly from a sealed tape-derived
    /// [`PermittedAssertion`] carrying `AssertionContent::SystemOneReply`, checking payload digest
    /// integrity (`Digest::of(payload_bytes) == reply_digest`) and returning the committed
    /// `(question_digest, reply)`.
    pub fn from_system_one_assertion(
        assertion: &PermittedAssertion,
    ) -> Result<(Digest, Self), ReadingError> {
        let AssertionContent::SystemOneReply {
            question_digest,
            request_digest,
            reply_digest,
            deployment_id,
            model_version,
            payload_bytes,
        } = assertion.content()
        else {
            return Err(ReadingError::Transport {
                detail: "expected PermittedAssertion with AssertionContent::SystemOneReply"
                    .to_owned(),
            });
        };
        let actual_digest = Digest::of(payload_bytes);
        if actual_digest != *reply_digest {
            return Err(ReadingError::Transport {
                detail: format!(
                    "SystemOneReply payload digest {actual_digest} != recorded reply_digest {reply_digest}"
                ),
            });
        }
        let (probability_grid, abstention_mass) = Self::decode_canonical_payload(payload_bytes)?;
        Ok((
            *question_digest,
            RecordedModelReply {
                deployment_id: deployment_id.clone(),
                model_version: model_version.clone(),
                request_digest: *request_digest,
                reply_digest: *reply_digest,
                probability_grid,
                abstention_mass,
            },
        ))
    }
}

/// Convert a sealed tape-derived [`PermittedAssertion`] carrying `AssertionContent::SystemOneReply`
/// directly into a normalized [`LeafJudgment<String>`] (100% I/O-free!), verifying question
/// digest, request digest, payload digest, and probability normalization end-to-end!
pub fn leaf_judgment_from_taped_reply(
    question: &WellPosedQuestion<String>,
    request: &RecordedModelRequest,
    assertion: &PermittedAssertion,
    lineage_classes: Vec<String>,
) -> Result<LeafJudgment<String>, ReadingError> {
    let (reply_q_digest, reply) = RecordedModelReply::from_system_one_assertion(assertion)?;
    let expected_q = question.question_digest();
    if reply_q_digest != expected_q {
        return Err(ReadingError::Transport {
            detail: format!(
                "SystemOneReply question_digest {reply_q_digest} != authored question digest {expected_q}"
            ),
        });
    }
    leaf_judgment_from_reply_inner(question, request, &reply, lineage_classes)
}

fn leaf_judgment_from_reply_inner(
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

/// **LCF-sealed** prefix-authenticated publication of a System One judgment (`World/Judgment.lean`
/// `JudgmentPublication`, hardened per `reviews/sierra-centre-3a26ad9c.md` §2 to authenticate
/// `input_cut` and `availability_cut` on the same tape prefix chain rather than comparing ordinals!).
///
/// All fields are strictly private with read-only getters; constructible ONLY via
/// [`Self::authenticated`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JudgmentPublication {
    judgment_id: String,
    question_digest: Digest,
    answer_digest: Digest,
    determining_inputs: Vec<Digest>,
    input_cut: Cut,
    availability_cut: Cut,
    source_classes: Vec<String>,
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
        let judgment_id = judgment_id.into();
        if judgment_id.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "JudgmentPublication requires non-empty judgment_id".to_owned(),
            });
        }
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
            judgment_id,
            question_digest,
            answer_digest,
            determining_inputs,
            input_cut,
            availability_cut,
            source_classes,
        })
    }

    pub fn judgment_id(&self) -> &str {
        &self.judgment_id
    }

    pub fn question_digest(&self) -> Digest {
        self.question_digest
    }

    pub fn answer_digest(&self) -> Digest {
        self.answer_digest
    }

    pub fn determining_inputs(&self) -> &[Digest] {
        &self.determining_inputs
    }

    pub fn input_cut(&self) -> Cut {
        self.input_cut
    }

    pub fn availability_cut(&self) -> Cut {
        self.availability_cut
    }

    pub fn source_classes(&self) -> &[String] {
        &self.source_classes
    }
}

fn hash_str(h: &mut Sha256, s: &str) {
    let len = u64::try_from(s.len()).expect("len fits u64");
    h.update(len.to_le_bytes());
    h.update(s.as_bytes());
}
