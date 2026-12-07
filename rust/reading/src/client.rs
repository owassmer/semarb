//! Well-posed typed question generation, 100% I/O-free request-as-data / reply-as-record
//! decision-model boundary on arbitrary-precision `exact::num::Q`, and LCF-sealed
//! prefix-authenticated [`JudgmentPublication`].

use std::fmt;
use std::marker::PhantomData;

use dataset::clock::{ClockId, ClockInstant};
use dataset::evaluator::{
    AssertionForce, AssertionPayload, DeskReaderRecord, PermittedAssertion, ProvenanceStratum,
};
use dataset::num_util::{hash_int, hash_precision, parse_q_ratio, q_gt, q_lt, q_to_ratio_string};
use dataset::objects::{Dataset, EntityKey};
use exact::num::Q;
use sha2::{Digest as _, Sha256};
use tape::record::{Cut, Digest};

use crate::compose::{LeafJudgment, TextDisposition};
use crate::passage::{Passage, PayloadStore, SourceBindingMap};
use crate::ReadingError;

/// **LCF-sealed** positive structural witness certifying conservative framing on `Γ(view, cs)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FramingConservativity {
    ontology_projection_id: String,
    witness_digest: Digest,
}

impl FramingConservativity {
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
        let AssertionPayload::DeskReader(DeskReaderRecord::OntologySchema {
            schema_tag,
            canonical_bytes,
        }) = schema_assertion.payload()
        else {
            return Err(ReadingError::NonConservativeFraming {
                detail: "FramingConservativity requires DeskReaderRecord::OntologySchema"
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
        h.update(b"semarb/framing_conservativity/v2\0");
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

/// Typed question generated from the ontology in opaque [`EntityKey`] identities.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WellPosedQuestion<A> {
    pub question_id: String,
    pub entities: Vec<EntityKey>,
    pub source_context: Vec<Passage>,
    pub projection: String,
    pub prompt_text: String,
    pub conservativity: FramingConservativity,
    pub valid_time_target: Option<ClockInstant>,
    pub permitted_step: u64,
    pub conditioning: Vec<String>,
    _answer_type: PhantomData<A>,
}

impl<A> WellPosedQuestion<A> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        question_id: impl Into<String>,
        entities: Vec<EntityKey>,
        source_context: Vec<Passage>,
        projection: impl Into<String>,
        prompt_text: impl Into<String>,
        conservativity: FramingConservativity,
        valid_time_target: Option<ClockInstant>,
        permitted_step: u64,
        conditioning: Vec<String>,
    ) -> Result<Self, ReadingError> {
        if entities.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "WellPosedQuestion requires at least one opaque EntityKey".to_owned(),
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
            entities,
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
                match &inst.clock {
                    ClockId::ExactClock { registry, code } => {
                        h.update([0u8]);
                        hash_bytes(&mut h, registry);
                        hash_bytes(&mut h, code);
                    }
                    ClockId::HostMonotonic {
                        host_boot,
                        clock_name,
                    } => {
                        h.update([1u8]);
                        hash_str(&mut h, host_boot);
                        hash_str(&mut h, clock_name);
                    }
                    ClockId::HostWallUtc { host } => {
                        h.update([2u8]);
                        hash_str(&mut h, host);
                    }
                }
                hash_int(&mut h, &inst.ticks_ns);
                hash_precision(&mut h, &inst.precision);
            }
            None => h.update([0u8]),
        }
        let cond_len = u64::try_from(self.conditioning.len()).expect("len fits u64");
        h.update(cond_len.to_le_bytes());
        for c in &self.conditioning {
            hash_str(&mut h, c);
        }
        for e in &self.entities {
            h.update([e.kind().as_tag()]);
            hash_bytes(&mut h, e.primary().registry());
            hash_bytes(&mut h, e.primary().code());
            match e.secondary() {
                Some(sec) => {
                    h.update([1u8]);
                    hash_bytes(&mut h, sec.registry());
                    hash_bytes(&mut h, sec.code());
                }
                None => h.update([0u8]),
            }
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedModelRequest {
    pub authorization_digest: Digest,
    pub model_id: String,
    pub question_digest: Digest,
    pub prompt_text: String,
    pub candidate_labels: Vec<String>,
}

impl RecordedModelRequest {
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

/// **LCF-sealed** recorded reply parsed strictly from a taped `DeskReaderRecord::SystemOneReply`
/// on arbitrary-precision `exact::num::Q` (`S1RPLY02` canonical arbitrary-precision encoding!).
#[derive(Clone, PartialEq, Eq)]
pub struct RecordedModelReply {
    deployment_id: String,
    model_version: String,
    request_digest: Digest,
    reply_digest: Digest,
    probability_grid: Vec<Q>,
    abstention_mass: Q,
}

impl fmt::Debug for RecordedModelReply {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let grid: Vec<String> = self
            .probability_grid
            .iter()
            .map(q_to_ratio_string)
            .collect();
        f.debug_struct("RecordedModelReply")
            .field("deployment_id", &self.deployment_id)
            .field("probability_grid", &grid)
            .field("abstention_mass", &q_to_ratio_string(&self.abstention_mass))
            .finish()
    }
}

const CANONICAL_REPLY_MAGIC_V2: &[u8; 8] = b"S1RPLY02";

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

    pub fn probability_grid(&self) -> &[Q] {
        &self.probability_grid
    }

    pub fn abstention_mass(&self) -> &Q {
        &self.abstention_mass
    }

    /// Arbitrary-precision canonical binary payload encoding `S1RPLY02`:
    /// `magic(8) | count(u64 LE) | [u32_le len | utf8("num/den")]*(count + 1)`.
    pub fn encode_canonical_payload(probability_grid: &[Q], abstention_mass: &Q) -> Vec<u8> {
        let count = u64::try_from(probability_grid.len()).expect("len fits u64");
        let mut out = Vec::with_capacity(16 + (probability_grid.len() + 1) * 16);
        out.extend_from_slice(CANONICAL_REPLY_MAGIC_V2);
        out.extend_from_slice(&count.to_le_bytes());
        let push_q_str = |buf: &mut Vec<u8>, q: &Q| {
            let s = q_to_ratio_string(q);
            let len = u32::try_from(s.len()).expect("ratio len fits u32");
            buf.extend_from_slice(&len.to_le_bytes());
            buf.extend_from_slice(s.as_bytes());
        };
        for p in probability_grid {
            push_q_str(&mut out, p);
        }
        push_q_str(&mut out, abstention_mass);
        out
    }

    /// Decode arbitrary-precision `S1RPLY02` payload bytes into `(probability_grid, abstention_mass)`.
    pub fn decode_canonical_payload(bytes: &[u8]) -> Result<(Vec<Q>, Q), ReadingError> {
        if bytes.len() < 16 || &bytes[..8] != CANONICAL_REPLY_MAGIC_V2 {
            return Err(ReadingError::Transport {
                detail: "SystemOneReply payload missing canonical S1RPLY02 header".to_owned(),
            });
        }
        let mut len_buf = [0u8; 8];
        len_buf.copy_from_slice(&bytes[8..16]);
        let count =
            usize::try_from(u64::from_le_bytes(len_buf)).map_err(|_| ReadingError::Transport {
                detail: "SystemOneReply probability_grid count overflows usize".to_owned(),
            })?;
        let mut cursor = 16usize;
        let read_q = |pos: &mut usize| -> Result<Q, ReadingError> {
            if pos.checked_add(4).is_none_or(|end| end > bytes.len()) {
                return Err(ReadingError::Transport {
                    detail: "truncated S1RPLY02 ratio length".to_owned(),
                });
            }
            let mut lb = [0u8; 4];
            lb.copy_from_slice(&bytes[*pos..*pos + 4]);
            let slen =
                usize::try_from(u32::from_le_bytes(lb)).map_err(|_| ReadingError::Transport {
                    detail: "S1RPLY02 ratio length overflows usize".to_owned(),
                })?;
            *pos += 4;
            if pos.checked_add(slen).is_none_or(|end| end > bytes.len()) {
                return Err(ReadingError::Transport {
                    detail: "truncated S1RPLY02 ratio payload".to_owned(),
                });
            }
            let s = std::str::from_utf8(&bytes[*pos..*pos + slen]).map_err(|e| {
                ReadingError::Transport {
                    detail: format!("invalid UTF-8 in S1RPLY02 ratio: {e}"),
                }
            })?;
            *pos += slen;
            Ok(parse_q_ratio(s)?)
        };
        let mut grid = Vec::with_capacity(count);
        for _ in 0..count {
            grid.push(read_q(&mut cursor)?);
        }
        let abstention = read_q(&mut cursor)?;
        if cursor != bytes.len() {
            return Err(ReadingError::Transport {
                detail: format!(
                    "trailing bytes in S1RPLY02 payload: parsed {cursor} of {}",
                    bytes.len()
                ),
            });
        }
        Ok((grid, abstention))
    }

    pub fn from_system_one_assertion(
        assertion: &PermittedAssertion,
    ) -> Result<(Digest, Self), ReadingError> {
        let AssertionPayload::DeskReader(DeskReaderRecord::SystemOneReply {
            question_digest,
            request_digest,
            reply_digest,
            deployment_id,
            model_version,
            payload_bytes,
        }) = assertion.payload()
        else {
            return Err(ReadingError::Transport {
                detail: "expected PermittedAssertion with DeskReaderRecord::SystemOneReply"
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
    let q0 = Q::zero();
    let q1 = Q::one();
    if q_lt(&reply.abstention_mass, &q0) || q_gt(&reply.abstention_mass, &q1) {
        return Err(ReadingError::InvalidProbability {
            detail: format!(
                "abstention_mass {} outside [0, 1]",
                q_to_ratio_string(&reply.abstention_mass)
            ),
        });
    }

    let mut grid_sum = Q::zero();
    for p in &reply.probability_grid {
        if q_lt(p, &q0) || q_gt(p, &q1) {
            return Err(ReadingError::InvalidProbability {
                detail: format!("grid entry {} outside [0, 1]", q_to_ratio_string(p)),
            });
        }
        grid_sum = grid_sum.add(p);
    }
    let grand_total = grid_sum.add(&reply.abstention_mass);
    if grand_total != q1 {
        return Err(ReadingError::InvalidProbability {
            detail: format!(
                "probability_grid ({}) + abstention_mass ({}) = {}, expected 1",
                q_to_ratio_string(&grid_sum),
                q_to_ratio_string(&reply.abstention_mass),
                q_to_ratio_string(&grand_total)
            ),
        });
    }

    let mut outcomes: Vec<(TextDisposition<String>, Q)> = Vec::new();
    for (idx, p) in reply.probability_grid.iter().enumerate() {
        if p.is_positive() {
            outcomes.push((
                TextDisposition::Settled(candidate_labels[idx].clone()),
                p.clone(),
            ));
        }
    }

    if reply.abstention_mass.is_positive() {
        outcomes.push((
            TextDisposition::not_settled(candidate_labels.to_vec())?,
            reply.abstention_mass.clone(),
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

fn hash_bytes(h: &mut Sha256, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).expect("len fits u64");
    h.update(len.to_le_bytes());
    h.update(bytes);
}

fn hash_str(h: &mut Sha256, s: &str) {
    hash_bytes(h, s.as_bytes());
}
