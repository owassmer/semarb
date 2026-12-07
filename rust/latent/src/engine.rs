//! Canonical zero-backward-compatibility `semarb-zstar-v3` 7-map [`LatentEngine`] realizing
//! `lean/SemArb/Realization/Latent.lean` (`assimilate`, `step`, `read`, `predict`, `reasoner`,
//! `discover`, `continuation_value`, `move_value`) plus minute-one semantic initialization
//! (`init_subject_from_meaning`).
//!
//! Structural properties (`docs/CENTRE_CANONICAL_ARCHITECTURE.md`):
//! 1. **Six Orthogonal Lossless Typed Ingress Encoders (`→ R^{d_z}`):** ZERO fixed `d_obs = 32`
//!    overloaded feature table! Unbounded-depth L2 books (`enc.book`), decoded `S1RPLY01` System One
//!    judgments (`enc.s1`), arbitrary-arity graded cash completions (`enc.cash`), execution/fill/
//!    collateral geometry (`enc.exec`), primary-source reference quotes & governance (`enc.ref`),
//!    and orthogonal provenance/force/stratum/coverage FiLM modulation (`enc.prov`).
//! 2. **Live Bidirectional Cross-Entity Attention (`xent.*`):** Shared multi-head attention runs
//!    at BOTH step time (`c_rel` inside continuous-time SSM) AND read/predict/reason/value time
//!    (`z_eff = LN(z_s + CrossAttn_xent(z_s, {z_j}_{j != s} U {S_k}_active))`), so any external
//!    tick, source admission, or withdrawal reprices every dependent contract instantaneously at
//!    read time while preserving exact Eq. 2 non-disturbance and Eq. 4 permutation invariance;
//!    learned attention weights `alpha_xent` directly drive 3-direction `discover`!
//! 3. **Whole Polymorphic Readouts over `z_eff`:** General continuous `last_quoted_mid` in `R`
//!    residualizing both `read.prob` (when in `(0, 1)`) and unbounded `read.cash` (in `R`),
//!    open-vocabulary semantic multi-class scoring (`read.sem`), learned positive time-to-event
//!    horizon (`read.time`), FiLM permutation-equivariant multi-world `CashCompletion` +
//!    `CashCompletionVector`, and attention-pooled multi-subject `move_value`.

use std::collections::BTreeSet;

use dataset::clock::{compare_instants, ClockBridge, Instant, TemporalOrder};
use dataset::coverage::KeepClass;
use dataset::evaluator::{
    AssertionContent, AssertionForce, BookSide, PermittedAssertion, PermittedAssertionView,
    PermittedCoverageSummary, PermittedStreamCoverage, ProvenanceStratum, TradeSide,
};
use dataset::fold::PermittedTransitionBatch;
use dataset::objects::{AnswerType, AnswerValue, Dataset, SubjectId};
use dataset::permission::InformationTerm;
use dataset::rat::ExactRat;
use dataset::scoring::certify_binary_kl_enclosure;
use reading::client::RecordedModelReply;
use reading::passage::{SourceVersionBinding, WriterScopedSourceId};
use sha2::{Digest as _, Sha256};
use tape::record::{Digest, Seq};

use crate::bundle::{AuthorizedActivation, WeightBundle};
use crate::math::{
    check_finite, exact_rat_to_f32, f32_to_exact_rat, f64_to_fixed_i128, gelu, i128_to_f32,
    layer_norm, linear, multi_head_attend, multi_head_attend_with_weights, sigmoid, sigmoid_scalar,
    softmax, softplus, softplus_scalar, tanh_vec, usize_to_f32,
};
use crate::query::{
    govern_answer, CheckedAnswerEnclosure, CheckedExactAnswer, DeskMove, DiscoveredScope,
    DiscoveryTrigger, LatentAnswer, LatentQuery, PredictedLatentDist, ReadResult,
    SemanticLabelCandidate,
};
use crate::reason::RecurrentReasoner;
use crate::state::{
    EncodedSource, EntityMonoidContrib, LatentState, SubjectFilterState, WorkspaceFact,
};
use crate::LatentError;

const LAYER_NORM_EPS: f32 = 1e-5;

/// Deterministic pretrained semantic-block extractor trait (`sierra-centre-a399a10.md` §2):
/// recomputes block embeddings strictly from `raw_bytes` inside [`BoundSemanticBlocks::extract_deterministic`]
/// so a caller cannot attach arbitrary float vectors to fixed bytes!
pub trait SemanticBlockExtractor {
    fn encoder_digest(&self) -> Digest;
    fn extract_blocks(&self, raw_bytes: &[u8]) -> Result<Vec<Vec<f32>>, LatentError>;
}

/// **LCF-sealed** cryptographically bound pretrained semantic-block transform
/// (`sierra-centre-a399a10.md` §2, `2026-12-07-lcf-kernel-spec.md` §2):
///
/// All fields are strictly private (read-only getters only) with ZERO self-hashed caller `bind`
/// constructor! Constructible ONLY via:
/// 1. [`Self::extract_deterministic`] (recomputes blocks directly from `raw_bytes` through a
///    deterministic [`SemanticBlockExtractor`]), OR
/// 2. [`Self::from_recorded_attestation`] (verifies an actual constitutive
///    `RecordedTransformAttestation` committed on [`Dataset`]!).
#[derive(Debug, Clone, PartialEq)]
pub struct BoundSemanticBlocks {
    encoder_digest: Digest,
    payload_digest: Digest,
    output_blocks_digest: Digest,
    blocks: Vec<Vec<f32>>,
    transform_digest: Digest,
}

impl BoundSemanticBlocks {
    /// Canonical SHA-256 over finite semantic block coordinates alone (`output_blocks_digest`).
    pub fn compute_blocks_digest(blocks: &[Vec<f32>]) -> Digest {
        let mut h = Sha256::new();
        h.update(b"semarb/semantic_blocks/v1\0");
        h.update(
            u64::try_from(blocks.len())
                .expect("len fits u64")
                .to_le_bytes(),
        );
        for blk in blocks {
            h.update(
                u64::try_from(blk.len())
                    .expect("len fits u64")
                    .to_le_bytes(),
            );
            for &v in blk {
                h.update(v.to_le_bytes());
            }
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&h.finalize());
        Digest(out)
    }

    /// Canonical SHA-256 binding `(encoder_digest, payload_digest, output_blocks_digest)`.
    pub fn compute_digest(
        encoder_digest: Digest,
        payload_digest: Digest,
        blocks: &[Vec<f32>],
    ) -> Digest {
        let out_dig = Self::compute_blocks_digest(blocks);
        let mut h = Sha256::new();
        h.update(encoder_digest.0);
        h.update(payload_digest.0);
        h.update(out_dig.0);
        let mut out = [0u8; 32];
        out.copy_from_slice(&h.finalize());
        Digest(out)
    }

    /// Recompute and seal semantic blocks directly from `raw_bytes` using a deterministic
    /// [`SemanticBlockExtractor`] (refusing all-zero encoder digest, empty blocks, or non-finite values!).
    pub fn extract_deterministic<X: SemanticBlockExtractor>(
        extractor: &X,
        raw_bytes: &[u8],
    ) -> Result<Self, LatentError> {
        let encoder_digest = extractor.encoder_digest();
        if encoder_digest == Digest([0u8; 32]) {
            return Err(LatentError::BundleIntegrity {
                detail: "SemanticBlockExtractor refuses all-zero encoder_digest".to_owned(),
            });
        }
        let blocks = extractor.extract_blocks(raw_bytes)?;
        if blocks.is_empty() {
            return Err(LatentError::TensorShape {
                detail: "SemanticBlockExtractor emitted zero blocks".to_owned(),
            });
        }
        for blk in &blocks {
            check_finite(blk, "bound_semantic_block")?;
        }
        let payload_digest = Digest::of(raw_bytes);
        let output_blocks_digest = Self::compute_blocks_digest(&blocks);
        let transform_digest = Self::compute_digest(encoder_digest, payload_digest, &blocks);
        Ok(BoundSemanticBlocks {
            encoder_digest,
            payload_digest,
            output_blocks_digest,
            blocks,
            transform_digest,
        })
    }

    /// Verify and seal semantic blocks strictly against a constitutive
    /// [`dataset::objects::RecordedTransformAttestation`] committed on `dataset` at `attestation_seq`!
    pub fn from_recorded_attestation(
        dataset: &Dataset,
        attestation_seq: Seq,
        raw_bytes: &[u8],
        blocks: Vec<Vec<f32>>,
    ) -> Result<Self, LatentError> {
        if blocks.is_empty() {
            return Err(LatentError::TensorShape {
                detail: "BoundSemanticBlocks requires at least one block".to_owned(),
            });
        }
        for blk in &blocks {
            check_finite(blk, "bound_semantic_block")?;
        }
        let Some(att) = dataset.recorded_transform(attestation_seq) else {
            return Err(LatentError::BundleIntegrity {
                detail: format!(
                    "no constitutive RecordedTransformAttestation exists on dataset at seq {}",
                    attestation_seq.0
                ),
            });
        };
        let payload_digest = Digest::of(raw_bytes);
        if att.payload_digest() != payload_digest {
            return Err(LatentError::DigestMismatch {
                expected: att.payload_digest(),
                actual: payload_digest,
            });
        }
        let output_blocks_digest = Self::compute_blocks_digest(&blocks);
        if att.output_blocks_digest() != output_blocks_digest {
            return Err(LatentError::DigestMismatch {
                expected: att.output_blocks_digest(),
                actual: output_blocks_digest,
            });
        }
        match dataset.verified_transform_output_digest(att.encoder_digest(), payload_digest) {
            Some(expected_out) if expected_out == output_blocks_digest => {}
            Some(expected_out) => {
                return Err(LatentError::DigestMismatch {
                    expected: expected_out,
                    actual: output_blocks_digest,
                });
            }
            None => {
                return Err(LatentError::BundleIntegrity {
                    detail: "dataset missing verified_transform_output_digest entry".to_owned(),
                });
            }
        }
        let transform_digest = Self::compute_digest(att.encoder_digest(), payload_digest, &blocks);
        Ok(BoundSemanticBlocks {
            encoder_digest: att.encoder_digest(),
            payload_digest,
            output_blocks_digest,
            blocks,
            transform_digest,
        })
    }

    pub fn encoder_digest(&self) -> Digest {
        self.encoder_digest
    }

    pub fn payload_digest(&self) -> Digest {
        self.payload_digest
    }

    pub fn output_blocks_digest(&self) -> Digest {
        self.output_blocks_digest
    }

    pub fn blocks(&self) -> &[Vec<f32>] {
        &self.blocks
    }

    pub fn transform_digest(&self) -> Digest {
        self.transform_digest
    }

    /// Verify that `payload_digest`, `output_blocks_digest`, and `transform_digest` match!
    pub fn verify_for_payload(&self, expected_payload_digest: Digest) -> Result<(), LatentError> {
        if self.payload_digest != expected_payload_digest {
            return Err(LatentError::DigestMismatch {
                expected: expected_payload_digest,
                actual: self.payload_digest,
            });
        }
        let actual_out = Self::compute_blocks_digest(&self.blocks);
        if actual_out != self.output_blocks_digest {
            return Err(LatentError::DigestMismatch {
                expected: self.output_blocks_digest,
                actual: actual_out,
            });
        }
        let actual = Self::compute_digest(self.encoder_digest, self.payload_digest, &self.blocks);
        if actual != self.transform_digest {
            return Err(LatentError::DigestMismatch {
                expected: self.transform_digest,
                actual,
            });
        }
        Ok(())
    }
}

/// One chronological permitted event replayed identically by live [`LatentEngine::step_view_delta`]
/// and cold [`LatentEngine::assimilate_view`] (`sierra-centre-a399a10.md` §2: zero upfront bulk
/// admission of future sources before their permitted step!).
#[derive(Debug, Clone)]
pub enum TimelineEvent {
    /// Admit a governing source version strictly at its permitted step using sealed [`BoundSemanticBlocks`].
    SourceAdmission {
        binding: SourceVersionBinding,
        raw_bytes: Vec<u8>,
        bound_blocks: BoundSemanticBlocks,
    },
    /// Link a subject to an already-admitted governing source at its permitted step (triggering
    /// minute-one semantic initialization if not yet present in `F_t`).
    SubjectSourceLink {
        subject: SubjectId,
        source_id: WriterScopedSourceId,
    },
    /// Step a sealed [`PermittedAssertion`] emitted by `dataset::Fold`.
    Assertion(PermittedAssertion),
}

/// Calibrated market-anchored log-odds fusion for unit-bounded `(0, 1)` probabilities:
/// - At minute one or on non-unit-bounded quotes: returns pure semantic `delta_logit`;
/// - With live quote `p in (0, 1)`: `(2.0 * sigmoid(mkt_gate_logit)) * logit(p) + delta_logit`.
pub fn fuse_prob_logit(delta_logit: f32, mkt_gate_logit: f32, last_quoted_mid: Option<f32>) -> f32 {
    match last_quoted_mid {
        Some(p) if p > 0.0 && p < 1.0 && p.is_finite() => {
            let mkt_logit = (p / (1.0 - p)).ln();
            if mkt_logit.is_finite() {
                (2.0 * sigmoid_scalar(mkt_gate_logit)) * mkt_logit + delta_logit
            } else {
                delta_logit
            }
        }
        Some(_) | None => delta_logit,
    }
}

/// General continuous quoted-price residualization for arbitrary asset classes in `R` (`$0.65`
/// binary contracts, `$90k` crypto futures/perps, `$4.50` option spreads, scalar settlements):
/// - At minute one (`None`): returns pure semantic `delta_cash`;
/// - With live finite quote `m in R`: `(2.0 * sigmoid(anchor_gate_logit)) * m + delta_cash`.
pub fn fuse_cash_mid(delta_cash: f32, anchor_gate_logit: f32, last_quoted_mid: Option<f32>) -> f32 {
    match last_quoted_mid {
        Some(m) if m.is_finite() => (2.0 * sigmoid_scalar(anchor_gate_logit)) * m + delta_cash,
        Some(_) | None => delta_cash,
    }
}

/// Shared learned cross-entity multi-head attention (`xent.{wq, wk, wv, wo}`), returning BOTH
/// the projected cross-entity context `c_rel in R^{d_z}` AND head-averaged attention weights
/// `alpha_xent` (`len == ctx_vecs.len()`, summing to `1.0`).
pub(crate) fn cross_entity_attend_with_weights(
    bundle: &WeightBundle,
    query_z: &[f32],
    ctx_vecs: &[Vec<f32>],
) -> Result<(Vec<f32>, Vec<f32>), LatentError> {
    if ctx_vecs.is_empty() {
        return Ok((query_z.to_vec(), Vec::new()));
    }
    let spec = bundle.spec();
    let q_proj = linear(
        query_z,
        bundle.tensor("xent.wq.w")?,
        bundle.tensor("xent.wq.b")?,
    )?;
    let wk_w = bundle.tensor("xent.wk.w")?;
    let wk_b = bundle.tensor("xent.wk.b")?;
    let wv_w = bundle.tensor("xent.wv.w")?;
    let wv_b = bundle.tensor("xent.wv.b")?;
    let mut keys = Vec::with_capacity(ctx_vecs.len());
    let mut vals = Vec::with_capacity(ctx_vecs.len());
    for v in ctx_vecs {
        keys.push(linear(v, wk_w, wk_b)?);
        vals.push(linear(v, wv_w, wv_b)?);
    }
    let (attended, weights) =
        multi_head_attend_with_weights(&q_proj, &keys, &vals, spec.num_heads)?;
    let out = linear(
        &attended,
        bundle.tensor("xent.wo.w")?,
        bundle.tensor("xent.wo.b")?,
    )?;
    Ok((out, weights))
}

/// Compute one entity's exact fixed-point (`2^30`) learned-sharpness induced monoid contribution
/// to the `M = spec.num_inducing` canonical universe slots (`xent.induce`, `xent.ind_wk`,
/// `xent.ind_wv`).
///
/// Keys `k` are L2-normalized while `xent.induce` retains its learned per-slot/per-head norm as
/// inverse temperature, smoothly bounded by the exact symmetric dyadic precision bound
/// `B = 16 * ln(2)` (`exp(±B) = 2^{±16}`, giving `2^{32} ≈ 4.29e9 : 1` dynamic selectivity across
/// 180,000+ markets while keeping 14 bits of exact `i128` integer precision at the floor and >50
/// bits of `i128` overflow headroom at the ceiling!).
pub(crate) fn compute_entity_monoid_contrib(
    bundle: &WeightBundle,
    vec_z: &[f32],
) -> Result<EntityMonoidContrib, LatentError> {
    let spec = bundle.spec();
    let m_cnt = spec.num_inducing;
    let h_cnt = spec.num_heads;
    let d_z = spec.d_z;
    let d_head = d_z / h_cnt;

    let k = linear(
        vec_z,
        bundle.tensor("xent.ind_wk.w")?,
        bundle.tensor("xent.ind_wk.b")?,
    )?;
    let v = linear(
        vec_z,
        bundle.tensor("xent.ind_wv.w")?,
        bundle.tensor("xent.ind_wv.b")?,
    )?;
    let induce = bundle.tensor("xent.induce")?;
    let sqrt_dh = f64::from(usize_to_f32(d_head)).sqrt();
    let dyadic_cap = 16.0 * std::f64::consts::LN_2;
    let eps = f64::from(LAYER_NORM_EPS);

    let mut inv_norm_k = Vec::with_capacity(h_cnt);
    for h in 0..h_cnt {
        let base = h * d_head;
        let mut sq = 0.0f64;
        for d in 0..d_head {
            let kf = f64::from(k[base + d]);
            sq += kf * kf;
        }
        inv_norm_k.push(1.0 / (sq + eps).sqrt());
    }

    let mut num_scaled = vec![0i128; m_cnt * d_z];
    let mut den_scaled = vec![0i128; m_cnt * h_cnt];

    for m in 0..m_cnt {
        for h in 0..h_cnt {
            let h_base = h * d_head;
            let ind_base = m * d_z + h_base;
            let mut dot = 0.0f64;
            for d in 0..d_head {
                let ind_f = f64::from(induce[ind_base + d]);
                let k_f = f64::from(k[h_base + d]);
                dot += ind_f * k_f;
            }
            let raw = sqrt_dh * dot * inv_norm_k[h];
            let logit = dyadic_cap * (raw / dyadic_cap).tanh();
            let w = logit.exp();
            den_scaled[m * h_cnt + h] = f64_to_fixed_i128(w)?;
            for d in 0..d_head {
                num_scaled[ind_base + d] = f64_to_fixed_i128(w * f64::from(v[h_base + d]))?;
            }
        }
    }

    Ok(EntityMonoidContrib {
        num_scaled,
        den_scaled,
    })
}

/// **$O(M \cdot d_z)$ Constant-Time Induced Universe Cross-Entity Attention:**
/// Materializes the `M = spec.num_inducing` universe summary slots from `state.induced_bank`
/// excluding optional `exclude_source` / `exclude_subject` by exact `i128` subtraction, then
/// attends with full multi-head softmax (`xent.{wq, wk, wv, wo}`) over those `M` slots!
pub(crate) fn cross_entity_attend_induced(
    bundle: &WeightBundle,
    state: &LatentState,
    query_z: &[f32],
    exclude_source: Option<&WriterScopedSourceId>,
    exclude_subject: Option<&SubjectId>,
) -> Result<(Vec<f32>, Vec<f32>), LatentError> {
    let Some(slots) = state
        .induced_bank
        .materialize_slots(exclude_source, exclude_subject)?
    else {
        return Ok((query_z.to_vec(), Vec::new()));
    };
    cross_entity_attend_with_weights(bundle, query_z, &slots)
}

/// **Live Read-Time $O(M \cdot d_z)$ Cross-Entity Contextualization:**
/// Computes `z_eff(s, t) = LayerNorm_xent(z_s + CrossAttn_xent(z_s, U_t^{(-s)}))` functionally
/// from immutable `&LatentState` in constant time regardless of universe cardinality (`N = 180k+`)!
pub(crate) fn contextualize_subject_latent(
    bundle: &WeightBundle,
    state: &LatentState,
    subject: &SubjectId,
) -> Result<Vec<f32>, LatentError> {
    let spec = bundle.spec();
    let z_s = match state.streams.subjects.get(subject) {
        Some(st) => st.latent.clone(),
        None => vec![0.0f32; spec.d_z],
    };
    let Some(slots) = state.induced_bank.materialize_slots(None, Some(subject))? else {
        return Ok(z_s);
    };
    let (c_rel, _) = cross_entity_attend_with_weights(bundle, &z_s, &slots)?;
    let mut resid = Vec::with_capacity(spec.d_z);
    for i in 0..spec.d_z {
        resid.push(z_s[i] + c_rel[i]);
    }
    layer_norm(
        &resid,
        bundle.tensor("xent.ln.gamma")?,
        bundle.tensor("xent.ln.beta")?,
        LAYER_NORM_EPS,
    )
}

/// **Permutation-Invariant Attention Pooling Over an Arbitrary Subject Set:**
/// Contextualizes EVERY subject in `subjects`, averages to a symmetric anchor query `mean_z`, and
/// applies residual `xent` attention + `xent.ln` across all contextualized members (used by
/// multi-subject `move_value` and `RecurrentReasoner` — NEVER dropping subjects `1..m`!).
pub(crate) fn pool_subject_set_latent(
    bundle: &WeightBundle,
    state: &LatentState,
    subjects: &[SubjectId],
) -> Result<Vec<f32>, LatentError> {
    let spec = bundle.spec();
    if subjects.is_empty() {
        if state.streams.subjects.is_empty() {
            return Ok(vec![0.0f32; spec.d_z]);
        }
        let all_subjs: Vec<SubjectId> = state.streams.subjects.keys().cloned().collect();
        return pool_subject_set_latent(bundle, state, &all_subjs);
    }
    if subjects.len() == 1 {
        return contextualize_subject_latent(bundle, state, &subjects[0]);
    }
    let mut member_vecs = Vec::with_capacity(subjects.len());
    let mut mean_z = vec![0.0f32; spec.d_z];
    let inv = 1.0f32 / usize_to_f32(subjects.len());
    for s in subjects {
        let z_eff = contextualize_subject_latent(bundle, state, s)?;
        for (acc, &v) in mean_z.iter_mut().zip(z_eff.iter()) {
            *acc += v * inv;
        }
        member_vecs.push(z_eff);
    }
    let (pooled, _) = cross_entity_attend_with_weights(bundle, &mean_z, &member_vecs)?;
    let mut resid = Vec::with_capacity(spec.d_z);
    for i in 0..spec.d_z {
        resid.push(mean_z[i] + pooled[i]);
    }
    layer_norm(
        &resid,
        bundle.tensor("xent.ln.gamma")?,
        bundle.tensor("xent.ln.beta")?,
        LAYER_NORM_EPS,
    )
}

/// Runtime mode separating off-path evaluation/training verification from cut-authorized live desk use.
#[derive(Debug, Clone)]
pub enum EngineMode {
    /// Cut-authenticated live/replay execution carrying a verified [`AuthorizedActivation`].
    Authorized(AuthorizedActivation),
    /// Strictly off-path evaluation (Gate Step 10, counterfactual audit, calibration verification).
    OffPathEvaluation,
}

/// The Centre's canonical runtime engine bound to one verified content-addressed [`WeightBundle`].
#[derive(Debug, Clone)]
pub struct LatentEngine {
    bundle: WeightBundle,
    mode: EngineMode,
}

impl LatentEngine {
    /// Construct a desk-authorized engine verifying `activation.bundle_digest() == bundle.bundle_digest()`.
    pub fn authorized(
        bundle: WeightBundle,
        activation: AuthorizedActivation,
    ) -> Result<Self, LatentError> {
        if activation.bundle_digest() != bundle.bundle_digest() {
            return Err(LatentError::UnauthorizedActivation {
                detail: format!(
                    "activation bundle_digest {} != loaded bundle {}",
                    activation.bundle_digest(),
                    bundle.bundle_digest()
                ),
            });
        }
        Ok(LatentEngine {
            bundle,
            mode: EngineMode::Authorized(activation),
        })
    }

    /// Construct an off-path engine for Gate Step 10, calibration, and replay evaluation.
    pub fn for_off_path_evaluation(bundle: WeightBundle) -> Self {
        LatentEngine {
            bundle,
            mode: EngineMode::OffPathEvaluation,
        }
    }

    pub fn bundle(&self) -> &WeightBundle {
        &self.bundle
    }

    pub fn mode(&self) -> &EngineMode {
        &self.mode
    }

    pub fn reasoner(&self) -> RecurrentReasoner<'_> {
        RecurrentReasoner::new(&self.bundle)
    }

    /// Encode pretrained semantic text blocks (`K x d_sem` from `bge-small-en-v1.5` / `bison-1` /
    /// Gemma 4 31B) into a single `d_z` source vector via residual MLP + multi-head attentive
    /// pooling (exact parity with `model/architecture.py::ZStarModel.encode_source_blocks`).
    pub fn encode_source_blocks(
        &self,
        semantic_blocks: &[Vec<f32>],
    ) -> Result<Vec<f32>, LatentError> {
        if semantic_blocks.is_empty() {
            return Err(LatentError::TensorShape {
                detail: "encode_source_blocks requires at least one semantic block".to_owned(),
            });
        }
        let spec = self.bundle.spec();
        let w1 = self.bundle.tensor("src.blk1.w")?;
        let b1 = self.bundle.tensor("src.blk1.b")?;
        let w2 = self.bundle.tensor("src.blk2.w")?;
        let b2 = self.bundle.tensor("src.blk2.b")?;
        let ln_blk_g = self.bundle.tensor("src.ln_blk.gamma")?;
        let ln_blk_b = self.bundle.tensor("src.ln_blk.beta")?;
        let pool_q = self.bundle.tensor("src.pool_q")?;
        let wk_w = self.bundle.tensor("src.wk.w")?;
        let wk_b = self.bundle.tensor("src.wk.b")?;
        let wv_w = self.bundle.tensor("src.wv.w")?;
        let wv_b = self.bundle.tensor("src.wv.b")?;
        let wo_w = self.bundle.tensor("src.wo.w")?;
        let wo_b = self.bundle.tensor("src.wo.b")?;
        let ln_out_g = self.bundle.tensor("src.ln_out.gamma")?;
        let ln_out_b = self.bundle.tensor("src.ln_out.beta")?;

        let mut keys = Vec::with_capacity(semantic_blocks.len());
        let mut values = Vec::with_capacity(semantic_blocks.len());
        for (idx, blk) in semantic_blocks.iter().enumerate() {
            if blk.len() != spec.d_sem {
                return Err(LatentError::TensorShape {
                    detail: format!(
                        "semantic_blocks[{idx}] len {} != spec.d_sem {}",
                        blk.len(),
                        spec.d_sem
                    ),
                });
            }
            check_finite(blk, "semantic_block")?;
            let h1 = gelu(&linear(blk, w1, b1)?);
            let h2 = linear(&h1, w2, b2)?;
            let u = layer_norm(&h2, ln_blk_g, ln_blk_b, LAYER_NORM_EPS)?;
            keys.push(linear(&u, wk_w, wk_b)?);
            values.push(linear(&u, wv_w, wv_b)?);
        }

        let pooled = multi_head_attend(pool_q, &keys, &values, spec.num_heads)?;
        let out_proj = linear(&pooled, wo_w, wo_b)?;
        layer_norm(&out_proj, ln_out_g, ln_out_b, LAYER_NORM_EPS)
    }

    /// Encode ANY sealed [`PermittedAssertion`] + [`PermittedCoverageSummary`] losslessly through
    /// its dedicated orthogonal typed ingress encoder (`enc.book`, `enc.s1`, `enc.cash`, `enc.exec`,
    /// `enc.ref`) modulated by `enc.prov` FiLM -> `(u_t in R^{d_z}, Option<quoted_mid in R>)`!
    ///
    /// Uses `prev_quoted_mid` (from `SubjectFilterState`) to compute scale-invariant signed price
    /// innovations `asinh(price - anchor)` on `enc.book` and `enc.ref` (`ReferenceQuote`), so
    /// high-frequency basis-point shocks on `$90k` assets carry full signal instead of drowning in
    /// `asinh(90000)`.
    pub fn encode_assertion_embedding(
        &self,
        assertion: &PermittedAssertion,
        coverage: &PermittedCoverageSummary,
        prev_quoted_mid: Option<f32>,
    ) -> Result<(Vec<f32>, Option<f32>), LatentError> {
        let spec = self.bundle.spec();
        let (u_payload, quoted_mid) = match assertion.content() {
            AssertionContent::OrderBookSnapshot { bids, asks, .. } => {
                let best_bid = bids
                    .first()
                    .map(|&(p, _)| exact_rat_to_f32(p))
                    .transpose()?;
                let best_ask = asks
                    .first()
                    .map(|&(p, _)| exact_rat_to_f32(p))
                    .transpose()?;
                let mid = match (best_bid, best_ask) {
                    (Some(b), Some(a)) => Some(0.5 * (b + a)),
                    (Some(b), None) => Some(b),
                    (None, Some(a)) => Some(a),
                    (None, None) => None,
                };
                let anchor = match prev_quoted_mid {
                    Some(prev) if prev.is_finite() => prev,
                    Some(_) | None => match mid {
                        Some(m) if m.is_finite() => m,
                        Some(_) | None => 0.0,
                    },
                };
                let mut tokens: Vec<[f32; 6]> =
                    Vec::with_capacity((bids.len() + asks.len()).max(1));
                for (rank, &(p, s)) in bids.iter().enumerate() {
                    let pf = exact_rat_to_f32(p)?;
                    let sf = exact_rat_to_f32(s)?.max(0.0);
                    tokens.push([
                        1.0,
                        pf.asinh(),
                        (pf - anchor).asinh(),
                        (1.0 + sf).ln(),
                        (1.0 + usize_to_f32(rank)).ln(),
                        0.0,
                    ]);
                }
                for (rank, &(p, s)) in asks.iter().enumerate() {
                    let pf = exact_rat_to_f32(p)?;
                    let sf = exact_rat_to_f32(s)?.max(0.0);
                    tokens.push([
                        -1.0,
                        pf.asinh(),
                        (pf - anchor).asinh(),
                        (1.0 + sf).ln(),
                        (1.0 + usize_to_f32(rank)).ln(),
                        0.0,
                    ]);
                }
                if tokens.is_empty() {
                    tokens.push([0.0; 6]);
                }
                (self.encode_book_tokens(&tokens)?, mid)
            }
            AssertionContent::OrderBookLevel { side, price, size } => {
                let pf = exact_rat_to_f32(*price)?;
                let sf = exact_rat_to_f32(*size)?.max(0.0);
                let side_sign = match side {
                    BookSide::Bid => 1.0,
                    BookSide::Ask => -1.0,
                };
                let anchor = match prev_quoted_mid {
                    Some(prev) if prev.is_finite() => prev,
                    Some(_) | None => pf,
                };
                let tok = [[
                    side_sign,
                    pf.asinh(),
                    (pf - anchor).asinh(),
                    (1.0 + sf).ln(),
                    0.0,
                    0.0,
                ]];
                (self.encode_book_tokens(&tok)?, Some(pf))
            }
            AssertionContent::TradePrint {
                price,
                size,
                aggressor_side,
            } => {
                let pf = exact_rat_to_f32(*price)?;
                let sf = exact_rat_to_f32(*size)?.max(0.0);
                let side_sign = match aggressor_side {
                    Some(TradeSide::Buy) => 1.0,
                    Some(TradeSide::Sell) => -1.0,
                    None => 0.0,
                };
                let anchor = match prev_quoted_mid {
                    Some(prev) if prev.is_finite() => prev,
                    Some(_) | None => pf,
                };
                let tok = [[
                    side_sign,
                    pf.asinh(),
                    (pf - anchor).asinh(),
                    (1.0 + sf).ln(),
                    0.0,
                    1.0,
                ]];
                (self.encode_book_tokens(&tok)?, Some(pf))
            }
            AssertionContent::SystemOneReply { .. } => {
                let (_q_dig, reply) = RecordedModelReply::from_system_one_assertion(assertion)?;
                let abst = exact_rat_to_f32(reply.abstention_mass())?.max(0.0);
                let grid = reply.probability_grid();
                let k_log = (1.0 + usize_to_f32(grid.len())).ln();
                let mut tokens: Vec<[f32; 4]> = Vec::with_capacity(grid.len().max(1));
                for &p_rat in grid {
                    let pf = exact_rat_to_f32(p_rat)?.max(0.0);
                    let ent = if pf > 0.0 { -pf * pf.ln() } else { 0.0 };
                    tokens.push([pf, ent, abst, k_log]);
                }
                if tokens.is_empty() {
                    tokens.push([0.0, 0.0, abst, 0.0]);
                }
                (self.encode_s1_tokens(&tokens)?, None)
            }
            AssertionContent::Scalar(AnswerValue::Distribution(entries)) => {
                let k_log = (1.0 + usize_to_f32(entries.len())).ln();
                let mut tokens: Vec<[f32; 4]> = Vec::with_capacity(entries.len().max(1));
                let mut first_p = None;
                for (idx, (_, p_rat)) in entries.iter().enumerate() {
                    let pf = exact_rat_to_f32(*p_rat)?.max(0.0);
                    if idx == 0 {
                        first_p = Some(pf);
                    }
                    let ent = if pf > 0.0 { -pf * pf.ln() } else { 0.0 };
                    tokens.push([pf, ent, 0.0, k_log]);
                }
                if tokens.is_empty() {
                    tokens.push([0.0; 4]);
                }
                (self.encode_s1_tokens(&tokens)?, first_p)
            }
            AssertionContent::CashCompletion { payout_vector, .. } => {
                (self.encode_cash_set(payout_vector)?, None)
            }
            AssertionContent::Scalar(AnswerValue::CashCompletionVector(vals)) => {
                (self.encode_cash_set(vals)?, None)
            }
            AssertionContent::AccountStatement {
                free_cash,
                reserved_cash,
                ..
            } => {
                let fc = exact_rat_to_f32(*free_cash)?;
                let rc = exact_rat_to_f32(*reserved_cash)?;
                let tot = fc.max(0.0) + rc.max(0.0);
                let free_ratio = if tot > 0.0 { fc.max(0.0) / tot } else { 0.0 };
                let x = [1.0, 0.0, 0.0, fc.asinh(), rc.asinh(), free_ratio, 0.0, 0.0];
                (self.encode_exec_vec(&x)?, None)
            }
            AssertionContent::OrderEvent {
                limit_price,
                requested_qty,
                filled_qty,
                remaining_qty,
                ..
            } => {
                let lp = exact_rat_to_f32(*limit_price)?;
                let rq = exact_rat_to_f32(*requested_qty)?.max(0.0);
                let fq = exact_rat_to_f32(*filled_qty)?.max(0.0);
                let rem = exact_rat_to_f32(*remaining_qty)?.max(0.0);
                let fill_ratio = if rq > 0.0 { fq / rq } else { 0.0 };
                let rem_ratio = if rq > 0.0 { rem / rq } else { 0.0 };
                let x = [
                    0.0,
                    1.0,
                    0.0,
                    lp.asinh(),
                    (1.0 + rq).ln(),
                    fill_ratio,
                    rem_ratio,
                    (1.0 + fq).ln(),
                ];
                (self.encode_exec_vec(&x)?, None)
            }
            AssertionContent::FillPosting {
                fill_price,
                fill_qty,
                fee_charged,
                balance_delta,
                ..
            } => {
                let fp = exact_rat_to_f32(*fill_price)?;
                let fq = exact_rat_to_f32(*fill_qty)?.max(0.0);
                let fee = exact_rat_to_f32(*fee_charged)?;
                let bd = exact_rat_to_f32(*balance_delta)?;
                let notional = fp.abs() * fq;
                let fee_rate = if notional > 0.0 { fee / notional } else { 0.0 };
                let x = [
                    0.0,
                    0.0,
                    1.0,
                    fp.asinh(),
                    (1.0 + fq).ln(),
                    fee.asinh(),
                    fee_rate.asinh(),
                    bd.asinh(),
                ];
                (self.encode_exec_vec(&x)?, None)
            }
            AssertionContent::Scalar(val) => {
                let (x, mid) = match val {
                    AnswerValue::Boolean(b) => {
                        let v = if *b { 1.0 } else { 0.0 };
                        ([1.0, 0.0, 0.0, 0.0, 0.0, 0.0, v, 1.0, 0.0, 0.0], Some(v))
                    }
                    AnswerValue::GradedRational { value, .. } => {
                        let vf = exact_rat_to_f32(*value)?;
                        (
                            [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, vf.asinh(), 0.0, 0.0, 0.0],
                            Some(vf),
                        )
                    }
                    AnswerValue::Instant(_) => {
                        ([1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0], None)
                    }
                    AnswerValue::Symbol { token, .. } => (
                        [
                            1.0,
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                            (1.0 + usize_to_f32(token.len())).ln(),
                        ],
                        None,
                    ),
                    AnswerValue::CashCompletionVector(_) | AnswerValue::Distribution(_) => {
                        unreachable!("handled by dedicated enc.cash / enc.s1 arms above")
                    }
                };
                (self.encode_ref_vec(&x)?, mid)
            }
            AssertionContent::Settlement {
                is_preliminary,
                payout,
                ..
            } => {
                let pf = exact_rat_to_f32(*payout)?;
                let prelim_v = match is_preliminary {
                    Some(false) => 1.0,
                    Some(true) => -1.0,
                    None => 0.0,
                };
                let x = [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, pf.asinh(), 0.0, prelim_v, 0.0];
                (self.encode_ref_vec(&x)?, Some(pf))
            }
            AssertionContent::ReferenceQuote { value, .. } => {
                let vf = exact_rat_to_f32(*value)?;
                let (innov_asinh, rel_ret_asinh, has_prev) = match prev_quoted_mid {
                    Some(prev) if prev.is_finite() => {
                        let dv = vf - prev;
                        let rel = if prev.abs() > 0.0 {
                            dv / prev.abs()
                        } else {
                            0.0
                        };
                        (dv.asinh(), rel.asinh(), 1.0)
                    }
                    Some(_) | None => (0.0, 0.0, 0.0),
                };
                let x = [
                    0.0,
                    0.0,
                    1.0,
                    0.0,
                    0.0,
                    0.0,
                    vf.asinh(),
                    innov_asinh,
                    rel_ret_asinh,
                    has_prev,
                ];
                (self.encode_ref_vec(&x)?, Some(vf))
            }
            AssertionContent::CoverageUpdate { checkpoint, .. } => {
                let whole = if checkpoint.licenses_whole { 1.0 } else { -1.0 };
                let breaks = (1.0 + crate::math::u64_to_f32(checkpoint.breaks)).ln();
                let x = [0.0, 0.0, 0.0, 1.0, 0.0, 0.0, whole, breaks, 0.0, 0.0];
                (self.encode_ref_vec(&x)?, None)
            }
            AssertionContent::ClockBridgeUpdate {
                min_offset_ns,
                max_offset_ns,
                ..
            } => {
                let width_s = (i128_to_f32(max_offset_ns - min_offset_ns) / 1e9).max(0.0);
                let x = [
                    0.0,
                    0.0,
                    0.0,
                    0.0,
                    1.0,
                    0.0,
                    (1.0 + width_s).ln(),
                    0.0,
                    0.0,
                    0.0,
                ];
                (self.encode_ref_vec(&x)?, None)
            }
            AssertionContent::Trigger { .. } => {
                let x = [0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.25, 0.0, 0.0, 0.0];
                (self.encode_ref_vec(&x)?, None)
            }
            AssertionContent::StructuredSchema {
                canonical_bytes, ..
            } => {
                let x = [
                    0.0,
                    0.0,
                    0.0,
                    0.0,
                    0.0,
                    1.0,
                    0.5,
                    (1.0 + usize_to_f32(canonical_bytes.len())).ln(),
                    0.0,
                    0.0,
                ];
                (self.encode_ref_vec(&x)?, None)
            }
            AssertionContent::SourceBindingAdmission { .. } => {
                let x = [0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 0.0];
                (self.encode_ref_vec(&x)?, None)
            }
            AssertionContent::SourceWithdrawal { .. } => {
                let x = [0.0, 0.0, 0.0, 0.0, 0.0, 1.0, -1.0, 0.0, 0.0, 0.0];
                (self.encode_ref_vec(&x)?, None)
            }
            AssertionContent::LawFamilyAtomBound {
                max_prob_in_admitted_family,
                ..
            } => {
                let p = exact_rat_to_f32(*max_prob_in_admitted_family)?;
                let x = [0.0, 0.0, 0.0, 0.0, 0.0, 1.0, p, 1.0, 0.0, 0.0];
                (self.encode_ref_vec(&x)?, None)
            }
            AssertionContent::ExactCoreVerdict {
                verified_lower_bound,
                verified_upper_bound,
                witness_payout_vector,
                ..
            } => {
                if !witness_payout_vector.is_empty() {
                    (self.encode_cash_set(witness_payout_vector)?, None)
                } else {
                    let mut bounds = Vec::new();
                    if let Some(lo) = verified_lower_bound {
                        bounds.push(*lo);
                    }
                    if let Some(hi) = verified_upper_bound {
                        bounds.push(*hi);
                    }
                    (self.encode_cash_set(&bounds)?, None)
                }
            }
            AssertionContent::WeightActivationAuthorization { .. }
            | AssertionContent::TransformAttestation { .. }
            | AssertionContent::ForecastIssuance { .. } => {
                let x = [0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0];
                (self.encode_ref_vec(&x)?, None)
            }
        };

        // Orthogonal Provenance, Force, Stratum & Coverage FiLM modulation (`enc.prov.*`):
        let mut p_vec = [0.0f32; 8];
        p_vec[0] = match assertion.force() {
            AssertionForce::Constitutive => 1.0,
            AssertionForce::Reportive => -1.0,
        };
        match assertion.stratum() {
            ProvenanceStratum::RecordObs => p_vec[1] = 1.0,
            ProvenanceStratum::CorpusDecl => p_vec[2] = 1.0,
            ProvenanceStratum::DefEq => p_vec[3] = 1.0,
            ProvenanceStratum::NormConseq => p_vec[4] = 1.0,
            ProvenanceStratum::QueryHyp => {}
        }
        let n_streams = coverage.streams.len();
        if n_streams > 0 {
            let attested = coverage
                .streams
                .iter()
                .filter(|s| s.has_attested_basis)
                .count();
            let whole = coverage
                .streams
                .iter()
                .filter(|s| s.licensed_checkpoints.iter().any(|c| c.licenses_whole))
                .count();
            p_vec[5] = usize_to_f32(attested) / usize_to_f32(n_streams);
            p_vec[6] = usize_to_f32(whole) / usize_to_f32(n_streams);
            p_vec[7] = (1.0 + usize_to_f32(n_streams)).ln();
        }
        let gamma = tanh_vec(&linear(
            &p_vec,
            self.bundle.tensor("enc.prov.gw")?,
            self.bundle.tensor("enc.prov.gb")?,
        )?);
        let beta = linear(
            &p_vec,
            self.bundle.tensor("enc.prov.bw")?,
            self.bundle.tensor("enc.prov.bb")?,
        )?;
        let mut u_t = Vec::with_capacity(spec.d_z);
        for i in 0..spec.d_z {
            u_t.push(u_payload[i] * (1.0 + gamma[i]) + beta[i]);
        }
        Ok((u_t, quoted_mid))
    }

    fn encode_book_tokens(&self, tokens: &[[f32; 6]]) -> Result<Vec<f32>, LatentError> {
        let w1 = self.bundle.tensor("enc.book.w1")?;
        let b1 = self.bundle.tensor("enc.book.b1")?;
        let pool_q = self.bundle.tensor("enc.book.pool_q")?;
        let wo = self.bundle.tensor("enc.book.wo")?;
        let bo = self.bundle.tensor("enc.book.bo")?;
        let mut hs = Vec::with_capacity(tokens.len());
        for tok in tokens {
            hs.push(gelu(&linear(tok, w1, b1)?));
        }
        let pooled = multi_head_attend(pool_q, &hs, &hs, self.bundle.spec().num_heads)?;
        linear(&pooled, wo, bo)
    }

    fn encode_s1_tokens(&self, tokens: &[[f32; 4]]) -> Result<Vec<f32>, LatentError> {
        let w1 = self.bundle.tensor("enc.s1.w1")?;
        let b1 = self.bundle.tensor("enc.s1.b1")?;
        let pool_q = self.bundle.tensor("enc.s1.pool_q")?;
        let wo = self.bundle.tensor("enc.s1.wo")?;
        let bo = self.bundle.tensor("enc.s1.bo")?;
        let mut hs = Vec::with_capacity(tokens.len());
        for tok in tokens {
            hs.push(gelu(&linear(tok, w1, b1)?));
        }
        let pooled = multi_head_attend(pool_q, &hs, &hs, self.bundle.spec().num_heads)?;
        linear(&pooled, wo, bo)
    }

    fn encode_cash_set(&self, vals: &[ExactRat]) -> Result<Vec<f32>, LatentError> {
        let w1 = self.bundle.tensor("enc.cash.w1")?;
        let b1 = self.bundle.tensor("enc.cash.b1")?;
        let pool_q = self.bundle.tensor("enc.cash.pool_q")?;
        let wo = self.bundle.tensor("enc.cash.wo")?;
        let bo = self.bundle.tensor("enc.cash.bo")?;
        let mut tokens: Vec<[f32; 3]> = Vec::with_capacity(vals.len().max(1));
        if vals.is_empty() {
            tokens.push([0.0; 3]);
        } else {
            let mut floats = Vec::with_capacity(vals.len());
            let mut sum = 0.0f32;
            for &r in vals {
                let vf = exact_rat_to_f32(r)?;
                sum += vf;
                floats.push(vf);
            }
            let mean = sum / usize_to_f32(floats.len());
            let n_log = (1.0 + usize_to_f32(floats.len())).ln();
            for vf in floats {
                tokens.push([vf.asinh(), (vf - mean).asinh(), n_log]);
            }
        }
        let mut hs = Vec::with_capacity(tokens.len());
        for tok in &tokens {
            hs.push(gelu(&linear(tok, w1, b1)?));
        }
        let pooled = multi_head_attend(pool_q, &hs, &hs, self.bundle.spec().num_heads)?;
        linear(&pooled, wo, bo)
    }

    fn encode_exec_vec(&self, x: &[f32; 8]) -> Result<Vec<f32>, LatentError> {
        let h = gelu(&linear(
            x,
            self.bundle.tensor("enc.exec.w1")?,
            self.bundle.tensor("enc.exec.b1")?,
        )?);
        linear(
            &h,
            self.bundle.tensor("enc.exec.w2")?,
            self.bundle.tensor("enc.exec.b2")?,
        )
    }

    fn encode_ref_vec(&self, x: &[f32; 10]) -> Result<Vec<f32>, LatentError> {
        let h = gelu(&linear(
            x,
            self.bundle.tensor("enc.ref.w1")?,
            self.bundle.tensor("enc.ref.b1")?,
        )?);
        linear(
            &h,
            self.bundle.tensor("enc.ref.w2")?,
            self.bundle.tensor("enc.ref.b2")?,
        )
    }

    /// Private inner admission helper invoked ONLY after [`Self::admit_source_bound`] verifies
    /// LCF-sealed [`BoundSemanticBlocks`] and functional transform uniqueness in `CorpusState`.
    fn admit_source_inner(
        &self,
        state: &mut LatentState,
        binding: SourceVersionBinding,
        raw_bytes: Vec<u8>,
        semantic_blocks: Vec<Vec<f32>>,
    ) -> Result<Digest, LatentError> {
        let digest = state.corpus.payloads.admit(raw_bytes)?;
        if binding.payload_digest != digest {
            return Err(LatentError::DigestMismatch {
                expected: binding.payload_digest,
                actual: digest,
            });
        }
        let vec_z = self.encode_source_blocks(&semantic_blocks)?;
        let contrib = compute_entity_monoid_contrib(&self.bundle, &vec_z)?;
        let binding_id = binding.id.clone();
        state
            .corpus
            .bindings
            .upsert(binding, &state.corpus.payloads)?;
        state.corpus.encoded.insert(
            binding_id.clone(),
            EncodedSource {
                binding_id: binding_id.clone(),
                payload_digest: digest,
                semantic_blocks,
                vec_z,
            },
        );
        state
            .induced_bank
            .upsert_source(binding_id.clone(), contrib)?;
        state.workspace.insert_checked(WorkspaceFact {
            fact_id: format!(
                "corpus:{}/{}/{}",
                binding_id.authority, binding_id.source_key, binding_id.version_id
            ),
            stratum: ProvenanceStratum::CorpusDecl,
            payload_digest: digest,
            source_strata: vec![ProvenanceStratum::CorpusDecl],
        })?;
        Ok(digest)
    }

    /// Admit a governing source payload with LCF-sealed [`BoundSemanticBlocks`]
    /// (`sierra-centre-a399a10.md` §2: verifies payload digest, block digest, AND enforces
    /// `(encoder_digest, payload_digest) -> output_blocks_digest` uniqueness inside `CorpusState`!).
    pub fn admit_source_bound(
        &self,
        state: &mut LatentState,
        binding: SourceVersionBinding,
        raw_bytes: Vec<u8>,
        bound_blocks: BoundSemanticBlocks,
    ) -> Result<Digest, LatentError> {
        let actual_digest = Digest::of(&raw_bytes);
        bound_blocks.verify_for_payload(actual_digest)?;
        state.corpus.verify_and_record_transform(
            bound_blocks.encoder_digest(),
            actual_digest,
            bound_blocks.output_blocks_digest(),
        )?;
        self.admit_source_inner(state, binding, raw_bytes, bound_blocks.blocks)
    }

    /// Evaluate the bundle's OWN learned dynamics uncertainty head `dyn.hidden -> dyn.logvar`
    /// (`softplus`, strictly `> 0`, finite — ZERO hardcoded variance constants or arbitrary clamps!).
    fn learned_dynamics_variance(
        &self,
        z_subj: &[f32],
        market_factor: &[f32],
        horizon_log1p: f32,
    ) -> Result<Vec<f32>, LatentError> {
        let spec = self.bundle.spec();
        let mut inp = Vec::with_capacity(spec.d_z + spec.d_g + spec.d_act + spec.d_exog + 1);
        inp.extend_from_slice(z_subj);
        inp.extend_from_slice(market_factor);
        inp.resize(spec.d_z + spec.d_g + spec.d_act + spec.d_exog, 0.0f32);
        inp.push(horizon_log1p);
        let hidden = gelu(&linear(
            &inp,
            self.bundle.tensor("dyn.hidden.w")?,
            self.bundle.tensor("dyn.hidden.b")?,
        )?);
        let raw_logvar = linear(
            &hidden,
            self.bundle.tensor("dyn.logvar.w")?,
            self.bundle.tensor("dyn.logvar.b")?,
        )?;
        Ok(raw_logvar.into_iter().map(softplus_scalar).collect())
    }

    /// **Minute-one semantic initialization (`Latent.lean:466` `initSubjectFromMeaning`):**
    /// Positions a newly listed contract inside `F_t` directly from its governing text (`S_t`)
    /// and learned cross-entity attention `xent.*` over all co-active sources & subjects BEFORE
    /// its first trade prints!
    pub fn init_subject_from_meaning(
        &self,
        state: &mut LatentState,
        subject: SubjectId,
        governing_source: &WriterScopedSourceId,
    ) -> Result<(), LatentError> {
        let spec = self.bundle.spec();
        let Some(enc) = state.corpus.encoded.get(governing_source) else {
            return Err(LatentError::QueryError {
                detail: format!(
                    "init_subject_from_meaning: source {}/{}/{} not admitted",
                    governing_source.authority,
                    governing_source.source_key,
                    governing_source.version_id
                ),
            });
        };
        let s_new = enc.vec_z.clone();
        let (c_rel, _) = cross_entity_attend_induced(
            &self.bundle,
            state,
            &s_new,
            Some(governing_source),
            Some(&subject),
        )?;

        let mut inp = Vec::with_capacity(2 * spec.d_z + spec.d_g);
        inp.extend_from_slice(&s_new);
        inp.extend_from_slice(&c_rel);
        inp.extend_from_slice(&state.streams.market_factor);
        let f_init = tanh_vec(&linear(
            &inp,
            self.bundle.tensor("init.w1")?,
            self.bundle.tensor("init.b1")?,
        )?);

        let init_var =
            self.learned_dynamics_variance(&f_init, &state.streams.market_factor, 0.0)?;
        let subj_contrib = compute_entity_monoid_contrib(&self.bundle, &f_init)?;
        state
            .corpus
            .link_subject_source(subject.clone(), governing_source.clone())?;
        state.streams.subjects.insert(
            subject.clone(),
            SubjectFilterState {
                latent: f_init,
                uncertainty_var: init_var,
                last_instant: None,
                last_quoted_mid: None,
                initialized_from_meaning: true,
                update_count: 0,
            },
        );
        state.induced_bank.upsert_subject(subject, subj_contrib)?;
        Ok(())
    }

    /// **Step `z_t` by one sealed [`PermittedAssertion`] (`Latent.lean:272` `LatentSystem.step`):**
    /// Encodes the assertion losslessly through its dedicated orthogonal typed encoder + `enc.prov`
    /// FiLM (`u_t in R^{d_z}`), attends live across all co-active sources & sibling subjects via
    /// `xent.*` (`c_rel in R^{d_z}`), and advances the continuous-time neural SSM + shared factor
    /// `g_t` with bridge-exact clock-interval uncertainty propagation!
    pub fn step_assertion(
        &self,
        state: &mut LatentState,
        assertion: &PermittedAssertion,
        coverage: &PermittedCoverageSummary,
        clock_bridges: &[ClockBridge],
    ) -> Result<(), LatentError> {
        if assertion.stratum() == ProvenanceStratum::QueryHyp {
            return Err(LatentError::StratumViolation {
                detail: "QueryHyp assertion cannot step persistent LatentState".to_owned(),
            });
        }
        // Apply chronological source withdrawal right at its permitted step if present in corpus!
        if let AssertionContent::SourceWithdrawal {
            authority,
            source_key,
            version_id,
            reason,
        } = assertion.content()
        {
            let sid = WriterScopedSourceId::new(authority, source_key, version_id);
            if state.corpus.bindings.get(&sid).is_some() {
                state.corpus.bindings.withdraw(
                    &sid,
                    assertion.exposed_at_permitted_step(),
                    reason,
                )?;
                state.induced_bank.remove_source(&sid)?;
            }
        }
        let spec = self.bundle.spec();

        // If this subject has an admitted governing source and has not been initialized yet,
        // initialize it from meaning first!
        if !state.streams.subjects.contains_key(assertion.subject()) {
            let linked_source = state
                .corpus
                .subject_sources
                .get(assertion.subject())
                .and_then(|set| set.iter().next())
                .cloned();
            if let Some(src_id) = linked_source {
                self.init_subject_from_meaning(state, assertion.subject().clone(), &src_id)?;
            } else {
                let zero_z = vec![0.0f32; spec.d_z];
                let init_var =
                    self.learned_dynamics_variance(&zero_z, &state.streams.market_factor, 0.0)?;
                let zero_contrib = compute_entity_monoid_contrib(&self.bundle, &zero_z)?;
                state.streams.subjects.insert(
                    assertion.subject().clone(),
                    SubjectFilterState {
                        latent: zero_z,
                        uncertainty_var: init_var,
                        last_instant: None,
                        last_quoted_mid: None,
                        initialized_from_meaning: false,
                        update_count: 0,
                    },
                );
                state
                    .induced_bank
                    .upsert_subject(assertion.subject().clone(), zero_contrib)?;
            }
        }

        let prev_subject = state
            .streams
            .subjects
            .get(assertion.subject())
            .expect("subject initialized above")
            .clone();

        let (u_t, quoted_mid) =
            self.encode_assertion_embedding(assertion, coverage, prev_subject.last_quoted_mid)?;

        let (tau, sigma_dt) = elapsed_tau_and_sigma(
            prev_subject.last_instant.as_ref(),
            assertion.permitted_source_instant(),
            clock_bridges,
        );

        let lambda = softplus(self.bundle.tensor("ssm.log_lambda")?);
        let mut f_decayed = Vec::with_capacity(spec.d_z);
        for i in 0..spec.d_z {
            f_decayed.push((-lambda[i] * tau).exp() * prev_subject.latent[i]);
        }

        // Live O(M * d_z) induced cross-entity attention `c_rel` over ALL co-active sources & sibling subjects!
        let (c_rel, _) = cross_entity_attend_induced(
            &self.bundle,
            state,
            &f_decayed,
            None,
            Some(assertion.subject()),
        )?;

        let mut ssm_inp = Vec::with_capacity(3 * spec.d_z + spec.d_g + 2);
        ssm_inp.extend_from_slice(&f_decayed);
        ssm_inp.extend_from_slice(&c_rel);
        ssm_inp.extend_from_slice(&u_t);
        ssm_inp.extend_from_slice(&state.streams.market_factor);
        ssm_inp.push(tau);
        ssm_inp.push(sigma_dt);

        let gate = sigmoid(&linear(
            &ssm_inp,
            self.bundle.tensor("ssm.gate.w")?,
            self.bundle.tensor("ssm.gate.b")?,
        )?);
        let cand = tanh_vec(&linear(
            &ssm_inp,
            self.bundle.tensor("ssm.cand.w")?,
            self.bundle.tensor("ssm.cand.b")?,
        )?);

        let mut f_next = Vec::with_capacity(spec.d_z);
        let mut delta_f = Vec::with_capacity(spec.d_z);
        for i in 0..spec.d_z {
            let next_v = (1.0 - gate[i]) * f_decayed[i] + gate[i] * cand[i];
            f_next.push(next_v);
            delta_f.push(next_v - prev_subject.latent[i]);
        }

        // Update shared multi-venue market-factor summary `g_t`!
        let (tau_g, _) = elapsed_tau_and_sigma(
            state.streams.last_global_instant.as_ref(),
            assertion.permitted_source_instant(),
            clock_bridges,
        );
        let lambda_g = softplus(self.bundle.tensor("ssm.g_log_lambda")?);
        let g_upd = tanh_vec(&linear(
            &delta_f,
            self.bundle.tensor("ssm.f_to_g.w")?,
            self.bundle.tensor("ssm.f_to_g.b")?,
        )?);
        let mut g_gate_inp = Vec::with_capacity(spec.d_g + spec.d_z);
        g_gate_inp.extend_from_slice(&state.streams.market_factor);
        g_gate_inp.extend_from_slice(&u_t);
        let g_gate = sigmoid(&linear(
            &g_gate_inp,
            self.bundle.tensor("ssm.g_gate.w")?,
            self.bundle.tensor("ssm.g_gate.b")?,
        )?);
        for i in 0..spec.d_g {
            let g_dec = (-lambda_g[i] * tau_g).exp() * state.streams.market_factor[i];
            state.streams.market_factor[i] = (g_dec + g_upd[i] * g_gate[i]).tanh();
        }

        let pred_var =
            self.learned_dynamics_variance(&f_next, &state.streams.market_factor, tau + sigma_dt)?;
        let mut var_next = Vec::with_capacity(spec.d_z);
        for i in 0..spec.d_z {
            var_next
                .push((1.0 - gate[i]) * prev_subject.uncertainty_var[i] + gate[i] * pred_var[i]);
        }
        if let Some(inst) = assertion.permitted_source_instant() {
            state.streams.last_global_instant = Some(inst.clone());
        }

        let next_contrib = compute_entity_monoid_contrib(&self.bundle, &f_next)?;
        let updated_subject = SubjectFilterState {
            latent: f_next,
            uncertainty_var: var_next,
            last_instant: assertion
                .permitted_source_instant()
                .cloned()
                .or(prev_subject.last_instant),
            last_quoted_mid: quoted_mid.or(prev_subject.last_quoted_mid),
            initialized_from_meaning: prev_subject.initialized_from_meaning,
            update_count: prev_subject.update_count + 1,
        };
        state
            .streams
            .subjects
            .insert(assertion.subject().clone(), updated_subject);
        state
            .induced_bank
            .upsert_subject(assertion.subject().clone(), next_contrib)?;

        state.permitted_step = assertion.exposed_at_permitted_step();
        state.active_coverage = coverage.clone();
        let fact_digest = match assertion.content() {
            AssertionContent::SystemOneReply { reply_digest, .. } => *reply_digest,
            AssertionContent::SourceBindingAdmission { payload_digest, .. }
            | AssertionContent::Trigger { payload_digest, .. } => *payload_digest,
            AssertionContent::AccountStatement {
                statement_digest, ..
            } => *statement_digest,
            AssertionContent::ExactCoreVerdict {
                proposal_digest, ..
            } => *proposal_digest,
            AssertionContent::Scalar(_)
            | AssertionContent::CashCompletion { .. }
            | AssertionContent::Settlement { .. }
            | AssertionContent::OrderBookLevel { .. }
            | AssertionContent::TradePrint { .. }
            | AssertionContent::CoverageUpdate { .. }
            | AssertionContent::ClockBridgeUpdate { .. }
            | AssertionContent::StructuredSchema { .. }
            | AssertionContent::WeightActivationAuthorization { .. }
            | AssertionContent::TransformAttestation { .. }
            | AssertionContent::SourceWithdrawal { .. }
            | AssertionContent::OrderBookSnapshot { .. }
            | AssertionContent::ReferenceQuote { .. }
            | AssertionContent::OrderEvent { .. }
            | AssertionContent::FillPosting { .. }
            | AssertionContent::ForecastIssuance { .. }
            | AssertionContent::LawFamilyAtomBound { .. } => {
                Digest::of(assertion.row_id().as_bytes())
            }
        };
        state.workspace.insert_checked(WorkspaceFact {
            fact_id: format!("obs:{}:{}", assertion.row_id(), assertion.projected_index()),
            stratum: assertion.stratum(),
            payload_digest: fact_digest,
            source_strata: vec![assertion.stratum()],
        })?;
        Ok(())
    }

    /// **Single live/replay delta transition (`step_view_delta`):** advances `state` strictly
    /// across one authenticated [`PermittedTransitionBatch`] emitted by `dataset::Fold`!
    pub fn step_view_delta(
        &self,
        state: &mut LatentState,
        batch: &PermittedTransitionBatch,
    ) -> Result<(), LatentError> {
        for entry in &batch.newly_visible {
            self.step_assertion(state, entry, &batch.coverage, &batch.clock_bridges)?;
        }
        state.permitted_step = batch.permitted_step;
        state.projection_digest = batch.projection_digest;
        state.active_coverage = batch.coverage.clone();
        Ok(())
    }

    /// **Unified chronological assimilation (`assimilate_view`, `sierra-centre-a399a10.md` §2):**
    /// Replays [`TimelineEvent`]s strictly at their own permitted steps — ZERO upfront bulk
    /// admission of future sources!
    pub fn assimilate_view(
        &self,
        term: &InformationTerm,
        initial_coverage: &PermittedCoverageSummary,
        initial_bridges: &[ClockBridge],
        timeline: &[TimelineEvent],
        final_permitted_step: u64,
        final_projection_digest: Digest,
    ) -> Result<LatentState, LatentError> {
        if term != self.bundle.information_term() {
            return Err(LatentError::InformationTermMismatch {
                detail: format!(
                    "timeline term {:?} != bundle term {:?}",
                    term,
                    self.bundle.information_term()
                ),
            });
        }
        let mut state = LatentState::empty(self.bundle.spec(), term.clone())?;
        let mut running_cov = initial_coverage.clone();
        let mut running_bridges = initial_bridges.to_vec();
        for ev in timeline {
            match ev {
                TimelineEvent::SourceAdmission {
                    binding,
                    raw_bytes,
                    bound_blocks,
                } => {
                    self.admit_source_bound(
                        &mut state,
                        binding.clone(),
                        raw_bytes.clone(),
                        bound_blocks.clone(),
                    )?;
                }
                TimelineEvent::SubjectSourceLink { subject, source_id } => {
                    self.init_subject_from_meaning(&mut state, subject.clone(), source_id)?;
                }
                TimelineEvent::Assertion(entry) => {
                    apply_causal_meta_transition(entry, &mut running_cov, &mut running_bridges);
                    self.step_assertion(&mut state, entry, &running_cov, &running_bridges)?;
                }
            }
        }
        state.permitted_step = final_permitted_step;
        state.projection_digest = final_projection_digest;
        state.active_coverage = running_cov;
        Ok(state)
    }

    /// **Assimilate an authenticated permitted assertion view (`Latent.lean:271`):**
    pub fn assimilate(
        &self,
        permitted_view: &PermittedAssertionView,
        initial_coverage: &PermittedCoverageSummary,
        initial_bridges: &[ClockBridge],
    ) -> Result<LatentState, LatentError> {
        let timeline: Vec<TimelineEvent> = permitted_view
            .entries()
            .iter()
            .cloned()
            .map(TimelineEvent::Assertion)
            .collect();
        self.assimilate_view(
            permitted_view.term(),
            initial_coverage,
            initial_bridges,
            &timeline,
            permitted_view.permitted_step(),
            permitted_view.projection_digest(),
        )
    }

    /// **Compile-time non-disturbing, LCF-sealed polymorphic read (`Latent.lean:273, 283, 510`):**
    pub fn read(
        &self,
        state: &LatentState,
        query: &LatentQuery,
        exact_override: Option<CheckedExactAnswer>,
        enclosure: &CheckedAnswerEnclosure,
    ) -> Result<ReadResult<LatentAnswer>, LatentError> {
        if enclosure.permitted_step() != state.permitted_step
            || enclosure.projection_digest() != state.projection_digest
        {
            return Err(LatentError::QueryError {
                detail: format!(
                    "CheckedAnswerEnclosure cut ({}, {}) does not match LatentState ({}, {})",
                    enclosure.permitted_step(),
                    enclosure.projection_digest(),
                    state.permitted_step,
                    state.projection_digest
                ),
            });
        }
        if let Some(ref ex) = exact_override {
            if ex.query_id() != query.query_id()
                || ex.permitted_step() != state.permitted_step
                || ex.projection_digest() != state.projection_digest
            {
                return Err(LatentError::QueryError {
                    detail: format!(
                        "CheckedExactAnswer binding ({}, {}, {}) does not match query/state ({}, {}, {})",
                        ex.query_id(),
                        ex.permitted_step(),
                        ex.projection_digest(),
                        query.query_id(),
                        state.permitted_step,
                        state.projection_digest
                    ),
                });
            }
            if !ex.answer().matches_query(query) {
                return Err(LatentError::QueryError {
                    detail: format!(
                        "CheckedExactAnswer variant does not match query `{}` answer family",
                        query.query_id()
                    ),
                });
            }
        }
        let raw_learned = self.read_raw_learned(state, query)?;
        Ok(govern_answer(enclosure, exact_override, raw_learned))
    }

    /// Open-vocabulary semantic multi-class scoring (`read.sem.{wq, wk}`):
    /// encodes each candidate's semantic blocks through `E_src` (`encode_source_blocks`) and
    /// computes scaled bilinear compatibility `<W_q [z_eff, g_t], W_k e(label_k)> / sqrt(d_z)` ->
    /// exact normalized `ExactRat` distribution summing strictly to `ExactRat::ONE`!
    pub fn score_semantic_distribution(
        &self,
        state: &LatentState,
        subject: &SubjectId,
        candidates: &[SemanticLabelCandidate],
    ) -> Result<Vec<(String, ExactRat)>, LatentError> {
        if candidates.is_empty() {
            return Err(LatentError::QueryError {
                detail: "SemanticDistribution requires at least one candidate".to_owned(),
            });
        }
        if candidates.len() == 1 {
            return Ok(vec![(candidates[0].label.clone(), ExactRat::ONE)]);
        }
        let spec = self.bundle.spec();
        let z_eff = contextualize_subject_latent(&self.bundle, state, subject)?;
        let mut zg = Vec::with_capacity(spec.d_z + spec.d_g);
        zg.extend_from_slice(&z_eff);
        zg.extend_from_slice(&state.streams.market_factor);
        let q = linear(
            &zg,
            self.bundle.tensor("read.sem.wq.w")?,
            self.bundle.tensor("read.sem.wq.b")?,
        )?;
        let wk_w = self.bundle.tensor("read.sem.wk.w")?;
        let wk_b = self.bundle.tensor("read.sem.wk.b")?;
        let scale = 1.0f32 / usize_to_f32(spec.d_z).sqrt();

        let mut logits = Vec::with_capacity(candidates.len());
        for cand in candidates {
            if cand.label.is_empty() {
                return Err(LatentError::QueryError {
                    detail: "SemanticDistribution candidate label cannot be empty".to_owned(),
                });
            }
            let lbl_z = self.encode_source_blocks(&cand.semantic_blocks)?;
            let k = linear(&lbl_z, wk_w, wk_b)?;
            let mut dot = 0.0f32;
            for j in 0..spec.d_z {
                dot += q[j] * k[j];
            }
            logits.push(dot * scale);
        }
        let probs = softmax(&logits)?;
        let mut out_entries = Vec::with_capacity(candidates.len());
        let mut acc = ExactRat::ZERO;
        for (idx, (cand, &pf)) in candidates.iter().zip(probs.iter()).enumerate() {
            if idx + 1 == candidates.len() {
                let rem = ExactRat::ONE.checked_sub(acc)?;
                out_entries.push((cand.label.clone(), rem));
            } else {
                let pr = f32_to_exact_rat(pf, 1_000_000)?.floor_on_grid(1_000_000)?;
                let capped = if acc.checked_add(pr)? > ExactRat::ONE {
                    ExactRat::ONE.checked_sub(acc)?
                } else {
                    pr
                };
                acc = acc.checked_add(capped)?;
                out_entries.push((cand.label.clone(), capped));
            }
        }
        Ok(out_entries)
    }

    /// Learned positive time-to-event / capital-occupancy horizon in seconds (`read.time` head):
    /// `delta_secs = expm1(softplus(read.time([z_eff, g_t]))) >= 0`.
    pub fn subject_time_horizon_secs(
        &self,
        state: &LatentState,
        subject: &SubjectId,
    ) -> Result<f32, LatentError> {
        let spec = self.bundle.spec();
        let z_eff = contextualize_subject_latent(&self.bundle, state, subject)?;
        let mut zg = Vec::with_capacity(spec.d_z + spec.d_g);
        zg.extend_from_slice(&z_eff);
        zg.extend_from_slice(&state.streams.market_factor);
        let out = linear(
            &zg,
            self.bundle.tensor("read.time.w")?,
            self.bundle.tensor("read.time.b")?,
        )?;
        let log1p_secs = softplus_scalar(out[0]);
        let secs = log1p_secs.exp_m1();
        if !secs.is_finite() || secs < 0.0 {
            return Err(LatentError::NonFiniteValue {
                detail: format!("non-finite or negative predicted time horizon: {secs}"),
            });
        }
        Ok(secs)
    }

    fn read_raw_learned(
        &self,
        state: &LatentState,
        query: &LatentQuery,
    ) -> Result<LatentAnswer, LatentError> {
        match query {
            LatentQuery::ScalarLeaf {
                question_id,
                subject,
                answer_type,
            } => {
                let ans = match answer_type {
                    AnswerType::Boolean => {
                        let p_yes = self.subject_probability_f32(state, subject)?;
                        AnswerValue::Boolean(p_yes >= 0.5)
                    }
                    AnswerType::GradedRational { unit } => {
                        let (lo, hi) = self.subject_cash_interval(state, subject)?;
                        let value = lo.checked_add(hi)?.checked_div(ExactRat::from_u64(2))?;
                        AnswerValue::GradedRational {
                            value,
                            unit: unit.clone(),
                        }
                    }
                    AnswerType::Instant => {
                        let Some(base_inst) = state
                            .streams
                            .subjects
                            .get(subject)
                            .and_then(|st| st.last_instant.as_ref())
                        else {
                            return Err(LatentError::QueryError {
                                detail: format!(
                                    "AnswerType::Instant requires an authenticated clock instant for subject `{}` (never fabricating epoch 0 on host `latent`)",
                                    subject.key
                                ),
                            });
                        };
                        let horizon_secs = self.subject_time_horizon_secs(state, subject)?;
                        let horizon_rat = f32_to_exact_rat(horizon_secs, 1_000_000)?;
                        let scaled = horizon_rat.checked_mul(ExactRat::from_u64(1_000_000_000))?;
                        let target_ns =
                            base_inst
                                .value_ns
                                .checked_add(scaled.num())
                                .ok_or_else(|| LatentError::NonFiniteValue {
                                    detail: "predicted Instant value_ns overflow".to_owned(),
                                })?;
                        AnswerValue::Instant(Instant {
                            domain: base_inst.domain.clone(),
                            value_ns: target_ns,
                            precision: base_inst.precision,
                        })
                    }
                    AnswerType::Symbol { vocabulary } => {
                        return Err(LatentError::QueryError {
                            detail: format!(
                                "AnswerType::Symbol vocabulary `{vocabulary}` carries no semantic candidate embeddings; use LatentQuery::SemanticDistribution"
                            ),
                        });
                    }
                    AnswerType::CashCompletionVector { claim_count } => {
                        let vec = self.reasoner().component_cash_vector(
                            state,
                            question_id,
                            subject,
                            *claim_count,
                        )?;
                        AnswerValue::CashCompletionVector(vec)
                    }
                    AnswerType::Distribution { labels } => {
                        if labels.is_empty() {
                            return Err(LatentError::QueryError {
                                detail: "Distribution query requires non-empty labels".to_owned(),
                            });
                        }
                        if labels.len() == 1 {
                            AnswerValue::Distribution(vec![(labels[0].clone(), ExactRat::ONE)])
                        } else if labels.len() == 2 {
                            let p_yes = self.subject_probability_f32(state, subject)?;
                            let p_rat = f32_to_exact_rat(p_yes, 1_000_000)?;
                            AnswerValue::Distribution(vec![
                                (labels[0].clone(), p_rat),
                                (labels[1].clone(), ExactRat::ONE.checked_sub(p_rat)?),
                            ])
                        } else {
                            return Err(LatentError::QueryError {
                                detail: format!(
                                    "multi-class Distribution with {} unembedded label strings requires LatentQuery::SemanticDistribution (zero SHA-256 hash projection!)",
                                    labels.len()
                                ),
                            });
                        }
                    }
                };
                Ok(LatentAnswer::Scalar(ans))
            }
            LatentQuery::SemanticDistribution {
                subject,
                candidates,
                ..
            } => {
                let entries = self.score_semantic_distribution(state, subject, candidates)?;
                Ok(LatentAnswer::Scalar(AnswerValue::Distribution(entries)))
            }
            LatentQuery::CashCompletion { scope_id, subjects } => {
                let corr = self
                    .reasoner()
                    .joint_cash_correspondence(state, scope_id, subjects)?;
                Ok(LatentAnswer::CashCorrespondence(corr))
            }
            LatentQuery::CredalDistribution {
                scope_id,
                subject,
                kl_certificate,
                trajectory_certificate,
            } => {
                let p_f = self.subject_probability_f32(state, subject)?;
                let point_p = f32_to_exact_rat(p_f, 1_000_000)?;
                let mean_var = self.subject_mean_uncertainty(state, subject);
                let std_v = mean_var.max(0.0).sqrt();
                let epistemic_half = f32_to_exact_rat(0.5 * (std_v / (1.0 + std_v)), 1_000_000)?;

                let mut outer_lo = if point_p > epistemic_half {
                    point_p.checked_sub(epistemic_half)?
                } else {
                    ExactRat::ZERO
                };
                let hi_cand = point_p.checked_add(epistemic_half)?;
                let mut outer_hi = if hi_cand > ExactRat::ONE {
                    ExactRat::ONE
                } else {
                    hi_cand
                };

                let kl_enclosure = match kl_certificate {
                    Some(cert) => {
                        if !cert.is_observation_verified() {
                            return Err(LatentError::QueryError {
                                detail:
                                    "LikelihoodKlBallCertificate lacks observation-level verification"
                                        .to_owned(),
                            });
                        }
                        if cert.scope_id() != scope_id.as_str() {
                            return Err(LatentError::QueryError {
                                detail: format!(
                                    "KL-ball certificate scope `{}` does not match query scope `{scope_id}`",
                                    cert.scope_id()
                                ),
                            });
                        }
                        let enc = certify_binary_kl_enclosure(
                            cert.empirical_yes_rate(),
                            cert.kl_radius_upper_rho(),
                            12,
                        )?;
                        if enc.lo_outer < outer_lo {
                            outer_lo = enc.lo_outer;
                        }
                        if enc.hi_outer > outer_hi {
                            outer_hi = enc.hi_outer;
                        }
                        Some(enc)
                    }
                    None => None,
                };

                if let Some(tc) = trajectory_certificate {
                    if tc.scope_id() != scope_id.as_str() {
                        return Err(LatentError::QueryError {
                            detail: format!(
                                "TrajectoryLawTransportCertificate scope `{}` does not match query scope `{scope_id}`",
                                tc.scope_id()
                            ),
                        });
                    }
                    if let Some((t_lo, t_hi)) = tc.binary_probability_enclosure()? {
                        if t_lo < outer_lo {
                            outer_lo = t_lo;
                        }
                        if t_hi > outer_hi {
                            outer_hi = t_hi;
                        }
                    }
                }

                Ok(LatentAnswer::CredalProbability {
                    point_p_yes: point_p,
                    outer_lo,
                    outer_hi,
                    kl_enclosure,
                })
            }
            LatentQuery::ContinuationValue {
                subject,
                policy_features_millis,
                ..
            } => {
                let policy_f = decode_millis_vec(policy_features_millis, self.bundle.spec().d_act);
                let (cv, vel) = self.continuation_value_for_subjects(
                    state,
                    std::slice::from_ref(subject),
                    &policy_f,
                )?;
                Ok(LatentAnswer::Continuation {
                    continuation_value: cv,
                    capital_velocity: vel,
                })
            }
            LatentQuery::FundedVoI { desk_move } => {
                let mv = self.move_value(state, desk_move)?;
                Ok(LatentAnswer::MoveValue(mv))
            }
            LatentQuery::ArbitraryArityScope { scope_id, subjects } => {
                if subjects.is_empty() {
                    return Err(LatentError::QueryError {
                        detail: "ArbitraryArityScope requires at least one subject".to_owned(),
                    });
                }
                let mut implied = Vec::with_capacity(subjects.len());
                let mut z_effs = Vec::with_capacity(subjects.len());
                let mut mispricing_sum = 0.0f32;
                for subj in subjects {
                    let p = self.subject_probability_f32(state, subj)?;
                    implied.push(f32_to_exact_rat(p, 1_000_000)?);
                    z_effs.push(contextualize_subject_latent(&self.bundle, state, subj)?);
                    if let Some(st) = state.streams.subjects.get(subj) {
                        if let Some(mkt_px) = st.last_quoted_mid {
                            if mkt_px > 0.0 && mkt_px < 1.0 {
                                mispricing_sum += (p - mkt_px).abs();
                            }
                        }
                    }
                }
                // Compute learned cross-entity attention coupling directly from `xent.{wq, wk}`!
                let mut attn_peak_sum = 0.0f32;
                if z_effs.len() > 1 {
                    for i in 0..z_effs.len() {
                        let others: Vec<Vec<f32>> = z_effs
                            .iter()
                            .enumerate()
                            .filter_map(|(j, v)| if j != i { Some(v.clone()) } else { None })
                            .collect();
                        let (_, weights) =
                            cross_entity_attend_with_weights(&self.bundle, &z_effs[i], &others)?;
                        let mut max_w = 0.0f32;
                        for &w in &weights {
                            if w > max_w {
                                max_w = w;
                            }
                        }
                        attn_peak_sum += max_w;
                    }
                }
                let coupling = if z_effs.len() > 1 {
                    (attn_peak_sum / usize_to_f32(z_effs.len())).clamp(0.0, 1.0)
                } else {
                    1.0f32
                };
                Ok(LatentAnswer::JointScopeAssessment {
                    scope_id: scope_id.clone(),
                    implied_fair_values: implied,
                    pairwise_coupling_mean: f32_to_exact_rat(coupling, 1_000_000)?,
                    estimated_surplus: f32_to_exact_rat(mispricing_sum, 1_000_000)?,
                })
            }
            LatentQuery::DualProposal { kind, .. } => {
                let reasoner = self.reasoner();
                let rstate = reasoner.init(state, query)?;
                let proposal = reasoner.extract_proposal(state, query, &rstate, kind.clone())?;
                Ok(LatentAnswer::Proposal(proposal))
            }
        }
    }

    /// **Action- & exogenous-conditioned successor dynamics (`Latent.lean:274` `predict`):**
    /// Evaluates over live contextualized `z_eff(subject, t)` so external cross-venue ticks
    /// immediately inform successor trajectory predictions!
    pub fn predict(
        &self,
        state: &LatentState,
        subject: &SubjectId,
        policy_features: &[f32],
        exog_features: &[f32],
        horizon_secs: f32,
    ) -> Result<PredictedLatentDist, LatentError> {
        let spec = self.bundle.spec();
        if policy_features.len() != spec.d_act {
            return Err(LatentError::TensorShape {
                detail: format!(
                    "policy_features len {} != spec.d_act {}",
                    policy_features.len(),
                    spec.d_act
                ),
            });
        }
        if exog_features.len() != spec.d_exog {
            return Err(LatentError::TensorShape {
                detail: format!(
                    "exog_features len {} != spec.d_exog {}",
                    exog_features.len(),
                    spec.d_exog
                ),
            });
        }
        check_finite(policy_features, "policy_features")?;
        check_finite(exog_features, "exog_features")?;
        if !horizon_secs.is_finite() || horizon_secs < 0.0 {
            return Err(LatentError::NonFiniteValue {
                detail: format!("horizon_secs must be finite and >= 0, got {horizon_secs}"),
            });
        }

        let z_eff = contextualize_subject_latent(&self.bundle, state, subject)?;
        let mut inp = Vec::with_capacity(spec.d_z + spec.d_g + spec.d_act + spec.d_exog + 1);
        inp.extend_from_slice(&z_eff);
        inp.extend_from_slice(&state.streams.market_factor);
        inp.extend_from_slice(policy_features);
        inp.extend_from_slice(exog_features);
        inp.push((1.0 + horizon_secs).ln());

        let hidden = gelu(&linear(
            &inp,
            self.bundle.tensor("dyn.hidden.w")?,
            self.bundle.tensor("dyn.hidden.b")?,
        )?);
        let delta_mu = linear(
            &hidden,
            self.bundle.tensor("dyn.mu.w")?,
            self.bundle.tensor("dyn.mu.b")?,
        )?;
        let raw_logvar = linear(
            &hidden,
            self.bundle.tensor("dyn.logvar.w")?,
            self.bundle.tensor("dyn.logvar.b")?,
        )?;

        let mut mean_latent = Vec::with_capacity(spec.d_z);
        let mut variance = Vec::with_capacity(spec.d_z);
        for i in 0..spec.d_z {
            mean_latent.push((z_eff[i] + delta_mu[i]).tanh());
            variance.push(softplus_scalar(raw_logvar[i]));
        }

        let mut zg = Vec::with_capacity(spec.d_z + spec.d_g);
        zg.extend_from_slice(&mean_latent);
        zg.extend_from_slice(&state.streams.market_factor);
        let prob_out = linear(
            &zg,
            self.bundle.tensor("read.prob.w")?,
            self.bundle.tensor("read.prob.b")?,
        )?;
        let last_mid = state
            .streams
            .subjects
            .get(subject)
            .and_then(|st| st.last_quoted_mid);
        let prob_logit = fuse_prob_logit(prob_out[0], prob_out[1], last_mid);
        let predicted_p_yes = f32_to_exact_rat(sigmoid_scalar(prob_logit), 1_000_000)?;

        Ok(PredictedLatentDist {
            subject: subject.clone(),
            horizon_secs,
            mean_latent,
            variance,
            predicted_p_yes,
        })
    }

    /// **3-Direction Learned-Attention Universe Discovery (`Latent.lean:197, 276` `discover`):**
    /// Uses the bundle's OWN learned cross-entity attention weights `alpha_xent` (`xent.{wq, wk}`)
    /// across ALL active sources & subjects — ZERO hardcoded pair caps, ZERO cosine heuristics,
    /// ZERO venue taxonomies!
    pub fn discover(
        &self,
        state: &LatentState,
        trigger: &DiscoveryTrigger,
    ) -> Result<Vec<DiscoveredScope>, LatentError> {
        let mut scopes = Vec::new();
        match trigger {
            DiscoveryTrigger::NewListing {
                listing,
                governing_source,
                ..
            } => {
                let source_anchor = state.corpus.encoded.get(governing_source).map(|e| &e.vec_z);
                let stream_anchor = state.streams.subjects.get(listing).map(|st| &st.latent);
                let anchor = match (stream_anchor, source_anchor) {
                    (Some(f), _) => f,
                    (None, Some(s)) => s,
                    (None, None) => {
                        return Err(LatentError::QueryError {
                            detail: format!(
                                "NewListing `{}` has neither admitted source nor initialized latent",
                                listing.key
                            ),
                        });
                    }
                };
                let mut related_subjects_set: BTreeSet<SubjectId> = BTreeSet::new();
                related_subjects_set.insert(listing.clone());
                let mut related_sources: BTreeSet<WriterScopedSourceId> = BTreeSet::new();
                related_sources.insert(governing_source.clone());

                // Exact O(N * M) Chapman-Kolmogorov 2-hop learned attention `A(q -> e) = sum_m beta_m(q) * alpha_{m -> e}`
                // directly from trained `xent` weights (ZERO cosine similarity proxy!).
                let (_, beta) = cross_entity_attend_induced(
                    &self.bundle,
                    state,
                    anchor,
                    Some(governing_source),
                    Some(listing),
                )?;
                let mut peak = 0.0f32;
                if !beta.is_empty() {
                    for (other_src, c) in &state.induced_bank.source_contribs {
                        if other_src != governing_source {
                            let alpha = state.induced_bank.stage1_attention_share(
                                c,
                                Some(governing_source),
                                Some(listing),
                            )?;
                            let mut w = 0.0f32;
                            for (&b_m, &a_m) in beta.iter().zip(alpha.iter()) {
                                w += b_m * a_m;
                            }
                            if w > peak {
                                peak = w;
                            }
                            if w > 0.0 {
                                related_sources.insert(other_src.clone());
                            }
                        }
                    }
                    for (other_subj, c) in &state.induced_bank.subject_contribs {
                        if other_subj != listing {
                            let alpha = state.induced_bank.stage1_attention_share(
                                c,
                                Some(governing_source),
                                Some(listing),
                            )?;
                            let mut w = 0.0f32;
                            for (&b_m, &a_m) in beta.iter().zip(alpha.iter()) {
                                w += b_m * a_m;
                            }
                            if w > peak {
                                peak = w;
                            }
                            if w > 0.0 {
                                related_subjects_set.insert(other_subj.clone());
                            }
                        }
                    }
                }
                let max_attn = peak.clamp(0.0, 1.0);
                for (subj, src_set) in &state.corpus.subject_sources {
                    if src_set.iter().any(|sid| related_sources.contains(sid)) {
                        related_subjects_set.insert(subj.clone());
                    }
                }
                let p_new = self.subject_probability_f32(state, listing)?;
                let est_opp = (p_new - 0.5).abs() + max_attn;
                scopes.push(DiscoveredScope {
                    scope_id: format!("new_listing:{}", listing.key),
                    subjects: related_subjects_set.into_iter().collect(),
                    governing_sources: related_sources.into_iter().collect(),
                    coupling_score: f32_to_exact_rat(max_attn, 1_000_000)?,
                    estimated_opportunity: f32_to_exact_rat(est_opp, 1_000_000)?,
                    trigger_kind: "new_listing".to_owned(),
                });
            }
            DiscoveryTrigger::SourceArrival { version } => {
                let Some(enc) = state.corpus.encoded.get(version) else {
                    return Err(LatentError::QueryError {
                        detail: format!(
                            "SourceArrival `{}/{}/{}` not admitted in CorpusState",
                            version.authority, version.source_key, version.version_id
                        ),
                    });
                };
                let mut touched: BTreeSet<SubjectId> = BTreeSet::new();
                let mut related_sources: BTreeSet<WriterScopedSourceId> = BTreeSet::new();
                related_sources.insert(version.clone());

                // Exact O(N * M) Chapman-Kolmogorov 2-hop learned attention `A(src -> e) = sum_m beta_m(src) * alpha_{m -> e}`!
                let (_, beta) =
                    cross_entity_attend_induced(&self.bundle, state, &enc.vec_z, None, None)?;
                let mut peak = 0.0f32;
                if !beta.is_empty() {
                    for (other_src, c) in &state.induced_bank.source_contribs {
                        let alpha = state.induced_bank.stage1_attention_share(c, None, None)?;
                        let mut w = 0.0f32;
                        for (&b_m, &a_m) in beta.iter().zip(alpha.iter()) {
                            w += b_m * a_m;
                        }
                        if w > peak {
                            peak = w;
                        }
                        if w > 0.0 {
                            related_sources.insert(other_src.clone());
                        }
                    }
                    for (subj, c) in &state.induced_bank.subject_contribs {
                        let alpha = state.induced_bank.stage1_attention_share(c, None, None)?;
                        let mut w = 0.0f32;
                        for (&b_m, &a_m) in beta.iter().zip(alpha.iter()) {
                            w += b_m * a_m;
                        }
                        if w > peak {
                            peak = w;
                        }
                        if w > 0.0 {
                            touched.insert(subj.clone());
                        }
                    }
                }
                let peak_attn = peak.clamp(0.0, 1.0);
                for (subj, src_set) in &state.corpus.subject_sources {
                    if src_set.iter().any(|sid| related_sources.contains(sid)) {
                        touched.insert(subj.clone());
                    }
                }
                scopes.push(DiscoveredScope {
                    scope_id: format!(
                        "source_arrival:{}:{}",
                        version.source_key, version.version_id
                    ),
                    subjects: touched.into_iter().collect(),
                    governing_sources: related_sources.into_iter().collect(),
                    coupling_score: f32_to_exact_rat(peak_attn, 1_000_000)?,
                    estimated_opportunity: f32_to_exact_rat(peak_attn, 1_000_000)?,
                    trigger_kind: "source_arrival".to_owned(),
                });
            }
            DiscoveryTrigger::JointUniverse { focus } => {
                let candidates: Vec<SubjectId> = if focus.is_empty() {
                    state.streams.subjects.keys().cloned().collect()
                } else {
                    focus.clone()
                };
                if !candidates.is_empty() {
                    // Exact O(N * M) Chapman-Kolmogorov 2-hop learned self-attention mass of the
                    // focus cohort `C`: `A(C -> C) = sum_m mean_{q in C}(beta_m(q)) * sum_{e in C}(alpha_{m -> e})`
                    // (ZERO O(N^2) pairs and ZERO cosine similarity proxy!).
                    let m_cnt = self.bundle.spec().num_inducing;
                    let mut total_div = 0.0f32;
                    let mut mean_beta = vec![0.0f32; m_cnt];
                    let mut total_alpha_in_cohort = vec![0.0f32; m_cnt];
                    let inv_n = 1.0f32 / usize_to_f32(candidates.len());
                    for s_i in &candidates {
                        let p_i = self.subject_probability_f32(state, s_i)?;
                        if let Some(st_i) = state.streams.subjects.get(s_i) {
                            if let Some(px) = st_i.last_quoted_mid {
                                if px > 0.0 && px < 1.0 {
                                    total_div += (p_i - px).abs();
                                }
                            }
                        }
                        let z_eff = contextualize_subject_latent(&self.bundle, state, s_i)?;
                        let (_, beta_i) =
                            cross_entity_attend_induced(&self.bundle, state, &z_eff, None, None)?;
                        for (acc, &b_m) in mean_beta.iter_mut().zip(beta_i.iter()) {
                            *acc += b_m * inv_n;
                        }
                        if let Some(c) = state.induced_bank.subject_contribs.get(s_i) {
                            let alpha_i =
                                state.induced_bank.stage1_attention_share(c, None, None)?;
                            for (acc, &a_m) in total_alpha_in_cohort.iter_mut().zip(alpha_i.iter())
                            {
                                *acc += a_m;
                            }
                        }
                    }
                    let mut self_attn_mass = 0.0f32;
                    for (&b_m, &a_m) in mean_beta.iter().zip(total_alpha_in_cohort.iter()) {
                        self_attn_mass += b_m * a_m;
                    }
                    let coupling = if candidates.len() > 1 {
                        self_attn_mass.clamp(0.0, 1.0)
                    } else {
                        1.0
                    };
                    let mut all_srcs: BTreeSet<WriterScopedSourceId> = BTreeSet::new();
                    for s in &candidates {
                        if let Some(set) = state.corpus.subject_sources.get(s) {
                            for src in set {
                                all_srcs.insert(src.clone());
                            }
                        }
                    }
                    scopes.push(DiscoveredScope {
                        scope_id: format!("joint_universe:n{}", candidates.len()),
                        subjects: candidates,
                        governing_sources: all_srcs.into_iter().collect(),
                        coupling_score: f32_to_exact_rat(coupling, 1_000_000)?,
                        estimated_opportunity: f32_to_exact_rat(total_div, 1_000_000)?,
                        trigger_kind: "joint_universe".to_owned(),
                    });
                }
            }
        }
        scopes.sort_by_key(|a| std::cmp::Reverse(a.estimated_opportunity));
        Ok(scopes)
    }

    /// **Continuation value & capital velocity (`Latent.lean:277` `continuationValue`):**
    pub fn continuation_value(
        &self,
        state: &LatentState,
        policy_features: &[f32],
    ) -> Result<(ExactRat, ExactRat), LatentError> {
        self.continuation_value_for_subjects(state, &[], policy_features)
    }

    fn continuation_value_for_subjects(
        &self,
        state: &LatentState,
        subjects: &[SubjectId],
        policy_features: &[f32],
    ) -> Result<(ExactRat, ExactRat), LatentError> {
        let spec = self.bundle.spec();
        if policy_features.len() != spec.d_act {
            return Err(LatentError::TensorShape {
                detail: format!(
                    "policy_features len {} != spec.d_act {}",
                    policy_features.len(),
                    spec.d_act
                ),
            });
        }
        check_finite(policy_features, "policy_features")?;
        let z_scope = pool_subject_set_latent(&self.bundle, state, subjects)?;
        let mut inp = Vec::with_capacity(spec.d_z + spec.d_g + spec.d_act);
        inp.extend_from_slice(&z_scope);
        inp.extend_from_slice(&state.streams.market_factor);
        inp.extend_from_slice(policy_features);
        let out = linear(
            &inp,
            self.bundle.tensor("val.cont.w")?,
            self.bundle.tensor("val.cont.b")?,
        )?;
        let cv = f32_to_exact_rat(out[0], 1_000_000)?;
        let vel_raw = softplus_scalar(out[1]).exp_m1();
        if !vel_raw.is_finite() || vel_raw < 0.0 {
            return Err(LatentError::NonFiniteValue {
                detail: format!("non-finite or negative predicted capital velocity: {vel_raw}"),
            });
        }
        let velocity = f32_to_exact_rat(vel_raw, 1_000_000)?;
        Ok((cv, velocity))
    }

    /// **Unified Attention-Pooled Multi-Subject Meta-Agency Valuation (`Latent.lean:183, 278` `moveValue`):**
    /// Pools EVERY touched subject in `desk_move` via permutation-invariant `xent` attention into
    /// `val.cont` (NEVER dropping subjects `1..m`!), so multi-leg trades, shared-source
    /// acquisitions, joint CEGIS steps, and model scaling genuinely value the full touched scope!
    pub fn move_value(
        &self,
        state: &LatentState,
        desk_move: &DeskMove,
    ) -> Result<ExactRat, LatentError> {
        let spec = self.bundle.spec();
        let mut act = vec![0.0f32; spec.d_act];
        let (touched_subjects, direct_cost) = match desk_move {
            DeskMove::VenueAct {
                subjects,
                estimated_cost_usd,
                ..
            } => {
                act[0] = 1.0;
                (subjects.as_slice(), *estimated_cost_usd)
            }
            DeskMove::AcquireSource {
                subjects,
                estimated_cost_usd,
                ..
            } => {
                act[1] = 1.0;
                (subjects.as_slice(), *estimated_cost_usd)
            }
            DeskMove::ReasonStep {
                subjects,
                step_index,
                latency_decay_usd,
                ..
            } => {
                act[2] = 1.0;
                act[6] = (crate::math::u64_to_f32(*step_index) + 1.0).ln();
                (subjects.as_slice(), *latency_decay_usd)
            }
            DeskMove::VerifyWithExact {
                subjects,
                compute_cost_usd,
                ..
            } => {
                act[3] = 1.0;
                (subjects.as_slice(), *compute_cost_usd)
            }
            DeskMove::TrainOrScaleModel {
                subjects, cost_usd, ..
            } => {
                act[4] = 1.0;
                (subjects.as_slice(), *cost_usd)
            }
        };
        act[5] = usize_to_f32(touched_subjects.len()).ln_1p();
        if !touched_subjects.is_empty() && spec.d_act > 8 {
            let mut var_sum = 0.0f32;
            for s in touched_subjects {
                var_sum += self.subject_mean_uncertainty(state, s);
            }
            act[8] = (var_sum / usize_to_f32(touched_subjects.len())).ln_1p();
        }
        let cost_f = exact_rat_to_f32(direct_cost)?;
        act[7] = cost_f.signum() * (1.0 + cost_f.abs()).ln();
        let (gross_cv, _) = self.continuation_value_for_subjects(state, touched_subjects, &act)?;
        gross_cv.checked_sub(direct_cost).map_err(LatentError::from)
    }

    fn subject_probability_f32(
        &self,
        state: &LatentState,
        subject: &SubjectId,
    ) -> Result<f32, LatentError> {
        let spec = self.bundle.spec();
        let z_eff = contextualize_subject_latent(&self.bundle, state, subject)?;
        let last_mid = state
            .streams
            .subjects
            .get(subject)
            .and_then(|st| st.last_quoted_mid);
        let mut zg = Vec::with_capacity(spec.d_z + spec.d_g);
        zg.extend_from_slice(&z_eff);
        zg.extend_from_slice(&state.streams.market_factor);
        let prob_out = linear(
            &zg,
            self.bundle.tensor("read.prob.w")?,
            self.bundle.tensor("read.prob.b")?,
        )?;
        let logit = fuse_prob_logit(prob_out[0], prob_out[1], last_mid);
        Ok(sigmoid_scalar(logit))
    }

    fn subject_cash_interval(
        &self,
        state: &LatentState,
        subject: &SubjectId,
    ) -> Result<(ExactRat, ExactRat), LatentError> {
        let spec = self.bundle.spec();
        let z_eff = contextualize_subject_latent(&self.bundle, state, subject)?;
        let last_mid = state
            .streams
            .subjects
            .get(subject)
            .and_then(|st| st.last_quoted_mid);
        let mut zg = Vec::with_capacity(spec.d_z + spec.d_g);
        zg.extend_from_slice(&z_eff);
        zg.extend_from_slice(&state.streams.market_factor);
        let out = linear(
            &zg,
            self.bundle.tensor("read.cash.w")?,
            self.bundle.tensor("read.cash.b")?,
        )?;
        let mid = fuse_cash_mid(out[0], out[2], last_mid);
        let half_width = softplus_scalar(out[1]);
        let lo = f32_to_exact_rat(mid - half_width, 1_000_000)?;
        let hi = f32_to_exact_rat(mid + half_width, 1_000_000)?;
        Ok((lo, hi))
    }

    fn subject_mean_uncertainty(&self, state: &LatentState, subject: &SubjectId) -> f32 {
        match state.streams.subjects.get(subject) {
            Some(st) if !st.uncertainty_var.is_empty() => {
                let mut sum = 0.0f32;
                for &v in &st.uncertainty_var {
                    sum += v;
                }
                sum / usize_to_f32(st.uncertainty_var.len())
            }
            Some(_) | None => 1.0f32,
        }
    }
}

/// Compute dimensionless `(tau, sigma_dt)` between two optional [`Instant`]s using bridged
/// `dataset::clock::compare_instants`, returning canonical unit uncertainty `(0.0, 1.0)` on
/// `Uncomparable` domains (ZERO invented 5.0-second constant!).
fn elapsed_tau_and_sigma(
    prev: Option<&Instant>,
    curr: Option<&Instant>,
    bridges: &[ClockBridge],
) -> (f32, f32) {
    let (Some(a), Some(b)) = (prev, curr) else {
        return (0.0, 0.0);
    };
    let cmp = compare_instants(a, b, bridges);
    match cmp {
        TemporalOrder::StrictlyBefore {
            min_gap_ns,
            max_gap_ns,
            ..
        } => {
            let min_s = i128_to_f32(min_gap_ns.max(0)) / 1e9;
            let max_s = i128_to_f32(max_gap_ns.max(min_gap_ns)) / 1e9;
            let mid_s = 0.5 * (min_s + max_s);
            let width_s = (max_s - min_s).max(0.0);
            ((1.0 + mid_s.max(0.0)).ln(), (1.0 + width_s).ln())
        }
        TemporalOrder::ExactEqual { .. } | TemporalOrder::StrictlyAfter { .. } => (0.0, 0.0),
        TemporalOrder::BoundedOverlap {
            min_diff_ns,
            max_diff_ns,
            ..
        } => {
            let min_s = (i128_to_f32(-max_diff_ns) / 1e9).max(0.0);
            let max_s = (i128_to_f32(-min_diff_ns) / 1e9).max(min_s);
            let mid_s = 0.5 * (min_s + max_s);
            let width_s = (max_s - min_s).max(0.0);
            ((1.0 + mid_s).ln(), (1.0 + width_s).ln())
        }
        TemporalOrder::Uncomparable { .. } => (0.0, 1.0),
    }
}

fn decode_millis_vec(millis: &[i64], target_len: usize) -> Vec<f32> {
    let mut out = vec![0.0f32; target_len];
    for (dst, &m) in out.iter_mut().zip(millis.iter()) {
        *dst = i128_to_f32(i128::from(m)) / 1000.0;
    }
    out
}

/// Advance running coverage and clock-bridge state strictly at the historical cut of a recorded
/// `CoverageUpdate` or `ClockBridgeUpdate` transition (`sierra-centre-4170bd1.md` §2).
fn apply_causal_meta_transition(
    entry: &PermittedAssertion,
    running_cov: &mut PermittedCoverageSummary,
    running_bridges: &mut Vec<ClockBridge>,
) {
    match entry.content() {
        AssertionContent::CoverageUpdate {
            projection,
            window,
            checkpoint,
        } => {
            let channel = match entry.lineage().first() {
                Some(ch) => ch.clone(),
                None => entry.row_id().to_owned(),
            };
            if let Some(existing) = running_cov
                .streams
                .iter_mut()
                .find(|s| s.origin == entry.authority() && s.channel == channel)
            {
                existing.licensed_projections.push(projection.clone());
                existing.licensed_windows.push(window.clone());
                existing.licensed_checkpoints.push(checkpoint.clone());
                existing.has_attested_basis = true;
            } else {
                let next_id = u64::try_from(running_cov.streams.len()).expect("len fits u64");
                running_cov.streams.push(PermittedStreamCoverage {
                    projected_stream_id: next_id,
                    origin: entry.authority().to_owned(),
                    channel,
                    keep_class: KeepClass::Whole,
                    has_attested_basis: true,
                    licensed_projections: vec![projection.clone()],
                    licensed_windows: vec![window.clone()],
                    licensed_checkpoints: vec![checkpoint.clone()],
                });
            }
        }
        AssertionContent::ClockBridgeUpdate {
            from_domain,
            to_domain,
            min_offset_ns,
            max_offset_ns,
        } => {
            running_bridges.push(ClockBridge {
                from_domain: from_domain.clone(),
                to_domain: to_domain.clone(),
                min_offset_ns: *min_offset_ns,
                max_offset_ns: *max_offset_ns,
                evidence_seqs: vec![Seq(entry.projected_index())],
            });
        }
        AssertionContent::Scalar(_)
        | AssertionContent::CashCompletion { .. }
        | AssertionContent::Settlement { .. }
        | AssertionContent::OrderBookLevel { .. }
        | AssertionContent::TradePrint { .. }
        | AssertionContent::Trigger { .. }
        | AssertionContent::StructuredSchema { .. }
        | AssertionContent::WeightActivationAuthorization { .. }
        | AssertionContent::TransformAttestation { .. }
        | AssertionContent::SourceBindingAdmission { .. }
        | AssertionContent::SourceWithdrawal { .. }
        | AssertionContent::SystemOneReply { .. }
        | AssertionContent::OrderBookSnapshot { .. }
        | AssertionContent::ReferenceQuote { .. }
        | AssertionContent::AccountStatement { .. }
        | AssertionContent::OrderEvent { .. }
        | AssertionContent::FillPosting { .. }
        | AssertionContent::ForecastIssuance { .. }
        | AssertionContent::LawFamilyAtomBound { .. }
        | AssertionContent::ExactCoreVerdict { .. } => {}
    }
}
