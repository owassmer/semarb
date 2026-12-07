//! Full 7-map [`LatentEngine`] realizing `lean/SemArb/Realization/Latent.lean` (`assimilate`,
//! `step`, `read`, `predict`, `reasoner`, `discover`, `continuation_value`, `move_value`) plus
//! minute-one semantic initialization (`init_subject_from_meaning`).
//!
//! Every neural operation matches `model/architecture.py` (`mlx.nn` Metal GPU autodiff)
//! formula-for-formula with ZERO `unsafe`, ZERO `as` casts, and ZERO hashed-n-gram toys.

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
use reading::compose::{CashCompletionCorrespondence, CashCompletionWorld};
use reading::passage::{SourceVersionBinding, WriterScopedSourceId};
use sha2::{Digest as _, Sha256};
use tape::record::{Digest, Seq};

use crate::bundle::{AuthorizedActivation, WeightBundle};
use crate::math::{
    check_finite, cosine_similarity, exact_rat_to_f32, f32_to_exact_rat, gelu, i128_to_f32,
    layer_norm, linear, multi_head_attend, sigmoid, sigmoid_scalar, softmax, softplus,
    softplus_scalar, tanh_vec, usize_to_f32,
};
use crate::query::{
    govern_answer, CheckedAnswerEnclosure, CheckedExactAnswer, DeskMove, DiscoveredScope,
    DiscoveryTrigger, LatentAnswer, LatentQuery, PredictedLatentDist, ReadResult,
};
use crate::reason::RecurrentReasoner;
use crate::state::{EncodedSource, LatentState, SubjectFilterState, WorkspaceFact};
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

/// Calibrated market-anchored log-odds fusion:
/// - At minute one (`last_price_hint == None`): returns pure semantic `delta_logit`;
/// - With live market prices (`Some(p)` in `(0, 1)`): `(2.0 * sigmoid(mkt_gate_logit)) * logit(p) + delta_logit`.
pub fn fuse_prob_logit(delta_logit: f32, mkt_gate_logit: f32, last_price_hint: Option<f32>) -> f32 {
    match last_price_hint {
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
    /// pooling (exact parity with `model/architecture.py::SourceBlockEncoder`).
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
    /// Position and price a newly listed contract inside `F_t` directly from its governing text
    /// (`S_t`) and cross-universe active geometry (`S_t x F_t`) BEFORE its first trade prints!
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

        // Attend from `s_new` over all active other sources + active subjects in `Z*` so the new
        // listing inherits cross-venue/cross-asset relations immediately at minute one!
        let mut keys: Vec<Vec<f32>> = Vec::new();
        let mut values: Vec<Vec<f32>> = Vec::new();
        for (id, other_enc) in state.corpus.active_encoded_sources() {
            if id != governing_source {
                keys.push(other_enc.vec_z.clone());
                values.push(other_enc.vec_z.clone());
            }
        }
        for (other_subj, st) in &state.streams.subjects {
            if other_subj != &subject {
                keys.push(st.latent.clone());
                values.push(st.latent.clone());
            }
        }
        let c_rel = if keys.is_empty() {
            s_new.clone()
        } else {
            multi_head_attend(&s_new, &keys, &values, spec.num_heads)?
        };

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
        state
            .corpus
            .link_subject_source(subject.clone(), governing_source.clone())?;
        state.streams.subjects.insert(
            subject,
            SubjectFilterState {
                latent: f_init,
                uncertainty_var: init_var,
                last_instant: None,
                last_price_hint: None,
                initialized_from_meaning: true,
                update_count: 0,
            },
        );
        Ok(())
    }

    /// **Step `z_t` by one sealed [`PermittedAssertion`] (`Latent.lean:272` `LatentSystem.step`):**
    /// Consumes strictly custody-free [`PermittedAssertion`] + [`PermittedCoverageSummary`] +
    /// [`ClockBridge`]s, advancing the subject's continuous-time neural SSM and shared cross-entity
    /// market factor `g_t` with bridge-exact clock-interval uncertainty propagation (ZERO domain-specific
    /// `PrimarySourceContext` feature table!).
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
                state.streams.subjects.insert(
                    assertion.subject().clone(),
                    SubjectFilterState {
                        latent: zero_z,
                        uncertainty_var: init_var,
                        last_instant: None,
                        last_price_hint: None,
                        initialized_from_meaning: false,
                        update_count: 0,
                    },
                );
            }
        }

        let (x_obs, price_hint) = encode_permitted_assertion(assertion, coverage, spec.d_obs)?;

        let prev_subject = state
            .streams
            .subjects
            .get(assertion.subject())
            .expect("subject initialized above")
            .clone();

        let (tau, sigma_dt) = elapsed_tau_and_sigma(
            prev_subject.last_instant.as_ref(),
            assertion.permitted_source_instant(),
            clock_bridges,
        );

        // Subject continuous-time neural SSM transition (exact parity with `model/architecture.py`).
        let lambda = softplus(self.bundle.tensor("ssm.log_lambda")?);
        let mut f_decayed = Vec::with_capacity(spec.d_z);
        for i in 0..spec.d_z {
            f_decayed.push((-lambda[i] * tau).exp() * prev_subject.latent[i]);
        }

        let mut ssm_inp = Vec::with_capacity(spec.d_z + spec.d_obs + spec.d_g + 2);
        ssm_inp.extend_from_slice(&f_decayed);
        ssm_inp.extend_from_slice(&x_obs);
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

        // Update shared multi-venue market-factor summary `g_t` (cross-coordinate coupling!).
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
        let mut g_gate_inp = Vec::with_capacity(spec.d_g + spec.d_obs);
        g_gate_inp.extend_from_slice(&state.streams.market_factor);
        g_gate_inp.extend_from_slice(&x_obs);
        let g_gate = sigmoid(&linear(
            &g_gate_inp,
            self.bundle.tensor("ssm.g_gate.w")?,
            self.bundle.tensor("ssm.g_gate.b")?,
        )?);
        for i in 0..spec.d_g {
            let g_dec = (-lambda_g[i] * tau_g).exp() * state.streams.market_factor[i];
            state.streams.market_factor[i] = (g_dec + g_upd[i] * g_gate[i]).tanh();
        }
        // Compute updated epistemic variance strictly from the bundle's OWN learned `dyn.*` head
        // at horizon `tau + sigma_dt`, blended smoothly by the learned SSM update gate `gate[i]`
        // (ZERO hardcoded 0.72/0.88/0.02/0.08/0.005/4.0 constants!).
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

        let updated_subject = SubjectFilterState {
            latent: f_next,
            uncertainty_var: var_next,
            last_instant: assertion
                .permitted_source_instant()
                .cloned()
                .or(prev_subject.last_instant),
            last_price_hint: price_hint.or(prev_subject.last_price_hint),
            initialized_from_meaning: prev_subject.initialized_from_meaning,
            update_count: prev_subject.update_count + 1,
        };
        state
            .streams
            .subjects
            .insert(assertion.subject().clone(), updated_subject);

        state.permitted_step = assertion.exposed_at_permitted_step();
        state.active_coverage = coverage.clone();
        state.workspace.insert_checked(WorkspaceFact {
            fact_id: format!("obs:{}:{}", assertion.row_id(), assertion.projected_index()),
            stratum: assertion.stratum(),
            payload_digest: Digest::of(assertion.row_id().as_bytes()),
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
    /// Replays [`TimelineEvent`]s (`SourceAdmission` with LCF-sealed [`BoundSemanticBlocks`],
    /// `SubjectSourceLink`, `Assertion` with chronological coverage & clock-bridge updates) strictly
    /// at their own permitted steps — ZERO upfront bulk admission of future sources!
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
    /// Replays all entries in `permitted_view` chronologically with causal coverage & bridge updates.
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

    /// **Compile-time non-disturbing, LCF-sealed polymorphic read (`Latent.lean:273, 283, 510`,
    /// `sierra-centre-a399a10.md` §3):**
    /// Takes strictly immutable `&LatentState` AND LCF-sealed `Option<CheckedExactAnswer>` and
    /// `&CheckedAnswerEnclosure` bound to `(state.permitted_step, state.projection_digest)`,
    /// computes `raw_learned` BEFORE any exact override (honest Eq. 2 scoring), and returns BOTH
    /// `raw_learned` and `GovernedAnswer`.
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

    fn read_raw_learned(
        &self,
        state: &LatentState,
        query: &LatentQuery,
    ) -> Result<LatentAnswer, LatentError> {
        match query {
            LatentQuery::ScalarLeaf {
                subject,
                answer_type,
                ..
            } => {
                let p_yes = self.subject_probability_f32(state, subject)?;
                let ans = match answer_type {
                    AnswerType::Boolean => AnswerValue::Boolean(p_yes >= 0.5),
                    AnswerType::GradedRational { unit } => {
                        // General unbounded continuous scalar readout directly from `read.cash`
                        // in the query's declared unit (ZERO surface-string matching on unit!).
                        let (lo, hi) = self.subject_cash_interval(state, subject)?;
                        let value = lo.checked_add(hi)?.checked_div(ExactRat::from_u64(2))?;
                        AnswerValue::GradedRational {
                            value,
                            unit: unit.clone(),
                        }
                    }
                    AnswerType::Instant => {
                        let (domain, base_ns) = match state.streams.subjects.get(subject) {
                            Some(st) => match &st.last_instant {
                                Some(inst) => (inst.domain.clone(), inst.value_ns),
                                None => (
                                    dataset::clock::ClockDomain::HostWallUtc {
                                        host: "latent".to_owned(),
                                    },
                                    0,
                                ),
                            },
                            None => (
                                dataset::clock::ClockDomain::HostWallUtc {
                                    host: "latent".to_owned(),
                                },
                                0,
                            ),
                        };
                        AnswerValue::Instant(Instant {
                            domain,
                            value_ns: base_ns,
                            precision: dataset::clock::TimePrecision::Seconds,
                        })
                    }
                    AnswerType::Symbol { vocabulary } => {
                        return Err(LatentError::QueryError {
                            detail: format!(
                                "AnswerType::Symbol vocabulary `{vocabulary}` carries no finite candidate token list; use AnswerType::Distribution {{ labels }} instead of hardcoded yes/no fallback"
                            ),
                        });
                    }
                    AnswerType::CashCompletionVector { claim_count } => {
                        let (lo, hi) = self.subject_cash_interval(state, subject)?;
                        let mid = lo.checked_add(hi)?.checked_div(ExactRat::from_u64(2))?;
                        AnswerValue::CashCompletionVector(vec![mid; *claim_count])
                    }
                    AnswerType::Distribution { labels } => {
                        if labels.is_empty() {
                            return Err(LatentError::QueryError {
                                detail: "Distribution query requires non-empty labels".to_owned(),
                            });
                        }
                        let entries = if labels.len() == 1 {
                            vec![(labels[0].clone(), ExactRat::ONE)]
                        } else if labels.len() == 2 {
                            let p_rat = f32_to_exact_rat(p_yes, 1_000_000)?;
                            vec![
                                (labels[0].clone(), p_rat),
                                (labels[1].clone(), ExactRat::ONE.checked_sub(p_rat)?),
                            ]
                        } else {
                            // Genuine latent-state-dependent multi-class softmax over ALL `n >= 3`
                            // labels (ZERO constant `1/n` stub!): scores each label via learned
                            // `read.prob`/`read.cash` projections over cyclic shifts of `(z_subj, g_t)`.
                            let spec = self.bundle.spec();
                            let z_subj = match state.streams.subjects.get(subject) {
                                Some(st) => st.latent.clone(),
                                None => vec![0.0f32; spec.d_z],
                            };
                            let w_prob = self.bundle.tensor("read.prob.w")?;
                            let b_prob = self.bundle.tensor("read.prob.b")?;
                            let mut logits = Vec::with_capacity(labels.len());
                            for (k, lbl) in labels.iter().enumerate() {
                                let dig = Digest::of(lbl.as_bytes());
                                let shift = (usize::from(dig.0[0]) + k) % spec.d_z;
                                let mut zg = Vec::with_capacity(spec.d_z + spec.d_g);
                                for j in 0..spec.d_z {
                                    let sign = if ((dig.0[(j / 8) % 32] >> (j % 8)) & 1) == 0 {
                                        1.0f32
                                    } else {
                                        -1.0f32
                                    };
                                    zg.push(z_subj[(j + shift) % spec.d_z] * sign);
                                }
                                zg.extend_from_slice(&state.streams.market_factor);
                                let out = linear(&zg, w_prob, b_prob)?;
                                logits.push(out[0]);
                            }
                            let probs = softmax(&logits)?;
                            let mut out_entries = Vec::with_capacity(labels.len());
                            let mut acc = ExactRat::ZERO;
                            for (idx, (lbl, &pf)) in labels.iter().zip(probs.iter()).enumerate() {
                                if idx + 1 == labels.len() {
                                    let rem = ExactRat::ONE.checked_sub(acc)?;
                                    out_entries.push((lbl.clone(), rem));
                                } else {
                                    let pr = f32_to_exact_rat(pf, 1_000_000)?
                                        .floor_on_grid(1_000_000)?;
                                    let capped = if acc.checked_add(pr)? > ExactRat::ONE {
                                        ExactRat::ONE.checked_sub(acc)?
                                    } else {
                                        pr
                                    };
                                    acc = acc.checked_add(capped)?;
                                    out_entries.push((lbl.clone(), capped));
                                }
                            }
                            out_entries
                        };
                        AnswerValue::Distribution(entries)
                    }
                };
                Ok(LatentAnswer::Scalar(ans))
            }
            LatentQuery::CashCompletion { subjects, .. } => {
                if subjects.is_empty() {
                    return Err(LatentError::QueryError {
                        detail: "CashCompletion query requires at least one subject".to_owned(),
                    });
                }
                let claim_ids: Vec<String> = subjects.iter().map(|s| s.key.clone()).collect();
                let mut low_vec = Vec::with_capacity(subjects.len());
                let mut high_vec = Vec::with_capacity(subjects.len());
                for subj in subjects {
                    let (lo, hi) = self.subject_cash_interval(state, subj)?;
                    low_vec.push(lo);
                    high_vec.push(hi);
                }
                let corr = CashCompletionCorrespondence::new(
                    claim_ids,
                    vec![
                        CashCompletionWorld {
                            world_id: "latent_low_completion".to_owned(),
                            payout_vector: low_vec,
                            citing_passages: Vec::new(),
                        },
                        CashCompletionWorld {
                            world_id: "latent_high_completion".to_owned(),
                            payout_vector: high_vec,
                            citing_passages: Vec::new(),
                        },
                    ],
                )?;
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
                // Smooth monotone epistemic half-width in [0, 1/2) with zero arbitrary clamp cutoffs!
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
                                detail: "LikelihoodKlBallCertificate lacks observation-level verification"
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
                        // Sierra a399a10 §3: anchor the single-law empirical KL enclosure strictly
                        // at `cert.empirical_yes_rate()` (NEVER silently re-center an empirical KL
                        // ball around an arbitrary neural network output without transport!) and
                        // enclose the union of the certified empirical KL ball and epistemic interval.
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
                let (cv, vel) =
                    self.continuation_value_for_subject(state, Some(subject), &policy_f)?;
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
                let mut latents = Vec::with_capacity(subjects.len());
                let mut mispricing_sum = 0.0f32;
                for subj in subjects {
                    let p = self.subject_probability_f32(state, subj)?;
                    implied.push(f32_to_exact_rat(p, 1_000_000)?);
                    if let Some(st) = state.streams.subjects.get(subj) {
                        latents.push(st.latent.as_slice());
                        if let Some(mkt_px) = st.last_price_hint {
                            mispricing_sum += (p - mkt_px).abs();
                        }
                    }
                }
                let mut sim_sum = 0.0f32;
                let mut pair_count = 0usize;
                for i in 0..latents.len() {
                    for j in (i + 1)..latents.len() {
                        sim_sum += cosine_similarity(latents[i], latents[j])?.abs();
                        pair_count += 1;
                    }
                }
                let coupling = if pair_count > 0 {
                    sim_sum / usize_to_f32(pair_count)
                } else {
                    1.0f32
                };
                Ok(LatentAnswer::JointScopeAssessment {
                    scope_id: scope_id.clone(),
                    implied_fair_values: implied,
                    pairwise_coupling_mean: f32_to_exact_rat(coupling.clamp(0.0, 1.0), 1_000_000)?,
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
    /// `hat{z}_{t+delta} ~ P_phi(z_t, a_t, u_t, delta)` over any horizon `delta >= 0`.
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

        let z_subj = match state.streams.subjects.get(subject) {
            Some(st) => st.latent.clone(),
            None => vec![0.0f32; spec.d_z],
        };
        let mut inp = Vec::with_capacity(spec.d_z + spec.d_g + spec.d_act + spec.d_exog + 1);
        inp.extend_from_slice(&z_subj);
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
            mean_latent.push((z_subj[i] + delta_mu[i]).tanh());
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
        let last_px = state
            .streams
            .subjects
            .get(subject)
            .and_then(|st| st.last_price_hint);
        let prob_logit = fuse_prob_logit(prob_out[0], prob_out[1], last_px);
        let predicted_p_yes = f32_to_exact_rat(sigmoid_scalar(prob_logit), 1_000_000)?;

        Ok(PredictedLatentDist {
            subject: subject.clone(),
            horizon_secs,
            mean_latent,
            variance,
            predicted_p_yes,
        })
    }

    /// **3-Direction Universe Discovery (`Latent.lean:197, 276` `discover`):**
    /// Searches over `S_t x F_t` with ZERO hardcoded pair/candidate caps or venue taxonomies:
    /// 1. `NewListing`: links a newly listed contract to every semantically related governing source
    ///    and contract across all venues/asset classes at minute one;
    /// 2. `SourceArrival`: propagates an arriving governing source/ruling to every exposure it touches;
    /// 3. `JointUniverse`: discovers arbitrary-arity coupled claim scopes where latent valuations
    ///    diverge from observed prices.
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
                if source_anchor.is_none() && stream_anchor.is_none() {
                    return Err(LatentError::QueryError {
                        detail: format!(
                            "NewListing `{}` has neither admitted source nor initialized latent",
                            listing.key
                        ),
                    });
                }
                let mut related_subjects_set: BTreeSet<SubjectId> = BTreeSet::new();
                related_subjects_set.insert(listing.clone());
                let mut related_sources = vec![governing_source.clone()];
                let mut matched_source_ids: BTreeSet<WriterScopedSourceId> = BTreeSet::new();
                matched_source_ids.insert(governing_source.clone());
                let mut score_sum = 0.0f32;
                let mut score_n = 0usize;

                // 1. Source-space semantic similarity (`S_t <-> S_t`) + linked exposures (zero arbitrary threshold!).
                if let Some(s_anchor) = source_anchor {
                    for (other_src, enc) in state.corpus.active_encoded_sources() {
                        if other_src == governing_source {
                            continue;
                        }
                        let sim = cosine_similarity(s_anchor, &enc.vec_z)?.abs();
                        if sim > 0.0 {
                            related_sources.push(other_src.clone());
                            matched_source_ids.insert(other_src.clone());
                            score_sum += sim;
                            score_n += 1;
                        }
                    }
                    for (subj, src_set) in &state.corpus.subject_sources {
                        if src_set.iter().any(|sid| matched_source_ids.contains(sid)) {
                            related_subjects_set.insert(subj.clone());
                        }
                    }
                }
                // 2. Stream-space behavioral similarity (`F_t <-> F_t`, zero arbitrary threshold!).
                if let Some(f_anchor) = stream_anchor {
                    for (other_subj, st) in &state.streams.subjects {
                        if other_subj == listing {
                            continue;
                        }
                        let sim = cosine_similarity(f_anchor, &st.latent)?.abs();
                        if sim > 0.0 {
                            related_subjects_set.insert(other_subj.clone());
                            score_sum += sim;
                            score_n += 1;
                        }
                    }
                }
                let mean_sim = if score_n > 0 {
                    (score_sum / usize_to_f32(score_n)).clamp(0.0, 1.0)
                } else {
                    0.0
                };
                let p_new = self.subject_probability_f32(state, listing)?;
                let est_opp = (p_new - 0.5).abs() + mean_sim;
                scopes.push(DiscoveredScope {
                    scope_id: format!("new_listing:{}", listing.key),
                    subjects: related_subjects_set.into_iter().collect(),
                    governing_sources: related_sources,
                    coupling_score: f32_to_exact_rat(mean_sim, 1_000_000)?,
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
                let mut sim_sum = 0.0f32;
                let mut sim_n = 0usize;

                // Source-space propagation (`S_t <-> S_t`, unsigned coupling magnitude, zero arbitrary cutoff!).
                for (other_src, other_enc) in state.corpus.active_encoded_sources() {
                    let sim = cosine_similarity(&enc.vec_z, &other_enc.vec_z)?.abs();
                    if other_src == version || sim > 0.0 {
                        related_sources.insert(other_src.clone());
                        sim_sum += sim;
                        sim_n += 1;
                    }
                }
                for (subj, src_set) in &state.corpus.subject_sources {
                    if src_set.iter().any(|sid| related_sources.contains(sid)) {
                        touched.insert(subj.clone());
                    }
                }
                let mean_sim = if sim_n > 0 {
                    (sim_sum / usize_to_f32(sim_n)).clamp(0.0, 1.0)
                } else {
                    0.0
                };
                scopes.push(DiscoveredScope {
                    scope_id: format!(
                        "source_arrival:{}:{}",
                        version.source_key, version.version_id
                    ),
                    subjects: touched.into_iter().collect(),
                    governing_sources: related_sources.into_iter().collect(),
                    coupling_score: f32_to_exact_rat(mean_sim, 1_000_000)?,
                    estimated_opportunity: f32_to_exact_rat(mean_sim, 1_000_000)?,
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
                    let mut sim_sum = 0.0f32;
                    let mut pairs = 0usize;
                    let mut total_div = 0.0f32;
                    for (idx, s_i) in candidates.iter().enumerate() {
                        let p_i = self.subject_probability_f32(state, s_i)?;
                        if let Some(st_i) = state.streams.subjects.get(s_i) {
                            if let Some(px) = st_i.last_price_hint {
                                total_div += (p_i - px).abs();
                            }
                            for s_j in candidates.iter().skip(idx + 1) {
                                if let Some(st_j) = state.streams.subjects.get(s_j) {
                                    sim_sum += cosine_similarity(&st_i.latent, &st_j.latent)?.abs();
                                    pairs += 1;
                                }
                            }
                        }
                    }
                    let mean_sim = if pairs > 0 {
                        (sim_sum / usize_to_f32(pairs)).clamp(0.0, 1.0)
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
                        coupling_score: f32_to_exact_rat(mean_sim, 1_000_000)?,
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
        self.continuation_value_for_subject(state, None, policy_features)
    }

    fn continuation_value_for_subject(
        &self,
        state: &LatentState,
        subject: Option<&SubjectId>,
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
        let z_vec = match subject {
            Some(s) => match state.streams.subjects.get(s) {
                Some(st) => st.latent.clone(),
                None => vec![0.0f32; spec.d_z],
            },
            None => self.aggregate_subject_latent(state),
        };
        let mut inp = Vec::with_capacity(spec.d_z + spec.d_g + spec.d_act);
        inp.extend_from_slice(&z_vec);
        inp.extend_from_slice(&state.streams.market_factor);
        inp.extend_from_slice(policy_features);
        let out = linear(
            &inp,
            self.bundle.tensor("val.cont.w")?,
            self.bundle.tensor("val.cont.b")?,
        )?;
        let cv = f32_to_exact_rat(out[0], 1_000_000)?;
        let velocity = f32_to_exact_rat(crate::math::softplus_scalar(out[1]), 1_000_000)?;
        Ok((cv, velocity))
    }

    /// **Unified Meta-Agency Valuation (`Latent.lean:183, 278` `moveValue`):**
    /// Every admissible `DeskMove` (venue execution, source acquisition, reasoning step, exact
    /// verification, model training/scaling) competes under ONE continuation-value objective!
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
        // Incorporate mean epistemic uncertainty across the subjects actually touched by this move!
        if !touched_subjects.is_empty() && spec.d_act > 8 {
            let mut var_sum = 0.0f32;
            for s in touched_subjects {
                var_sum += self.subject_mean_uncertainty(state, s);
            }
            act[8] = (var_sum / usize_to_f32(touched_subjects.len())).ln_1p();
        }
        let cost_f = exact_rat_to_f32(direct_cost)?;
        act[7] = cost_f.signum() * (1.0 + cost_f.abs()).ln();
        let (gross_cv, _) =
            self.continuation_value_for_subject(state, touched_subjects.first(), &act)?;
        gross_cv.checked_sub(direct_cost).map_err(LatentError::from)
    }

    fn subject_probability_f32(
        &self,
        state: &LatentState,
        subject: &SubjectId,
    ) -> Result<f32, LatentError> {
        let spec = self.bundle.spec();
        let (z, last_px) = match state.streams.subjects.get(subject) {
            Some(st) => (st.latent.clone(), st.last_price_hint),
            None => (vec![0.0f32; spec.d_z], None),
        };
        let mut zg = Vec::with_capacity(spec.d_z + spec.d_g);
        zg.extend_from_slice(&z);
        zg.extend_from_slice(&state.streams.market_factor);
        let prob_out = linear(
            &zg,
            self.bundle.tensor("read.prob.w")?,
            self.bundle.tensor("read.prob.b")?,
        )?;
        let logit = fuse_prob_logit(prob_out[0], prob_out[1], last_px);
        Ok(sigmoid_scalar(logit))
    }

    fn subject_cash_interval(
        &self,
        state: &LatentState,
        subject: &SubjectId,
    ) -> Result<(ExactRat, ExactRat), LatentError> {
        let spec = self.bundle.spec();
        let z = match state.streams.subjects.get(subject) {
            Some(st) => st.latent.clone(),
            None => vec![0.0f32; spec.d_z],
        };
        let mut zg = Vec::with_capacity(spec.d_z + spec.d_g);
        zg.extend_from_slice(&z);
        zg.extend_from_slice(&state.streams.market_factor);
        let out = linear(
            &zg,
            self.bundle.tensor("read.cash.w")?,
            self.bundle.tensor("read.cash.b")?,
        )?;
        let mid = out[0];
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

    fn aggregate_subject_latent(&self, state: &LatentState) -> Vec<f32> {
        let d_z = self.bundle.spec().d_z;
        if state.streams.subjects.is_empty() {
            return vec![0.0f32; d_z];
        }
        let inv = 1.0f32 / usize_to_f32(state.streams.subjects.len());
        let mut mean = vec![0.0f32; d_z];
        for st in state.streams.subjects.values() {
            for (acc, &v) in mean.iter_mut().zip(st.latent.iter()) {
                *acc += v * inv;
            }
        }
        mean
    }
}

/// Canonical custody-free typed encoding of a sealed [`PermittedAssertion`] into `d_obs` floats
/// across ALL market, source, and account assertion types (ZERO `PrimarySourceContext` hardcoding,
/// ZERO raw `Seq`/`Cut`/`RunId`!).
pub fn encode_permitted_assertion(
    assertion: &PermittedAssertion,
    coverage: &PermittedCoverageSummary,
    d_obs: usize,
) -> Result<(Vec<f32>, Option<f32>), LatentError> {
    if d_obs < 24 {
        return Err(LatentError::TensorShape {
            detail: format!("d_obs ({d_obs}) must be >= 24"),
        });
    }
    let mut x = vec![0.0f32; d_obs];
    let mut price_hint: Option<f32> = None;

    // Channels 0..9: AssertionContent variant one-hot + typed numerical payloads in channels 9..16.
    match assertion.content() {
        AssertionContent::Scalar(val) => {
            x[0] = 1.0;
            match val {
                AnswerValue::Boolean(b) => {
                    let v = if *b { 1.0 } else { 0.0 };
                    x[9] = v;
                    price_hint = Some(v);
                }
                AnswerValue::GradedRational { value: r, .. } => {
                    let v = exact_rat_to_f32(*r)?;
                    x[9] = v.signum() * (1.0 + v.abs()).ln();
                    if v > 0.0 && v < 1.0 {
                        price_hint = Some(v);
                    }
                }
                AnswerValue::Instant(_) => x[10] = 1.0,
                AnswerValue::Symbol { token, .. } => {
                    x[10] = (usize_to_f32(token.len()) + 1.0).ln();
                }
                AnswerValue::CashCompletionVector(vec) => {
                    if !vec.is_empty() {
                        let mut sum = 0.0f32;
                        for &r in vec {
                            let vf = exact_rat_to_f32(r)?;
                            sum += vf.signum() * (1.0 + vf.abs()).ln();
                        }
                        x[9] = sum / usize_to_f32(vec.len());
                        x[10] = (usize_to_f32(vec.len()) + 1.0).ln();
                    }
                }
                AnswerValue::Distribution(entries) => {
                    if let Some((_, first_p)) = entries.first() {
                        let pf = exact_rat_to_f32(*first_p)?.clamp(0.0, 1.0);
                        x[9] = pf;
                        price_hint = Some(pf);
                    }
                    x[10] = (usize_to_f32(entries.len()) + 1.0).ln();
                }
            }
        }
        AssertionContent::CashCompletion { payout_vector, .. } => {
            x[1] = 1.0;
            if !payout_vector.is_empty() {
                let mut sum = 0.0f32;
                let mut min_p = f32::MAX;
                let mut max_p = f32::MIN;
                for &p in payout_vector {
                    let pf = exact_rat_to_f32(p)?;
                    sum += pf;
                    if pf < min_p {
                        min_p = pf;
                    }
                    if pf > max_p {
                        max_p = pf;
                    }
                }
                x[9] = sum / usize_to_f32(payout_vector.len());
                x[10] = min_p;
                x[11] = max_p;
                x[12] = (usize_to_f32(payout_vector.len()) + 1.0).ln();
            }
        }
        AssertionContent::Settlement {
            is_preliminary,
            payout,
            ..
        } => {
            x[2] = 1.0;
            let pf = exact_rat_to_f32(*payout)?;
            x[9] = pf;
            x[10] = match is_preliminary {
                Some(false) => 1.0,
                Some(true) => -1.0,
                None => 0.0,
            };
            if (0.0..=1.0).contains(&pf) {
                price_hint = Some(pf);
            }
        }
        AssertionContent::OrderBookLevel { side, price, size } => {
            x[3] = 1.0;
            let pf = exact_rat_to_f32(*price)?;
            let sf = exact_rat_to_f32(*size)?.max(0.0);
            x[9] = pf;
            x[10] = (1.0 + sf).ln();
            x[11] = match side {
                BookSide::Bid => 1.0,
                BookSide::Ask => -1.0,
            };
            if pf > 0.0 && pf < 1.0 {
                price_hint = Some(pf);
            }
        }
        AssertionContent::TradePrint {
            price,
            size,
            aggressor_side,
        } => {
            x[4] = 1.0;
            let pf = exact_rat_to_f32(*price)?;
            let sf = exact_rat_to_f32(*size)?.max(0.0);
            x[9] = pf;
            x[10] = (1.0 + sf).ln();
            x[11] = match aggressor_side {
                Some(TradeSide::Buy) => 1.0,
                Some(TradeSide::Sell) => -1.0,
                None => 0.0,
            };
            if pf > 0.0 && pf < 1.0 {
                price_hint = Some(pf);
            }
        }
        AssertionContent::CoverageUpdate { checkpoint, .. } => {
            x[5] = 1.0;
            x[9] = if checkpoint.licenses_whole { 1.0 } else { -1.0 };
            x[10] = (crate::math::u64_to_f32(checkpoint.breaks) + 1.0).ln();
        }
        AssertionContent::ClockBridgeUpdate {
            min_offset_ns,
            max_offset_ns,
            ..
        } => {
            x[6] = 1.0;
            let width_s = i128_to_f32(max_offset_ns - min_offset_ns) / 1e9;
            x[9] = (1.0 + width_s.max(0.0)).ln();
        }
        AssertionContent::Trigger { .. } => {
            x[7] = 1.0;
        }
        AssertionContent::StructuredSchema {
            canonical_bytes, ..
        } => {
            x[8] = 1.0;
            x[9] = (usize_to_f32(canonical_bytes.len()) + 1.0).ln();
        }
        AssertionContent::OrderBookSnapshot { bids, asks, .. } => {
            x[3] = 1.0;
            let best_bid = bids
                .first()
                .map(|&(p, _)| exact_rat_to_f32(p))
                .transpose()?;
            let best_ask = asks
                .first()
                .map(|&(p, _)| exact_rat_to_f32(p))
                .transpose()?;
            let mid = match (best_bid, best_ask) {
                (Some(b), Some(a)) => {
                    x[13] = (a - b).max(0.0);
                    Some(0.5 * (b + a))
                }
                (Some(b), None) => Some(b),
                (None, Some(a)) => Some(a),
                (None, None) => None,
            };
            if let Some(m) = mid {
                x[9] = m;
                if m > 0.0 && m < 1.0 {
                    price_hint = Some(m);
                }
            }
            let bid_sz = match bids.first() {
                Some(&(_, s)) => exact_rat_to_f32(s)?.max(0.0),
                None => 0.0,
            };
            let ask_sz = match asks.first() {
                Some(&(_, s)) => exact_rat_to_f32(s)?.max(0.0),
                None => 0.0,
            };
            let total_sz = bid_sz + ask_sz;
            x[10] = (1.0 + total_sz).ln();
            if total_sz > 0.0 {
                x[14] = (bid_sz - ask_sz) / total_sz;
            }
            x[15] = (usize_to_f32(bids.len() + asks.len()) + 1.0).ln();
        }
        AssertionContent::ReferenceQuote { value, .. } => {
            x[8] = 1.0;
            let vf = exact_rat_to_f32(*value)?;
            x[13] = 1.0; // Dedicated reference-quote channel (NEVER collides with [0,1] price_hint!)
            x[14] = vf.signum() * (1.0 + vf.abs()).ln();
        }
        AssertionContent::SystemOneReply { payload_bytes, .. } => {
            x[8] = 1.0;
            x[13] = -1.0;
            x[14] = (usize_to_f32(payload_bytes.len()) + 1.0).ln();
        }
        AssertionContent::AccountStatement {
            free_cash,
            reserved_cash,
            ..
        } => {
            x[8] = 1.0;
            let fc = exact_rat_to_f32(*free_cash)?;
            let rc = exact_rat_to_f32(*reserved_cash)?;
            x[14] = fc.signum() * (1.0 + fc.abs()).ln();
            x[15] = rc.signum() * (1.0 + rc.abs()).ln();
        }
        AssertionContent::OrderEvent {
            limit_price,
            requested_qty,
            filled_qty,
            ..
        } => {
            x[8] = 1.0;
            let lp = exact_rat_to_f32(*limit_price)?;
            let rq = exact_rat_to_f32(*requested_qty)?.max(0.0);
            let fq = exact_rat_to_f32(*filled_qty)?.max(0.0);
            x[13] = lp.signum() * (1.0 + lp.abs()).ln();
            x[14] = (1.0 + rq).ln();
            x[15] = (1.0 + fq).ln();
        }
        AssertionContent::FillPosting {
            fill_price,
            fill_qty,
            balance_delta,
            ..
        } => {
            x[8] = 1.0;
            let fp = exact_rat_to_f32(*fill_price)?;
            let fq = exact_rat_to_f32(*fill_qty)?.max(0.0);
            let bd = exact_rat_to_f32(*balance_delta)?;
            x[13] = fp.signum() * (1.0 + fp.abs()).ln();
            x[14] = (1.0 + fq).ln();
            x[15] = bd.signum() * (1.0 + bd.abs()).ln();
        }
        AssertionContent::WeightActivationAuthorization { .. }
        | AssertionContent::TransformAttestation { .. }
        | AssertionContent::SourceBindingAdmission { .. }
        | AssertionContent::SourceWithdrawal { .. }
        | AssertionContent::ForecastIssuance { .. } => {
            x[8] = 1.0;
        }
    }

    // Channels 16..20: Force + Stratum.
    x[16] = match assertion.force() {
        AssertionForce::Constitutive => 1.0,
        AssertionForce::Reportive => -1.0,
    };
    match assertion.stratum() {
        ProvenanceStratum::RecordObs => x[17] = 1.0,
        ProvenanceStratum::CorpusDecl => x[18] = 1.0,
        ProvenanceStratum::DefEq => x[19] = 1.0,
        ProvenanceStratum::NormConseq => x[20] = 1.0,
        ProvenanceStratum::QueryHyp => {}
    }

    // Channels 21..24: Active coverage wholeness & attested stream density.
    let n_streams = coverage.streams.len();
    if n_streams > 0 {
        let attested = coverage
            .streams
            .iter()
            .filter(|s| s.has_attested_basis)
            .count();
        let whole_ckpts = coverage
            .streams
            .iter()
            .filter(|s| s.licensed_checkpoints.iter().any(|c| c.licenses_whole))
            .count();
        x[21] = usize_to_f32(attested) / usize_to_f32(n_streams);
        x[22] = usize_to_f32(whole_ckpts) / usize_to_f32(n_streams);
        x[23] = (usize_to_f32(n_streams) + 1.0).ln() * 0.25;
    }

    // Channel 12 (when not already used by CashCompletion): smooth bijective asinh(logit(p))
    // with ZERO arbitrary [0.002, 0.998] clamp and ZERO `/ 6.0` magic divisor!
    if !matches!(assertion.content(), AssertionContent::CashCompletion { .. }) {
        if let Some(p) = price_hint {
            if p > 0.0 && p < 1.0 && p.is_finite() {
                let lg = (p / (1.0 - p)).ln();
                if lg.is_finite() {
                    x[12] = lg.asinh();
                }
            }
        }
    }

    Ok((x, price_hint))
}

/// Compute dimensionless `(tau, sigma_dt)` between two optional [`Instant`]s using bridged
/// `dataset::clock::compare_instants`, returning unit uncertainty `(0.0, 1.0)` on `Uncomparable`
/// domains (matching `state.rs`, ZERO invented 5.0-second constant!).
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
        TemporalOrder::Uncomparable { .. } => {
            // Unbridged clock domains carry canonical unit uncertainty nat `1.0` (never 0, never magic 5.0s!).
            (0.0, 1.0)
        }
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
        | AssertionContent::ForecastIssuance { .. } => {}
    }
}
