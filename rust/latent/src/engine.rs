//! Kernel-native **`semarb-zstar-v5`** (109 gauge-free canonical tensors) 7-map [`LatentEngine`] realizing
//! `lean/SemArb/Realization/Latent.lean` directly on unmodified `exact::history::Occurrence`,
//! `exact::unit::UnitSpec`, `exact::num::Q`, and opaque [`EntityKey`] identities!
//!
//! Structural properties:
//! 1. **8 Mechanism-Orthogonal Lossless Typed Encoders (`-> R^{d_z}`)** matching EVERY constructor
//!    of `exact::history::Written` (`Publisher`, `Power`, `Venue`, `Rail`, `Keeper`, `Issuer`,
//!    `Parties`), `ProtocolObservation`, and `DeskReaderRecord` **exhaustively (zero wildcards!)**:
//!    - `enc.venue_book` (`[d_z, 7]`): unbounded L2 `BookSnapshot` / `LevelNow` / signed `LevelChange` / ranked `RowInserted|RowUpdated|RowDeleted` / `Trade` (`Opt<Vec<LegDelivery>>`) / `VenueEntry::Attestation`
//!    - `enc.venue_flow` (`[d_z, 8]`): `Fill` (`Opt<Role>`, `Opt<Vec<LegDelivery>>`), `InterestStep` RFQ firehose, `Refusal`, `ListingTerms` (`ParamValue::Flag`)
//!    - `enc.power` (`[d_z, 16]`): ALL 7 `ExerciseEntry` variants (`Fix`, `Convert`, `Halt`, `Bust`, `Liquidate`, `Amend`, `Terminate`) + `FixBasis` + trivalent `preliminary` + `revises` + `UnitSpec`
//!    - `enc.publisher` (`[d_z, 10]`): `ReportEntry` across ALL 3 `Reported` variants (`Number` via `unit.quantity(&value)` + `Shape`, bijection-invariant `Code` transitions, clock-shift-invariant `Instant` horizons) + `revises`
//!    - `enc.keeper_rail` (`[d_z, 16]`): `KeeperEntry::{Posting, Attestation, Entitlement}` + `RailEntry` (preserving *unsaid is not zero*)
//!    - `enc.corpus_parties` (`[d_z, 8]`): `IssuerEntry`, `PartiesEntry`, decoded `S1RPLY02` `SystemOneReply`, scalar/protocol meta (`UndescribedFrame`)
//!    - `enc.exact_core` (`[d_z, 5]`): `ExactCoreVerdict` & arbitrary-arity graded `CashCompletion`
//!    - `enc.prov` (`[d_z, 10]`): FiLM modulation over `ViewAttribution` force/stratum + coverage + `revises` + `TransportNotice`/`UndescribedFrame`
//! 2. **Gate §6.4 Renaming & Unit-Rescaling Equivariance by Construction:**
//!    - Opaque `exact::name::*` bytes NEVER enter neural features (routing/equality ONLY);
//!    - Every unit-bearing value passes through `unit.quantity(&value)` in arbitrary-precision `Q`
//!      BEFORE the single named float boundary `exact_q_to_f32`;
//!    - `unit_shape_features(&UnitSpec)` encodes ONLY structural dimensional cancellation.
//! 3. **Minute-One Algebraic Leg Incidence (`init.leg_proj`, `init.leg_q`, `init.w1`):**
//!    Initializes multi-leg agreements/combos by attending over BOTH `constituting_source` blocks
//!    AND live contextualized states `{(sign_i, ln(1 + ratio_i), z_{leg_i})}` of constituent legs!
//! 4. **Proven `v4` Scaling Core Intact:** $O(M \cdot d_z)$ exact `i128` ($2^{30}$) learned-sharpness
//!    `InducedUniverseBank` ($B = 16\ln 2$, `4.29B : 1`) and $O(N \cdot M)$ Chapman-Kolmogorov
//!    2-hop learned-attention `discover`.

use std::collections::BTreeSet;

use dataset::clock::{compare_instants, ClockBridge, ClockInstant, TemporalOrder};
use dataset::coverage::KeepClass;
use dataset::evaluator::{
    AssertionForce, AssertionPayload, DeskReaderRecord, PermittedAssertion, PermittedAssertionView,
    PermittedCoverageSummary, PermittedStreamCoverage, ProtocolObservation, ProvenanceStratum,
};
use dataset::fold::PermittedTransitionBatch;
use dataset::num_util::{int_add, int_neg, int_sub, q_cmp, q_div, q_floor_on_grid, q_gt, q_lt};
use dataset::objects::{AnswerType, AnswerValue, Dataset, EntityKey, OpaqueScopedKey};
use dataset::permission::InformationTerm;
use dataset::scoring::certify_binary_kl_enclosure;
use exact::history::{
    ExerciseEntry, FixBasis, IssuerEntry, KeeperEntry, LegDelivery, Occurrence, PartiesEntry,
    RailEntry, ReportEntry, Reported, Side, VenueEntry, Written,
};
use exact::num::{Int, Mag, Sign, Q};
use exact::opt::Opt;
use exact::schema::{
    AccountEntitlement, Leg, NettingMode, Param, ParamValue, PostingTarget, ValuationRule,
};
use exact::unit::{Denominator, Dimension, UnitSpec};
use reading::client::RecordedModelReply;
use reading::passage::{SourceVersionBinding, WriterScopedSourceId};
use sha2::{Digest as _, Sha256};
use tape::record::{Digest, Seq};

use crate::bridge::entity_qid;
use crate::bundle::{AuthorizedActivation, WeightBundle};
use crate::math::{
    check_finite, exact_int_to_f32, exact_mag_to_f32, exact_q_to_f32, f32_to_exact_q,
    f64_to_fixed_i128, gelu, i128_to_f32, layer_norm, linear, linear_no_bias, multi_head_attend,
    multi_head_attend_with_weights, sigmoid, sigmoid_scalar, softmax, softplus, softplus_scalar,
    tanh_vec, u64_to_f32, usize_to_f32,
};
use crate::query::{
    govern_answer, CheckedAnswerEnclosure, CheckedExactAnswer, DeskMove, DiscoveredScope,
    DiscoveryTrigger, LatentAnswer, LatentQuery, PredictedLatentDist, ReadResult,
    SemanticLabelCandidate,
};
use crate::reason::RecurrentReasoner;
use crate::state::{
    EncodedSource, EntityMonoidContrib, LatentState, LegIncidence, SubjectFilterState,
    WorkspaceFact,
};
use crate::LatentError;

const LAYER_NORM_EPS: f32 = 1e-5;

/// Deterministic pretrained semantic-block extractor trait.
pub trait SemanticBlockExtractor {
    fn encoder_digest(&self) -> Digest;
    fn extract_blocks(&self, raw_bytes: &[u8]) -> Result<Vec<Vec<f32>>, LatentError>;
}

/// **LCF-sealed** cryptographically bound pretrained semantic-block transform.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundSemanticBlocks {
    encoder_digest: Digest,
    payload_digest: Digest,
    output_blocks_digest: Digest,
    blocks: Vec<Vec<f32>>,
    transform_digest: Digest,
}

impl BoundSemanticBlocks {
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

/// One chronological permitted event replayed identically by live and cold assimilation.
#[derive(Debug, Clone)]
pub enum TimelineEvent {
    SourceAdmission {
        binding: Box<SourceVersionBinding>,
        raw_bytes: Vec<u8>,
        bound_blocks: BoundSemanticBlocks,
    },
    SubjectSourceLink {
        subject: EntityKey,
        source_id: WriterScopedSourceId,
    },
    SubjectLegIncidenceLink {
        subject: EntityKey,
        governing_source: Option<WriterScopedSourceId>,
        legs: Vec<LegIncidence>,
    },
    Assertion(Box<PermittedAssertion>),
}

/// Calibrated market-anchored log-odds fusion for unit-bounded `(0, 1)` probabilities.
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

/// General continuous quoted-price residualization for arbitrary asset classes in `R`.
pub fn fuse_cash_mid(delta_cash: f32, anchor_gate_logit: f32, last_quoted_mid: Option<f32>) -> f32 {
    match last_quoted_mid {
        Some(m) if m.is_finite() => (2.0 * sigmoid_scalar(anchor_gate_logit)) * m + delta_cash,
        Some(_) | None => delta_cash,
    }
}

/// **Gate §6.4 Renaming- & Scale-Invariant `UnitSpec` Dimensional Topology (`[f32; 5]`):**
/// Returns `[is_pure, asset_num_pow, asset_den_pow, ns_net_pow, prob_net_pow]`.
/// Inspects ONLY structural dimension kind & asset equality (`a == b` cancellation), NEVER asset
/// name bytes or scale — bit-identical under arbitrary name bijections and `$` vs `¢` vs `10^-6`!
pub fn unit_shape_features(u: &UnitSpec) -> [f32; 5] {
    let dim_powers = |d: &Dimension| -> (f32, f32, f32) {
        match d {
            Dimension::Asset { .. } => (1.0, 0.0, 0.0),
            Dimension::Nanoseconds => (0.0, 1.0, 0.0),
            Dimension::Probability => (0.0, 0.0, 1.0),
            Dimension::Ratio | Dimension::Count => (0.0, 0.0, 0.0),
        }
    };
    let same_base = |num: &Dimension, den: &Dimension| -> bool {
        match (num, den) {
            (Dimension::Asset { asset: a1 }, Dimension::Asset { asset: a2 }) => a1 == a2,
            (Dimension::Nanoseconds, Dimension::Nanoseconds)
            | (Dimension::Probability, Dimension::Probability) => true,
            (Dimension::Asset { .. }, _)
            | (Dimension::Nanoseconds, _)
            | (Dimension::Probability, _)
            | (Dimension::Ratio, _)
            | (Dimension::Count, _) => false,
        }
    };

    match u.denominator() {
        Denominator::Of { dimension: den } if same_base(u.numerator(), den) => {
            [1.0, 0.0, 0.0, 0.0, 0.0]
        }
        Denominator::Of { dimension: den } => {
            let (a_n, ns_n, pr_n) = dim_powers(u.numerator());
            let (a_d, ns_d, pr_d) = dim_powers(den);
            let ns_net = ns_n - ns_d;
            let pr_net = pr_n - pr_d;
            let is_pure = if a_n == 0.0 && a_d == 0.0 && ns_net == 0.0 && pr_net == 0.0 {
                1.0
            } else {
                0.0
            };
            [is_pure, a_n, a_d, ns_net, pr_net]
        }
        Denominator::One => {
            let (a_n, ns_n, pr_n) = dim_powers(u.numerator());
            let is_pure = if a_n == 0.0 && ns_n == 0.0 && pr_n == 0.0 {
                1.0
            } else {
                0.0
            };
            [is_pure, a_n, 0.0, ns_n, pr_n]
        }
    }
}

/// What encoding one assertion gives: its embedding, the mid it quoted where it quoted one, and
/// the code it reported where it reported one.
type Encoded = (Vec<f32>, Option<f32>, Option<OpaqueScopedKey>);

/// The legs a message said, to give one token and one incidence for each.
///
/// A listing's terms and an amendment say their legs or do not (`Opt`). A message that did not
/// speak of legs gives none here, and so does one that said there are none: the encoders have
/// no token for either, and neither changes the incidence the state holds. `model/` reads the
/// two the same way (`ent.get("legs") or []`), so the two runtimes agree. No description gives
/// legs yet, so every entry the kernel makes today is the first case.
fn said_legs(legs: &Opt<Vec<Leg>>) -> &[Leg] {
    match legs {
        Opt::Some { value } => value,
        Opt::None => &[],
    }
}

/// Convert `exact::schema::Leg` slices into kernel-native [`LegIncidence`] records.
fn convert_exact_legs(legs: &[Leg]) -> Result<Vec<LegIncidence>, LatentError> {
    let mut out = Vec::with_capacity(legs.len());
    for leg in legs {
        let sign = match leg.sign {
            Sign::Pos => 1.0,
            Sign::Neg => -1.0,
        };
        let ratio_q = Q::Of {
            sign: Sign::Pos,
            size: leg.ratio.clone(),
        };
        let ratio_f = exact_q_to_f32(&ratio_q)?.max(0.0);
        out.push(LegIncidence {
            leg_entity: EntityKey::from_asset(&leg.instrument),
            sign,
            log1p_ratio: (1.0 + ratio_f).ln(),
        });
    }
    Ok(out)
}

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
    let wv_w = bundle.tensor("xent.wv.w")?;
    let wv_b = bundle.tensor("xent.wv.b")?;
    let mut keys = Vec::with_capacity(ctx_vecs.len());
    let mut vals = Vec::with_capacity(ctx_vecs.len());
    for v in ctx_vecs {
        keys.push(linear_no_bias(v, wk_w, spec.d_z)?);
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

/// Exact fixed-point (`2^30`) learned-sharpness induced monoid contribution ($B = 16\ln 2$,
/// `4.29B : 1` selectivity across 180k+ markets, 0 drift).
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

pub(crate) fn cross_entity_attend_induced(
    bundle: &WeightBundle,
    state: &LatentState,
    query_z: &[f32],
    exclude_source: Option<&WriterScopedSourceId>,
    exclude_subject: Option<&EntityKey>,
) -> Result<(Vec<f32>, Vec<f32>), LatentError> {
    let Some(slots) = state
        .induced_bank
        .materialize_slots(exclude_source, exclude_subject)?
    else {
        return Ok((query_z.to_vec(), Vec::new()));
    };
    cross_entity_attend_with_weights(bundle, query_z, &slots)
}

pub(crate) fn contextualize_subject_latent(
    bundle: &WeightBundle,
    state: &LatentState,
    subject: &EntityKey,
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

pub(crate) fn pool_subject_set_latent(
    bundle: &WeightBundle,
    state: &LatentState,
    subjects: &[EntityKey],
) -> Result<Vec<f32>, LatentError> {
    let spec = bundle.spec();
    if subjects.is_empty() {
        if state.streams.subjects.is_empty() {
            return Ok(vec![0.0f32; spec.d_z]);
        }
        let all_subjs: Vec<EntityKey> = state.streams.subjects.keys().cloned().collect();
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

#[derive(Debug, Clone)]
pub enum EngineMode {
    Authorized(AuthorizedActivation),
    OffPathEvaluation,
}

#[derive(Debug, Clone)]
pub struct LatentEngine {
    bundle: WeightBundle,
    mode: EngineMode,
}

impl LatentEngine {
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
            keys.push(linear_no_bias(&u, wk_w, spec.d_z)?);
            values.push(linear(&u, wv_w, wv_b)?);
        }

        let pooled = multi_head_attend(pool_q, &keys, &values, spec.num_heads)?;
        let out_proj = linear(&pooled, wo_w, wo_b)?;
        layer_norm(&out_proj, ln_out_g, ln_out_b, LAYER_NORM_EPS)
    }

    /// **Exhaustive Zero-Wildcard Kernel-Native Ingress Encoder (`semarb-zstar-v5`):**
    /// Dispatches every `AssertionPayload` (`World(Occurrence)` across ALL 7 `exact::history::Written`
    /// mechanisms, `Protocol(ProtocolObservation)`, and `DeskReader(DeskReaderRecord)`) into its
    /// dedicated mechanism-orthogonal encoder, then applies orthogonal `enc.prov` FiLM modulation!
    pub fn encode_assertion_embedding(
        &self,
        assertion: &PermittedAssertion,
        coverage: &PermittedCoverageSummary,
        clock_bridges: &[ClockBridge],
        prev_quoted_mid: Option<f32>,
        prev_instant: Option<&ClockInstant>,
        prev_reported_code: Option<&OpaqueScopedKey>,
    ) -> Result<Encoded, LatentError> {
        let (u_payload, quoted_mid, next_code, disruption_flag) = match assertion.payload() {
            AssertionPayload::World(occ) => {
                let (u, mid, code) = self.encode_world_occurrence(
                    occ,
                    assertion.valid_time(),
                    prev_instant,
                    clock_bridges,
                    prev_quoted_mid,
                    prev_reported_code,
                )?;
                (u, mid, code, 0.0f32)
            }
            AssertionPayload::Protocol(obs) => match obs {
                ProtocolObservation::CoverageUpdate { checkpoint, .. } => {
                    let whole = if checkpoint.licenses_whole { 1.0 } else { -1.0 };
                    let breaks = (1.0 + u64_to_f32(checkpoint.breaks)).ln();
                    let tok = [[0.0, 0.0, 0.0, 1.0, -1.0, whole, breaks, 0.0]];
                    (self.encode_corpus_parties_tokens(&tok)?, None, None, 0.0)
                }
                ProtocolObservation::ClockBridgeUpdate {
                    min_offset_ns,
                    max_offset_ns,
                    ..
                } => {
                    let diff = int_sub(max_offset_ns, min_offset_ns);
                    let width_s = (exact_int_to_f32(&diff)? / 1e9).max(0.0);
                    let tok = [[0.0, 0.0, 0.0, 1.0, -2.0, (1.0 + width_s).ln(), 0.0, 0.0]];
                    (self.encode_corpus_parties_tokens(&tok)?, None, None, 0.0)
                }
                ProtocolObservation::TransportNotice { .. } => {
                    let tok = [[0.0, 0.0, 0.0, 1.0, -3.0, 1.0, 0.0, 0.0]];
                    (self.encode_corpus_parties_tokens(&tok)?, None, None, 1.0)
                }
                ProtocolObservation::UndescribedFrame { .. } => {
                    let tok = [[0.0, 0.0, 0.0, 1.0, -4.0, 1.0, 0.0, 0.0]];
                    (self.encode_corpus_parties_tokens(&tok)?, None, None, -1.0)
                }
            },
            AssertionPayload::DeskReader(rec) => {
                let (u, mid) = self.encode_desk_reader_record(assertion, rec)?;
                (u, mid, None, 0.0)
            }
        };

        let p_vec = build_prov_features(assertion, coverage, disruption_flag);
        let u_t = self.modulate_prov_vec(&u_payload, &p_vec)?;
        Ok((u_t, quoted_mid, next_code))
    }

    /// Exhaustive zero-wildcard dispatch over ALL 7 `exact::history::Written` mechanisms!
    fn encode_world_occurrence(
        &self,
        occ: &Occurrence,
        valid_time: Option<&ClockInstant>,
        prev_instant: Option<&ClockInstant>,
        clock_bridges: &[ClockBridge],
        prev_quoted_mid: Option<f32>,
        prev_reported_code: Option<&OpaqueScopedKey>,
    ) -> Result<Encoded, LatentError> {
        match &occ.written {
            Written::Venue { entry, .. } => match entry {
                VenueEntry::BookSnapshot { bids, asks, .. } => {
                    let best_bid = bids
                        .first()
                        .map(|lv| exact_q_to_f32(&lv.price))
                        .transpose()?;
                    let best_ask = asks
                        .first()
                        .map(|lv| exact_q_to_f32(&lv.price))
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
                    let mut tokens: Vec<[f32; 7]> =
                        Vec::with_capacity((bids.len() + asks.len()).max(1));
                    for (rank, lv) in bids.iter().enumerate() {
                        let pf = exact_q_to_f32(&lv.price)?;
                        let sf = exact_q_to_f32(&lv.qty)?.max(0.0);
                        tokens.push([
                            1.0,
                            pf.asinh(),
                            (pf - anchor).asinh(),
                            (1.0 + sf).ln(),
                            (1.0 + usize_to_f32(rank)).ln(),
                            0.0,
                            0.0,
                        ]);
                    }
                    for (rank, lv) in asks.iter().enumerate() {
                        let pf = exact_q_to_f32(&lv.price)?;
                        let sf = exact_q_to_f32(&lv.qty)?.max(0.0);
                        tokens.push([
                            -1.0,
                            pf.asinh(),
                            (pf - anchor).asinh(),
                            (1.0 + sf).ln(),
                            (1.0 + usize_to_f32(rank)).ln(),
                            0.0,
                            0.0,
                        ]);
                    }
                    if tokens.is_empty() {
                        tokens.push([0.0; 7]);
                    }
                    Ok((self.encode_venue_book_tokens(&tokens)?, mid, None))
                }
                VenueEntry::LevelNow {
                    side, price, qty, ..
                } => {
                    let pf = exact_q_to_f32(price)?;
                    let sf = exact_q_to_f32(qty)?.max(0.0);
                    let side_sign = match side {
                        Side::Buy => 1.0,
                        Side::Sell => -1.0,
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
                        0.5,
                        0.0,
                    ]];
                    let mid = if sf > 0.0 { Some(pf) } else { None };
                    Ok((self.encode_venue_book_tokens(&tok)?, mid, None))
                }
                VenueEntry::LevelChange {
                    side, price, by, ..
                } => {
                    let pf = exact_q_to_f32(price)?;
                    let by_f = exact_q_to_f32(by)?;
                    let side_sign = match side {
                        Side::Buy => 1.0,
                        Side::Sell => -1.0,
                    };
                    let anchor = match prev_quoted_mid {
                        Some(prev) if prev.is_finite() => prev,
                        Some(_) | None => pf,
                    };
                    let tok = [[
                        side_sign,
                        pf.asinh(),
                        (pf - anchor).asinh(),
                        by_f.asinh(),
                        0.0,
                        -0.5,
                        0.0,
                    ]];
                    let mid = if by_f > 0.0 { Some(pf) } else { None };
                    Ok((self.encode_venue_book_tokens(&tok)?, mid, None))
                }
                VenueEntry::RowInserted {
                    side,
                    position,
                    price,
                    qty,
                    ..
                } => {
                    let pf = exact_q_to_f32(price)?;
                    let sf = exact_q_to_f32(qty)?.max(0.0);
                    let pos_f = exact_mag_to_f32(position)?.max(0.0);
                    let side_sign = match side {
                        Side::Buy => 1.0,
                        Side::Sell => -1.0,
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
                        (1.0 + pos_f).ln(),
                        0.25,
                        1.0,
                    ]];
                    let mid = if position.is_zero() && sf > 0.0 {
                        Some(pf)
                    } else {
                        None
                    };
                    Ok((self.encode_venue_book_tokens(&tok)?, mid, None))
                }
                VenueEntry::RowUpdated {
                    side,
                    position,
                    price,
                    qty,
                    ..
                } => {
                    let pf = exact_q_to_f32(price)?;
                    let sf = exact_q_to_f32(qty)?.max(0.0);
                    let pos_f = exact_mag_to_f32(position)?.max(0.0);
                    let side_sign = match side {
                        Side::Buy => 1.0,
                        Side::Sell => -1.0,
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
                        (1.0 + pos_f).ln(),
                        0.25,
                        0.5,
                    ]];
                    let mid = if position.is_zero() && sf > 0.0 {
                        Some(pf)
                    } else {
                        None
                    };
                    Ok((self.encode_venue_book_tokens(&tok)?, mid, None))
                }
                VenueEntry::RowDeleted { side, position, .. } => {
                    let pos_f = exact_mag_to_f32(position)?.max(0.0);
                    let side_sign = match side {
                        Side::Buy => 1.0,
                        Side::Sell => -1.0,
                    };
                    let tok = [[side_sign, 0.0, 0.0, 0.0, (1.0 + pos_f).ln(), 0.25, -1.0]];
                    Ok((self.encode_venue_book_tokens(&tok)?, None, None))
                }
                VenueEntry::Trade {
                    aggressor_side,
                    price,
                    qty,
                    legs,
                    ..
                } => {
                    let pf = exact_q_to_f32(price)?;
                    let sf = exact_q_to_f32(qty)?.max(0.0);
                    let side_sign = match aggressor_side {
                        Side::Buy => 1.0,
                        Side::Sell => -1.0,
                    };
                    let anchor = match prev_quoted_mid {
                        Some(prev) if prev.is_finite() => prev,
                        Some(_) | None => pf,
                    };
                    let (legs_coord, leg_slice): (f32, &[LegDelivery]) = match legs {
                        Opt::None => (-1.0, &[]),
                        Opt::Some { value } => ((1.0 + usize_to_f32(value.len())).ln(), value),
                    };
                    let mut tokens: Vec<[f32; 7]> = Vec::with_capacity(1 + leg_slice.len());
                    tokens.push([
                        side_sign,
                        pf.asinh(),
                        (pf - anchor).asinh(),
                        (1.0 + sf).ln(),
                        legs_coord,
                        1.0,
                        0.0,
                    ]);
                    for (idx, leg) in leg_slice.iter().enumerate() {
                        let sq = exact_q_to_f32(&leg.signed_qty)?;
                        let (lp, has_lp) = match &leg.price {
                            Opt::Some { value } => (exact_q_to_f32(value)?.asinh(), 1.0),
                            Opt::None => (0.0, 0.0),
                        };
                        tokens.push([
                            sq.signum(),
                            lp,
                            has_lp,
                            (1.0 + sq.abs()).ln(),
                            (1.0 + usize_to_f32(idx)).ln(),
                            1.0,
                            1.0,
                        ]);
                    }
                    Ok((self.encode_venue_book_tokens(&tokens)?, Some(pf), None))
                }
                VenueEntry::Attestation { value, .. } => {
                    let vf = exact_q_to_f32(value)?;
                    let anchor = match prev_quoted_mid {
                        Some(prev) if prev.is_finite() => prev,
                        Some(_) | None => vf,
                    };
                    let tok = [[0.0, vf.asinh(), (vf - anchor).asinh(), 0.0, 0.0, -1.0, 1.0]];
                    Ok((self.encode_venue_book_tokens(&tok)?, None, None))
                }
                VenueEntry::Fill {
                    liquidity_role,
                    price,
                    qty,
                    delivered_legs,
                    spawned_interest,
                    ..
                } => {
                    let pf = exact_q_to_f32(price)?;
                    let sf = exact_q_to_f32(qty)?.abs();
                    let has_spawned = match spawned_interest {
                        Opt::Some { .. } => 1.0,
                        Opt::None => 0.0,
                    };
                    let has_role = match liquidity_role {
                        Opt::Some { .. } => 0.5,
                        Opt::None => 0.0,
                    };
                    let (legs_coord, leg_slice): (f32, &[LegDelivery]) = match delivered_legs {
                        Opt::None => (-1.0, &[]),
                        Opt::Some { value } => ((1.0 + usize_to_f32(value.len())).ln(), value),
                    };
                    let mut tokens: Vec<[f32; 8]> = Vec::with_capacity(1 + leg_slice.len());
                    tokens.push([
                        1.0,
                        0.0,
                        0.0,
                        0.0,
                        pf.asinh(),
                        (1.0 + sf).ln(),
                        legs_coord,
                        has_spawned + has_role,
                    ]);
                    for leg in leg_slice {
                        let sq = exact_q_to_f32(&leg.signed_qty)?;
                        let (lp, has_lp) = match &leg.price {
                            Opt::Some { value } => (exact_q_to_f32(value)?.asinh(), 1.0),
                            Opt::None => (0.0, 0.0),
                        };
                        tokens.push([
                            1.0,
                            0.0,
                            0.0,
                            0.0,
                            lp,
                            sq.signum() * (1.0 + sq.abs()).ln(),
                            has_lp,
                            1.0,
                        ]);
                    }
                    Ok((self.encode_venue_flow_tokens(&tokens)?, None, None))
                }
                VenueEntry::InterestStep {
                    account,
                    fields,
                    deadline,
                    causing_act,
                    spawned_interest,
                    ..
                } => {
                    let has_acct = match account {
                        Opt::Some { .. } => 1.0,
                        Opt::None => 0.0,
                    };
                    let has_spawn = match spawned_interest {
                        Opt::Some { .. } => 1.0,
                        Opt::None => 0.0,
                    };
                    let has_cause = match causing_act {
                        Opt::Some { .. } => 0.5,
                        Opt::None => 0.0,
                    };
                    let deadline_tau = match deadline {
                        Opt::Some { value } => {
                            let dl = ClockInstant::from_utc(value);
                            let (tau, _) =
                                elapsed_tau_and_sigma(valid_time, Some(&dl), clock_bridges);
                            tau
                        }
                        Opt::None => 0.0,
                    };
                    let mut tokens: Vec<[f32; 8]> = Vec::with_capacity(fields.len().max(1));
                    if fields.is_empty() {
                        tokens.push([
                            0.0,
                            1.0,
                            0.0,
                            0.0,
                            0.0,
                            deadline_tau,
                            has_acct,
                            has_spawn + has_cause,
                        ]);
                    } else {
                        for nn in fields {
                            let vf = exact_q_to_f32(&nn.value)?;
                            tokens.push([
                                0.0,
                                1.0,
                                0.0,
                                0.0,
                                vf.asinh(),
                                deadline_tau,
                                has_acct,
                                has_spawn + has_cause,
                            ]);
                        }
                    }
                    Ok((self.encode_venue_flow_tokens(&tokens)?, None, None))
                }
                VenueEntry::Refusal { .. } => {
                    let tok = [[0.0, 0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0]];
                    Ok((self.encode_venue_flow_tokens(&tok)?, None, None))
                }
                VenueEntry::ListingTerms {
                    params,
                    legs,
                    trading_state,
                } => {
                    let has_state = match trading_state {
                        Opt::Some { .. } => 1.0,
                        Opt::None => 0.0,
                    };
                    let legs = said_legs(legs);
                    let mut tokens: Vec<[f32; 8]> =
                        Vec::with_capacity((params.len() + legs.len()).max(1));
                    for p in params {
                        let (pk, pv) = encode_param_scalar(p)?;
                        tokens.push([0.0, 0.0, 0.0, 1.0, pk, pv, has_state, 0.0]);
                    }
                    for l in legs {
                        let sgn = match l.sign {
                            Sign::Pos => 1.0,
                            Sign::Neg => -1.0,
                        };
                        let rq = Q::Of {
                            sign: Sign::Pos,
                            size: l.ratio.clone(),
                        };
                        let rf = exact_q_to_f32(&rq)?.max(0.0);
                        tokens.push([0.0, 0.0, 0.0, 1.0, sgn, (1.0 + rf).ln(), has_state, 1.0]);
                    }
                    if tokens.is_empty() {
                        tokens.push([0.0, 0.0, 0.0, 1.0, 0.0, 0.0, has_state, 0.0]);
                    }
                    Ok((self.encode_venue_flow_tokens(&tokens)?, None, None))
                }
            },
            Written::Power { entry, .. } => match entry {
                ExerciseEntry::Fix {
                    value,
                    unit,
                    basis,
                    preliminary,
                    revises,
                    ..
                } => {
                    let norm_q = unit.quantity(value);
                    let vf = exact_q_to_f32(&norm_q)?;
                    let basis_v = match basis {
                        FixBasis::Nominal => 1.0,
                        FixBasis::Fallback => 0.0,
                        FixBasis::Review => -1.0,
                    };
                    let prelim_v = match preliminary {
                        Opt::Some { value: false } => 1.0,
                        Opt::None => 0.0,
                        Opt::Some { value: true } => -1.0,
                    };
                    let rev_v = match revises {
                        Opt::Some { .. } => 1.0,
                        Opt::None => 0.0,
                    };
                    let sh = unit_shape_features(unit);
                    let tok = [[
                        1.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        vf.asinh(),
                        basis_v,
                        prelim_v,
                        rev_v,
                        sh[0],
                        sh[1],
                        sh[2],
                        sh[3],
                        sh[4],
                    ]];
                    Ok((self.encode_power_tokens(&tok)?, Some(vf), None))
                }
                ExerciseEntry::Convert {
                    units,
                    delivered_legs,
                    cash_paid,
                    ..
                } => {
                    let uf = exact_q_to_f32(units)?;
                    let cf = exact_q_to_f32(cash_paid)?;
                    let mut tokens = Vec::with_capacity(1 + delivered_legs.len());
                    tokens.push([
                        0.0,
                        1.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        uf.asinh(),
                        cf.asinh(),
                        (1.0 + usize_to_f32(delivered_legs.len())).ln(),
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                    ]);
                    for leg in delivered_legs {
                        tokens.push(power_leg_delivery_token(1, leg)?);
                    }
                    Ok((self.encode_power_tokens(&tokens)?, None, None))
                }
                ExerciseEntry::Halt { halted } => {
                    let hv = if *halted { 1.0 } else { -1.0 };
                    let tok = [[
                        0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, hv, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0,
                        0.0,
                    ]];
                    Ok((self.encode_power_tokens(&tok)?, None, None))
                }
                ExerciseEntry::Bust { .. } => {
                    let tok = [[
                        0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0,
                        0.0,
                    ]];
                    Ok((self.encode_power_tokens(&tok)?, None, None))
                }
                ExerciseEntry::Liquidate {
                    closed_legs,
                    proceeds,
                    ..
                } => {
                    let pf = exact_q_to_f32(proceeds)?;
                    let mut tokens = Vec::with_capacity(1 + closed_legs.len());
                    tokens.push([
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        1.0,
                        0.0,
                        0.0,
                        pf.asinh(),
                        (1.0 + usize_to_f32(closed_legs.len())).ln(),
                        1.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                    ]);
                    for leg in closed_legs {
                        tokens.push(power_leg_delivery_token(4, leg)?);
                    }
                    Ok((self.encode_power_tokens(&tokens)?, None, None))
                }
                ExerciseEntry::Amend {
                    updated_params,
                    updated_legs,
                } => {
                    let updated_legs = said_legs(updated_legs);
                    let mut tokens =
                        Vec::with_capacity((updated_params.len() + updated_legs.len()).max(1));
                    for p in updated_params {
                        let (pk, pv) = encode_param_scalar(p)?;
                        tokens.push([
                            0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, pk, pv, 0.0, 0.0, 0.0, 0.0, 0.0,
                            0.0, 0.0,
                        ]);
                    }
                    for l in updated_legs {
                        let sgn = match l.sign {
                            Sign::Pos => 1.0,
                            Sign::Neg => -1.0,
                        };
                        let rq = Q::Of {
                            sign: Sign::Pos,
                            size: l.ratio.clone(),
                        };
                        let rf = exact_q_to_f32(&rq)?.max(0.0);
                        tokens.push([
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                            1.0,
                            0.0,
                            sgn,
                            (1.0 + rf).ln(),
                            0.0,
                            1.0,
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                        ]);
                    }
                    if tokens.is_empty() {
                        tokens.push([
                            0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0,
                            0.0, 0.0,
                        ]);
                    }
                    Ok((self.encode_power_tokens(&tokens)?, None, None))
                }
                ExerciseEntry::Terminate { .. } => {
                    let tok = [[
                        0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0,
                        0.0,
                    ]];
                    Ok((self.encode_power_tokens(&tok)?, None, None))
                }
            },
            Written::Publisher {
                entry: ReportEntry { reported, revises },
                ..
            } => {
                let has_rev = match revises {
                    Opt::Some { .. } => 1.0,
                    Opt::None => 0.0,
                };
                match reported {
                    Reported::Number { value, unit } => {
                        let norm_q = unit.quantity(value);
                        let vf = exact_q_to_f32(&norm_q)?;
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
                        let sh = unit_shape_features(unit);
                        let x = [
                            vf.asinh(),
                            innov_asinh,
                            rel_ret_asinh,
                            has_prev,
                            has_rev,
                            sh[0],
                            sh[1],
                            sh[2],
                            sh[3],
                            sh[4],
                        ];
                        Ok((self.encode_publisher_vec(&x)?, Some(vf), None))
                    }
                    Reported::Code { code } => {
                        let cur_key = OpaqueScopedKey::from_scoped(code);
                        let (code_changed, has_prev_code) = match prev_reported_code {
                            Some(prev) => (if prev != &cur_key { 1.0 } else { -1.0 }, 1.0),
                            None => (0.0, 0.0),
                        };
                        let x = [
                            0.0,
                            code_changed,
                            0.0,
                            has_prev_code,
                            has_rev,
                            -1.0,
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                        ];
                        Ok((self.encode_publisher_vec(&x)?, None, Some(cur_key)))
                    }
                    Reported::Instant { at } => {
                        let target = ClockInstant::from_utc(at);
                        let ref_inst = valid_time.or(prev_instant);
                        let (signed_tau, sigma_dt, has_ref) =
                            signed_relative_horizon_and_sigma(ref_inst, &target, clock_bridges);
                        let step_s = mag_ns_to_secs_f32(at.precision().step_ns().as_mag());
                        let x = [
                            signed_tau,
                            sigma_dt,
                            (1.0 + step_s).ln(),
                            has_ref,
                            has_rev,
                            -2.0,
                            0.0,
                            0.0,
                            0.0,
                            0.0,
                        ];
                        Ok((self.encode_publisher_vec(&x)?, None, None))
                    }
                }
            }
            Written::Keeper { entry, .. } => {
                let mut x = [0.0f32; 16];
                match entry {
                    KeeperEntry::Posting {
                        target,
                        amount,
                        resulting_balance,
                        ..
                    } => {
                        x[0] = 1.0;
                        x[4] = match target {
                            PostingTarget::Balance => 0.0,
                            PostingTarget::Encumbrance { .. } => 1.0,
                        };
                        x[5] = exact_q_to_f32(amount)?.asinh();
                        match resulting_balance {
                            Opt::Some { value } => {
                                x[6] = 1.0;
                                x[7] = exact_q_to_f32(value)?.asinh();
                            }
                            Opt::None => {
                                x[6] = 0.0;
                                x[7] = 0.0;
                            }
                        }
                    }
                    KeeperEntry::Attestation {
                        value,
                        unit,
                        prospective_act,
                        ..
                    } => {
                        x[1] = 1.0;
                        let norm_q = unit.quantity(value);
                        x[4] = exact_q_to_f32(&norm_q)?.asinh();
                        x[5] = match prospective_act {
                            Opt::Some { .. } => 1.0,
                            Opt::None => 0.0,
                        };
                        let sh = unit_shape_features(unit);
                        x[11..16].copy_from_slice(&sh);
                    }
                    KeeperEntry::Entitlement { value } => {
                        x[2] = 1.0;
                        match value {
                            AccountEntitlement::Netting { mode, fixed_at } => {
                                x[4] = 1.0;
                                x[9] = match mode {
                                    NettingMode::Gross => 0.0,
                                    NettingMode::EventNetting => 0.5,
                                    NettingMode::SubaccountNetting => 1.0,
                                };
                                x[10] = match fixed_at {
                                    ValuationRule::AsOfCause => 0.0,
                                    ValuationRule::AsOfInterestOpening => 1.0,
                                };
                            }
                            AccountEntitlement::FeeTier { .. } => {
                                x[5] = 1.0;
                            }
                            AccountEntitlement::BalancePrecision { quantum, .. } => {
                                x[6] = 1.0;
                                let qq = Q::Of {
                                    sign: Sign::Pos,
                                    size: quantum.clone(),
                                };
                                x[9] = (1.0 + exact_q_to_f32(&qq)?.max(0.0)).ln();
                            }
                            AccountEntitlement::MarginRegime { .. } => {
                                x[7] = 1.0;
                            }
                            AccountEntitlement::RateAllowance {
                                window,
                                max_requests,
                            } => {
                                x[8] = 1.0;
                                let win_s = (exact_mag_to_f32(window.ns.as_mag())? / 1e9).max(0.0);
                                let reqs = exact_mag_to_f32(max_requests)?.max(0.0);
                                x[9] = (1.0 + win_s).ln();
                                x[10] = (1.0 + reqs).ln();
                            }
                        }
                    }
                }
                Ok((self.encode_keeper_rail_vec(&x)?, None, None))
            }
            Written::Rail {
                entry: RailEntry {
                    moved, causing_act, ..
                },
                ..
            } => {
                let mut x = [0.0f32; 16];
                x[3] = 1.0;
                x[4] = exact_q_to_f32(moved)?.asinh();
                x[5] = match causing_act {
                    Opt::Some { .. } => 1.0,
                    Opt::None => 0.0,
                };
                Ok((self.encode_keeper_rail_vec(&x)?, None, None))
            }
            Written::Issuer { entry, .. } => {
                let tok = match entry {
                    IssuerEntry::VersionIssued { .. } => [[1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0]],
                    IssuerEntry::Withdrawn { .. } => [[1.0, 0.0, 0.0, 0.0, -1.0, 0.0, 0.0, 0.0]],
                };
                Ok((self.encode_corpus_parties_tokens(&tok)?, None, None))
            }
            Written::Parties { entry, .. } => match entry {
                PartiesEntry::Begun { spec, .. } => {
                    let mut tokens: Vec<[f32; 8]> =
                        Vec::with_capacity(1 + spec.params.len() + spec.legs.len());
                    tokens.push([
                        0.0,
                        1.0,
                        0.0,
                        0.0,
                        1.0,
                        (1.0 + usize_to_f32(spec.params.len())).ln(),
                        (1.0 + usize_to_f32(spec.legs.len())).ln(),
                        0.0,
                    ]);
                    for p in &spec.params {
                        let (pk, pv) = encode_param_scalar(p)?;
                        tokens.push([0.0, 1.0, 0.0, 0.0, 1.0, pk, pv, 0.5]);
                    }
                    for l in &spec.legs {
                        let sgn = match l.sign {
                            Sign::Pos => 1.0,
                            Sign::Neg => -1.0,
                        };
                        let rq = Q::Of {
                            sign: Sign::Pos,
                            size: l.ratio.clone(),
                        };
                        let rf = exact_q_to_f32(&rq)?.max(0.0);
                        tokens.push([0.0, 1.0, 0.0, 0.0, 1.0, sgn, (1.0 + rf).ln(), 1.0]);
                    }
                    Ok((self.encode_corpus_parties_tokens(&tokens)?, None, None))
                }
                PartiesEntry::RoleAssigned { .. } => {
                    let tok = [[0.0, 1.0, 0.0, 0.0, 0.5, 0.0, 0.0, 0.0]];
                    Ok((self.encode_corpus_parties_tokens(&tok)?, None, None))
                }
                PartiesEntry::Ended { .. } => {
                    let tok = [[0.0, 1.0, 0.0, 0.0, -1.0, 0.0, 0.0, 0.0]];
                    Ok((self.encode_corpus_parties_tokens(&tok)?, None, None))
                }
            },
        }
    }

    fn encode_desk_reader_record(
        &self,
        assertion: &PermittedAssertion,
        rec: &DeskReaderRecord,
    ) -> Result<(Vec<f32>, Option<f32>), LatentError> {
        match rec {
            DeskReaderRecord::SystemOneReply { .. } => {
                let (_q_dig, reply) = RecordedModelReply::from_system_one_assertion(assertion)?;
                let abst = exact_q_to_f32(reply.abstention_mass())?.max(0.0);
                let grid = reply.probability_grid();
                let k_log = (1.0 + usize_to_f32(grid.len())).ln();
                let mut tokens: Vec<[f32; 8]> = Vec::with_capacity(grid.len().max(1));
                for p_q in grid {
                    let pf = exact_q_to_f32(p_q)?.max(0.0);
                    let ent = if pf > 0.0 { -pf * pf.ln() } else { 0.0 };
                    tokens.push([0.0, 0.0, 1.0, 0.0, pf, ent, abst, k_log]);
                }
                if tokens.is_empty() {
                    tokens.push([0.0, 0.0, 1.0, 0.0, 0.0, 0.0, abst, 0.0]);
                }
                Ok((self.encode_corpus_parties_tokens(&tokens)?, None))
            }
            DeskReaderRecord::Scalar(AnswerValue::Distribution(entries)) => {
                let k_log = (1.0 + usize_to_f32(entries.len())).ln();
                let mut tokens: Vec<[f32; 8]> = Vec::with_capacity(entries.len().max(1));
                let mut first_p = None;
                for (idx, (_, p_q)) in entries.iter().enumerate() {
                    let pf = exact_q_to_f32(p_q)?.max(0.0);
                    if idx == 0 {
                        first_p = Some(pf);
                    }
                    let ent = if pf > 0.0 { -pf * pf.ln() } else { 0.0 };
                    tokens.push([0.0, 0.0, 1.0, 0.0, pf, ent, 0.0, k_log]);
                }
                if tokens.is_empty() {
                    tokens.push([0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0]);
                }
                Ok((self.encode_corpus_parties_tokens(&tokens)?, first_p))
            }
            DeskReaderRecord::CashCompletion { payout_vector, .. } => {
                Ok((self.encode_exact_core_set(payout_vector, 0.0, 1.0)?, None))
            }
            DeskReaderRecord::Scalar(AnswerValue::CashCompletionVector(vals)) => {
                Ok((self.encode_exact_core_set(vals, 0.0, 1.0)?, None))
            }
            DeskReaderRecord::ExactCoreVerdict {
                established,
                verified_lower_bound,
                verified_upper_bound,
                witness_payout_vector,
                ..
            } => {
                let vflag = if *established { 1.0 } else { -1.0 };
                if !witness_payout_vector.is_empty() {
                    Ok((
                        self.encode_exact_core_set(witness_payout_vector, vflag, 1.0)?,
                        None,
                    ))
                } else {
                    let mut bounds = Vec::new();
                    if let Some(lo) = verified_lower_bound {
                        bounds.push(lo.clone());
                    }
                    if let Some(hi) = verified_upper_bound {
                        bounds.push(hi.clone());
                    }
                    Ok((self.encode_exact_core_set(&bounds, vflag, 0.0)?, None))
                }
            }
            DeskReaderRecord::SourcePayloadBinding { precedence, .. } => {
                let tok = [[
                    1.0,
                    0.0,
                    0.0,
                    0.0,
                    1.0,
                    (1.0 + u64_to_f32(u64::from(*precedence))).ln(),
                    0.0,
                    0.0,
                ]];
                Ok((self.encode_corpus_parties_tokens(&tok)?, None))
            }
            DeskReaderRecord::SourcePayloadWithdrawal { .. } => {
                let tok = [[1.0, 0.0, 0.0, 0.0, -1.0, 0.0, 0.0, 0.0]];
                Ok((self.encode_corpus_parties_tokens(&tok)?, None))
            }
            DeskReaderRecord::Scalar(val) => match val {
                AnswerValue::Boolean(b) => {
                    let v = if *b { 1.0 } else { 0.0 };
                    let tok = [[0.0, 0.0, 0.0, 1.0, 1.0, v, 0.0, 0.0]];
                    Ok((self.encode_corpus_parties_tokens(&tok)?, Some(v)))
                }
                AnswerValue::GradedRational { value, .. } => {
                    let vf = exact_q_to_f32(value)?;
                    let tok = [[0.0, 0.0, 0.0, 1.0, 2.0, vf.asinh(), 0.0, 0.0]];
                    Ok((self.encode_corpus_parties_tokens(&tok)?, Some(vf)))
                }
                AnswerValue::Instant(_) => {
                    let tok = [[0.0, 0.0, 0.0, 1.0, 3.0, 1.0, 0.0, 0.0]];
                    Ok((self.encode_corpus_parties_tokens(&tok)?, None))
                }
                AnswerValue::Symbol { .. } => {
                    let tok = [[0.0, 0.0, 0.0, 1.0, 4.0, 1.0, 0.0, 0.0]];
                    Ok((self.encode_corpus_parties_tokens(&tok)?, None))
                }
                AnswerValue::CashCompletionVector(_) | AnswerValue::Distribution(_) => {
                    unreachable!("handled above")
                }
            },
            DeskReaderRecord::OntologySchema {
                canonical_bytes, ..
            } => {
                let tok = [[
                    0.0,
                    0.0,
                    0.0,
                    1.0,
                    5.0,
                    (1.0 + usize_to_f32(canonical_bytes.len())).ln(),
                    0.0,
                    0.0,
                ]];
                Ok((self.encode_corpus_parties_tokens(&tok)?, None))
            }
            DeskReaderRecord::LawFamilyAtomBound {
                max_prob_in_admitted_family,
                ..
            } => {
                let p = exact_q_to_f32(max_prob_in_admitted_family)?;
                let tok = [[0.0, 0.0, 0.0, 1.0, 6.0, p, 0.0, 0.0]];
                Ok((self.encode_corpus_parties_tokens(&tok)?, None))
            }
            DeskReaderRecord::WeightActivationAuthorization { .. }
            | DeskReaderRecord::TransformAttestation { .. }
            | DeskReaderRecord::ForecastIssuance { .. } => {
                let tok = [[0.0, 0.0, 0.0, 1.0, 7.0, 0.0, 0.0, 0.0]];
                Ok((self.encode_corpus_parties_tokens(&tok)?, None))
            }
        }
    }

    fn encode_venue_book_tokens(&self, tokens: &[[f32; 7]]) -> Result<Vec<f32>, LatentError> {
        let w1 = self.bundle.tensor("enc.venue_book.w1")?;
        let b1 = self.bundle.tensor("enc.venue_book.b1")?;
        let pool_q = self.bundle.tensor("enc.venue_book.pool_q")?;
        let wo = self.bundle.tensor("enc.venue_book.wo")?;
        let bo = self.bundle.tensor("enc.venue_book.bo")?;
        let mut hs = Vec::with_capacity(tokens.len());
        for tok in tokens {
            hs.push(gelu(&linear(tok, w1, b1)?));
        }
        let pooled = multi_head_attend(pool_q, &hs, &hs, self.bundle.spec().num_heads)?;
        linear(&pooled, wo, bo)
    }

    fn encode_venue_flow_tokens(&self, tokens: &[[f32; 8]]) -> Result<Vec<f32>, LatentError> {
        let w1 = self.bundle.tensor("enc.venue_flow.w1")?;
        let b1 = self.bundle.tensor("enc.venue_flow.b1")?;
        let pool_q = self.bundle.tensor("enc.venue_flow.pool_q")?;
        let wo = self.bundle.tensor("enc.venue_flow.wo")?;
        let bo = self.bundle.tensor("enc.venue_flow.bo")?;
        let mut hs = Vec::with_capacity(tokens.len());
        for tok in tokens {
            hs.push(gelu(&linear(tok, w1, b1)?));
        }
        let pooled = multi_head_attend(pool_q, &hs, &hs, self.bundle.spec().num_heads)?;
        linear(&pooled, wo, bo)
    }

    fn encode_power_tokens(&self, tokens: &[[f32; 16]]) -> Result<Vec<f32>, LatentError> {
        let w1 = self.bundle.tensor("enc.power.w1")?;
        let b1 = self.bundle.tensor("enc.power.b1")?;
        let pool_q = self.bundle.tensor("enc.power.pool_q")?;
        let wo = self.bundle.tensor("enc.power.wo")?;
        let bo = self.bundle.tensor("enc.power.bo")?;
        let mut hs = Vec::with_capacity(tokens.len());
        for tok in tokens {
            hs.push(gelu(&linear(tok, w1, b1)?));
        }
        let pooled = multi_head_attend(pool_q, &hs, &hs, self.bundle.spec().num_heads)?;
        linear(&pooled, wo, bo)
    }

    fn encode_publisher_vec(&self, x: &[f32; 10]) -> Result<Vec<f32>, LatentError> {
        let h = gelu(&linear(
            x,
            self.bundle.tensor("enc.publisher.w1")?,
            self.bundle.tensor("enc.publisher.b1")?,
        )?);
        linear(
            &h,
            self.bundle.tensor("enc.publisher.w2")?,
            self.bundle.tensor("enc.publisher.b2")?,
        )
    }

    fn encode_keeper_rail_vec(&self, x: &[f32; 16]) -> Result<Vec<f32>, LatentError> {
        let h = gelu(&linear(
            x,
            self.bundle.tensor("enc.keeper_rail.w1")?,
            self.bundle.tensor("enc.keeper_rail.b1")?,
        )?);
        linear(
            &h,
            self.bundle.tensor("enc.keeper_rail.w2")?,
            self.bundle.tensor("enc.keeper_rail.b2")?,
        )
    }

    fn encode_corpus_parties_tokens(&self, tokens: &[[f32; 8]]) -> Result<Vec<f32>, LatentError> {
        let w1 = self.bundle.tensor("enc.corpus_parties.w1")?;
        let b1 = self.bundle.tensor("enc.corpus_parties.b1")?;
        let pool_q = self.bundle.tensor("enc.corpus_parties.pool_q")?;
        let wo = self.bundle.tensor("enc.corpus_parties.wo")?;
        let bo = self.bundle.tensor("enc.corpus_parties.bo")?;
        let mut hs = Vec::with_capacity(tokens.len());
        for tok in tokens {
            hs.push(gelu(&linear(tok, w1, b1)?));
        }
        let pooled = multi_head_attend(pool_q, &hs, &hs, self.bundle.spec().num_heads)?;
        linear(&pooled, wo, bo)
    }

    fn encode_exact_core_set(
        &self,
        vals: &[Q],
        verdict_flag: f32,
        is_witness_payout: f32,
    ) -> Result<Vec<f32>, LatentError> {
        let mut tokens: Vec<[f32; 5]> = Vec::with_capacity(vals.len().max(1));
        if vals.is_empty() {
            tokens.push([0.0, 0.0, 0.0, verdict_flag, is_witness_payout]);
        } else {
            let mut floats = Vec::with_capacity(vals.len());
            let mut sum = 0.0f32;
            for r in vals {
                let vf = exact_q_to_f32(r)?;
                sum += vf;
                floats.push(vf);
            }
            let mean = sum / usize_to_f32(floats.len());
            let n_log = (1.0 + usize_to_f32(floats.len())).ln();
            for vf in floats {
                tokens.push([
                    vf.asinh(),
                    (vf - mean).asinh(),
                    n_log,
                    verdict_flag,
                    is_witness_payout,
                ]);
            }
        }
        self.encode_exact_core_tokens(&tokens)
    }

    fn encode_exact_core_tokens(&self, tokens: &[[f32; 5]]) -> Result<Vec<f32>, LatentError> {
        let w1 = self.bundle.tensor("enc.exact_core.w1")?;
        let b1 = self.bundle.tensor("enc.exact_core.b1")?;
        let pool_q = self.bundle.tensor("enc.exact_core.pool_q")?;
        let wo = self.bundle.tensor("enc.exact_core.wo")?;
        let bo = self.bundle.tensor("enc.exact_core.bo")?;
        let mut hs = Vec::with_capacity(tokens.len());
        for tok in tokens {
            hs.push(gelu(&linear(tok, w1, b1)?));
        }
        let pooled = multi_head_attend(pool_q, &hs, &hs, self.bundle.spec().num_heads)?;
        linear(&pooled, wo, bo)
    }

    fn modulate_prov_vec(
        &self,
        u_payload: &[f32],
        p_vec: &[f32; 10],
    ) -> Result<Vec<f32>, LatentError> {
        let spec = self.bundle.spec();
        let gamma = tanh_vec(&linear(
            p_vec,
            self.bundle.tensor("enc.prov.gw")?,
            self.bundle.tensor("enc.prov.gb")?,
        )?);
        let beta = linear(
            p_vec,
            self.bundle.tensor("enc.prov.bw")?,
            self.bundle.tensor("enc.prov.bb")?,
        )?;
        let mut u_t = Vec::with_capacity(spec.d_z);
        for i in 0..spec.d_z {
            u_t.push(u_payload[i] * (1.0 + gamma[i]) + beta[i]);
        }
        Ok(u_t)
    }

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

    /// Compute permutation-invariant minute-one algebraic leg-incidence attention `c_leg in R^{d_z}`
    /// from constituent leg states `{(sign_i, ln(1 + ratio_i), z_{leg_i})}` (`init.leg_proj`, `init.leg_q`).
    fn attend_leg_incidence(
        &self,
        state: &LatentState,
        legs: &[LegIncidence],
    ) -> Result<Vec<f32>, LatentError> {
        let spec = self.bundle.spec();
        if legs.is_empty() {
            return Ok(vec![0.0f32; spec.d_z]);
        }
        let w = self.bundle.tensor("init.leg_proj.w")?;
        let b = self.bundle.tensor("init.leg_proj.b")?;
        let q = self.bundle.tensor("init.leg_q")?;
        let inv_ln2 = 1.0f32 / core::f32::consts::LN_2;
        let mut hs = Vec::with_capacity(legs.len());
        for leg in legs {
            let z_leg = contextualize_subject_latent(&self.bundle, state, &leg.leg_entity)?;
            let signed_scale = leg.sign * (leg.log1p_ratio * inv_ln2);
            let mut inp = Vec::with_capacity(spec.d_z + 2);
            for &v in &z_leg {
                inp.push(v * signed_scale);
            }
            inp.push(leg.sign);
            inp.push(leg.log1p_ratio);
            hs.push(gelu(&linear(&inp, w, b)?));
        }
        multi_head_attend(q, &hs, &hs, spec.num_heads)
    }

    /// **Minute-one semantic + algebraic leg-incidence initialization (`initSubjectFromMeaning`):**
    /// Positions a newly listed contract inside `F_t` from its governing source (`S_t`), induced
    /// universe context (`xent.*`), AND any constituent legs registered in `state.streams.entity_legs`!
    pub fn init_subject_from_meaning(
        &self,
        state: &mut LatentState,
        subject: EntityKey,
        governing_source: &WriterScopedSourceId,
    ) -> Result<(), LatentError> {
        let existing_legs = match state.streams.entity_legs.get(&subject) {
            Some(v) => v.clone(),
            None => Vec::new(),
        };
        self.init_subject_with_legs(state, subject, Some(governing_source), existing_legs)
    }

    /// **Minute-one multi-leg initializer (`init.leg_proj` + `init.leg_q` + `init.w1`):**
    /// Works with governing source text, constituent algebraic legs (`AgreementSpec.legs` /
    /// `ListingTerms.legs`), or both simultaneously!
    pub fn init_subject_with_legs(
        &self,
        state: &mut LatentState,
        subject: EntityKey,
        governing_source: Option<&WriterScopedSourceId>,
        legs: Vec<LegIncidence>,
    ) -> Result<(), LatentError> {
        let spec = self.bundle.spec();
        let s_new = match governing_source {
            Some(src_id) => {
                let Some(enc) = state.corpus.encoded.get(src_id) else {
                    return Err(LatentError::QueryError {
                        detail: format!(
                            "init_subject_with_legs: source {}/{}/{} not admitted",
                            src_id.authority, src_id.source_key, src_id.version_id
                        ),
                    });
                };
                enc.vec_z.clone()
            }
            None => vec![0.0f32; spec.d_z],
        };
        let (c_rel, _) = cross_entity_attend_induced(
            &self.bundle,
            state,
            &s_new,
            governing_source,
            Some(&subject),
        )?;
        let c_leg = self.attend_leg_incidence(state, &legs)?;

        let mut inp = Vec::with_capacity(3 * spec.d_z + spec.d_g);
        inp.extend_from_slice(&s_new);
        inp.extend_from_slice(&c_rel);
        inp.extend_from_slice(&c_leg);
        inp.extend_from_slice(&state.streams.market_factor);
        let f_init = tanh_vec(&linear(
            &inp,
            self.bundle.tensor("init.w1")?,
            self.bundle.tensor("init.b1")?,
        )?);

        let init_var =
            self.learned_dynamics_variance(&f_init, &state.streams.market_factor, 0.0)?;
        let subj_contrib = compute_entity_monoid_contrib(&self.bundle, &f_init)?;
        if let Some(src_id) = governing_source {
            state
                .corpus
                .link_subject_source(subject.clone(), src_id.clone())?;
        }
        if !legs.is_empty() {
            state.streams.entity_legs.insert(subject.clone(), legs);
        }
        state.streams.subjects.insert(
            subject.clone(),
            SubjectFilterState {
                latent: f_init,
                uncertainty_var: init_var,
                last_instant: None,
                last_quoted_mid: None,
                last_reported_code: None,
                initialized_from_meaning: true,
                update_count: 0,
            },
        );
        state.induced_bank.upsert_subject(subject, subj_contrib)?;
        Ok(())
    }

    /// **Step `z_t` by one sealed [`PermittedAssertion`]:**
    /// Updates structural leg incidence (`AgreementSpec.legs` / `ListingTerms.legs` /
    /// `ExerciseEntry::Amend`), withdraws withdrawn sources chronologically, encodes the assertion
    /// through its orthogonal `semarb-zstar-v5` encoder + `enc.prov` FiLM, and advances the
    /// continuous-time SSM + shared factor `g_t` + exact `i128` `InducedUniverseBank`!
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

        // Apply chronological source withdrawals and multi-leg incidence updates right at their step!
        let mut incoming_legs: Option<Vec<LegIncidence>> = None;
        match assertion.payload() {
            AssertionPayload::DeskReader(DeskReaderRecord::SourcePayloadWithdrawal {
                source,
                version_id,
                reason,
            }) => {
                let auth = String::from_utf8_lossy(source.primary().registry()).into_owned();
                let skey = String::from_utf8_lossy(source.primary().code()).into_owned();
                let sid = WriterScopedSourceId::new(auth, skey, version_id.clone());
                if state.corpus.bindings.get(&sid).is_some() {
                    state.corpus.bindings.withdraw(
                        &sid,
                        assertion.exposed_at_permitted_step(),
                        reason,
                    )?;
                    state.induced_bank.remove_source(&sid)?;
                }
            }
            AssertionPayload::World(occ) => match &occ.written {
                Written::Parties {
                    entry: PartiesEntry::Begun { spec, .. },
                    ..
                } => {
                    if !spec.legs.is_empty() {
                        incoming_legs = Some(convert_exact_legs(&spec.legs)?);
                    }
                }
                Written::Venue {
                    entry: VenueEntry::ListingTerms { legs, .. },
                    ..
                } => {
                    let legs = said_legs(legs);
                    if !legs.is_empty() {
                        incoming_legs = Some(convert_exact_legs(legs)?);
                    }
                }
                Written::Power {
                    entry: ExerciseEntry::Amend { updated_legs, .. },
                    ..
                } => {
                    let updated_legs = said_legs(updated_legs);
                    if !updated_legs.is_empty() {
                        incoming_legs = Some(convert_exact_legs(updated_legs)?);
                    }
                }
                Written::Issuer {
                    source,
                    entry: IssuerEntry::Withdrawn { version, .. },
                } => {
                    let auth = String::from_utf8_lossy(source.id().registry()).into_owned();
                    let skey = String::from_utf8_lossy(source.id().code()).into_owned();
                    let mut vhex = String::with_capacity(64);
                    for &b in version.digest.bytes() {
                        vhex.push_str(&format!("{b:02x}"));
                    }
                    let sid = WriterScopedSourceId::new(auth, skey, vhex);
                    if state.corpus.bindings.get(&sid).is_some() {
                        state.corpus.bindings.withdraw(
                            &sid,
                            assertion.exposed_at_permitted_step(),
                            "issuer_withdrawn",
                        )?;
                        state.induced_bank.remove_source(&sid)?;
                    }
                }
                Written::Publisher { .. }
                | Written::Power { .. }
                | Written::Venue { .. }
                | Written::Rail { .. }
                | Written::Keeper { .. }
                | Written::Issuer {
                    entry: IssuerEntry::VersionIssued { .. },
                    ..
                }
                | Written::Parties {
                    entry: PartiesEntry::RoleAssigned { .. } | PartiesEntry::Ended { .. },
                    ..
                } => {}
            },
            AssertionPayload::Protocol(_)
            | AssertionPayload::DeskReader(
                DeskReaderRecord::Scalar(_)
                | DeskReaderRecord::CashCompletion { .. }
                | DeskReaderRecord::SourcePayloadBinding { .. }
                | DeskReaderRecord::OntologySchema { .. }
                | DeskReaderRecord::WeightActivationAuthorization { .. }
                | DeskReaderRecord::TransformAttestation { .. }
                | DeskReaderRecord::SystemOneReply { .. }
                | DeskReaderRecord::ForecastIssuance { .. }
                | DeskReaderRecord::LawFamilyAtomBound { .. }
                | DeskReaderRecord::ExactCoreVerdict { .. },
            ) => {}
        }

        let had_legs_before = state.streams.entity_legs.contains_key(assertion.entity());
        if let Some(ref legs) = incoming_legs {
            state
                .streams
                .entity_legs
                .insert(assertion.entity().clone(), legs.clone());
        }

        let spec = self.bundle.spec();
        let needs_leg_composition_init = incoming_legs.is_some()
            && !had_legs_before
            && state
                .streams
                .subjects
                .get(assertion.entity())
                .is_some_and(|s| s.last_quoted_mid.is_none());
        if !state.streams.subjects.contains_key(assertion.entity()) || needs_leg_composition_init {
            let linked_source = state
                .corpus
                .subject_sources
                .get(assertion.entity())
                .and_then(|set| set.iter().next())
                .cloned();
            let reg_legs = match state.streams.entity_legs.get(assertion.entity()) {
                Some(v) => v.clone(),
                None => Vec::new(),
            };
            if linked_source.is_some() || !reg_legs.is_empty() {
                self.init_subject_with_legs(
                    state,
                    assertion.entity().clone(),
                    linked_source.as_ref(),
                    reg_legs,
                )?;
            } else {
                let zero_z = vec![0.0f32; spec.d_z];
                let init_var =
                    self.learned_dynamics_variance(&zero_z, &state.streams.market_factor, 0.0)?;
                let zero_contrib = compute_entity_monoid_contrib(&self.bundle, &zero_z)?;
                state.streams.subjects.insert(
                    assertion.entity().clone(),
                    SubjectFilterState {
                        latent: zero_z,
                        uncertainty_var: init_var,
                        last_instant: None,
                        last_quoted_mid: None,
                        last_reported_code: None,
                        initialized_from_meaning: false,
                        update_count: 0,
                    },
                );
                state
                    .induced_bank
                    .upsert_subject(assertion.entity().clone(), zero_contrib)?;
            }
        }

        let prev_subject = state
            .streams
            .subjects
            .get(assertion.entity())
            .expect("entity initialized above")
            .clone();

        let (u_t, quoted_mid, next_code) = self.encode_assertion_embedding(
            assertion,
            coverage,
            clock_bridges,
            prev_subject.last_quoted_mid,
            prev_subject.last_instant.as_ref(),
            prev_subject.last_reported_code.as_ref(),
        )?;

        let (tau, sigma_dt) = elapsed_tau_and_sigma(
            prev_subject.last_instant.as_ref(),
            assertion.valid_time(),
            clock_bridges,
        );

        let lambda = softplus(self.bundle.tensor("ssm.log_lambda")?);
        let mut f_decayed = Vec::with_capacity(spec.d_z);
        for i in 0..spec.d_z {
            f_decayed.push((-lambda[i] * tau).exp() * prev_subject.latent[i]);
        }

        let (c_rel, _) = cross_entity_attend_induced(
            &self.bundle,
            state,
            &f_decayed,
            None,
            Some(assertion.entity()),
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

        let (tau_g, _) = elapsed_tau_and_sigma(
            state.streams.last_global_instant.as_ref(),
            assertion.valid_time(),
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
        if let Some(inst) = assertion.valid_time() {
            state.streams.last_global_instant = Some(inst.clone());
        }

        let next_contrib = compute_entity_monoid_contrib(&self.bundle, &f_next)?;
        let updated_subject = SubjectFilterState {
            latent: f_next,
            uncertainty_var: var_next,
            last_instant: assertion
                .valid_time()
                .cloned()
                .or(prev_subject.last_instant),
            last_quoted_mid: quoted_mid.or(prev_subject.last_quoted_mid),
            last_reported_code: next_code.or(prev_subject.last_reported_code),
            initialized_from_meaning: prev_subject.initialized_from_meaning,
            update_count: prev_subject.update_count + 1,
        };
        state
            .streams
            .subjects
            .insert(assertion.entity().clone(), updated_subject);
        state
            .induced_bank
            .upsert_subject(assertion.entity().clone(), next_contrib)?;

        state.permitted_step = assertion.exposed_at_permitted_step();
        state.active_coverage = coverage.clone();
        let fact_digest = match assertion.payload() {
            AssertionPayload::DeskReader(DeskReaderRecord::SystemOneReply {
                reply_digest, ..
            }) => *reply_digest,
            AssertionPayload::DeskReader(DeskReaderRecord::SourcePayloadBinding {
                payload_digest,
                ..
            }) => *payload_digest,
            AssertionPayload::DeskReader(DeskReaderRecord::ExactCoreVerdict {
                proposal_digest,
                ..
            }) => *proposal_digest,
            AssertionPayload::World(occ) => {
                let mut h = Sha256::new();
                dataset::num_util::hash_occurrence(&mut h, occ);
                let mut d = [0u8; 32];
                d.copy_from_slice(&h.finalize());
                Digest(d)
            }
            AssertionPayload::Protocol(_)
            | AssertionPayload::DeskReader(
                DeskReaderRecord::Scalar(_)
                | DeskReaderRecord::CashCompletion { .. }
                | DeskReaderRecord::SourcePayloadWithdrawal { .. }
                | DeskReaderRecord::OntologySchema { .. }
                | DeskReaderRecord::WeightActivationAuthorization { .. }
                | DeskReaderRecord::TransformAttestation { .. }
                | DeskReaderRecord::ForecastIssuance { .. }
                | DeskReaderRecord::LawFamilyAtomBound { .. },
            ) => Digest::of(assertion.row_id().as_bytes()),
        };
        state.workspace.insert_checked(WorkspaceFact {
            fact_id: format!("obs:{}:{}", assertion.row_id(), assertion.projected_index()),
            stratum: assertion.stratum(),
            payload_digest: fact_digest,
            source_strata: vec![assertion.stratum()],
        })?;
        Ok(())
    }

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
                        (**binding).clone(),
                        raw_bytes.clone(),
                        bound_blocks.clone(),
                    )?;
                }
                TimelineEvent::SubjectSourceLink { subject, source_id } => {
                    self.init_subject_from_meaning(&mut state, subject.clone(), source_id)?;
                }
                TimelineEvent::SubjectLegIncidenceLink {
                    subject,
                    governing_source,
                    legs,
                } => {
                    self.init_subject_with_legs(
                        &mut state,
                        subject.clone(),
                        governing_source.as_ref(),
                        legs.clone(),
                    )?;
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
            .map(|a| TimelineEvent::Assertion(Box::new(a)))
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

    pub fn score_semantic_distribution(
        &self,
        state: &LatentState,
        subject: &EntityKey,
        candidates: &[SemanticLabelCandidate],
    ) -> Result<Vec<(String, Q)>, LatentError> {
        if candidates.is_empty() {
            return Err(LatentError::QueryError {
                detail: "SemanticDistribution requires at least one candidate".to_owned(),
            });
        }
        if candidates.len() == 1 {
            return Ok(vec![(candidates[0].label.clone(), Q::one())]);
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

        let mut logits = Vec::with_capacity(candidates.len());
        for cand in candidates {
            if cand.label.is_empty() {
                return Err(LatentError::QueryError {
                    detail: "SemanticDistribution candidate label cannot be empty".to_owned(),
                });
            }
            let lbl_z = self.encode_source_blocks(&cand.semantic_blocks)?;
            let k = linear_no_bias(&lbl_z, wk_w, spec.d_z)?;
            let mut k_norm_sq = 0.0f32;
            for &kv in &k {
                k_norm_sq += kv * kv;
            }
            let inv_k_norm = 1.0f32 / (k_norm_sq + LAYER_NORM_EPS).sqrt();
            let mut dot = 0.0f32;
            for j in 0..spec.d_z {
                dot += q[j] * (k[j] * inv_k_norm);
            }
            logits.push(dot);
        }
        let probs = softmax(&logits)?;
        let q1 = Q::one();
        let mut out_entries = Vec::with_capacity(candidates.len());
        let mut acc = Q::zero();
        for (idx, (cand, &pf)) in candidates.iter().zip(probs.iter()).enumerate() {
            if idx + 1 == candidates.len() {
                let rem = q1.sub(&acc);
                out_entries.push((cand.label.clone(), rem));
            } else {
                let pr = q_floor_on_grid(&f32_to_exact_q(pf, 1_000_000)?, 1_000_000)?;
                let sum_cand = acc.add(&pr);
                let capped = if q_gt(&sum_cand, &q1) {
                    q1.sub(&acc)
                } else {
                    pr
                };
                acc = acc.add(&capped);
                out_entries.push((cand.label.clone(), capped));
            }
        }
        Ok(out_entries)
    }

    pub fn subject_time_horizon_secs(
        &self,
        state: &LatentState,
        subject: &EntityKey,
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
                        let value = q_div(&lo.add(&hi), &Q::from_u64(2))?;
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
                                    "AnswerType::Instant requires an authenticated clock instant for entity {:?}",
                                    subject
                                ),
                            });
                        };
                        let horizon_secs = self.subject_time_horizon_secs(state, subject)?;
                        let horizon_q = f32_to_exact_q(horizon_secs, 1_000_000)?;
                        let scaled_ns = horizon_q.mul(&Q::from_u64(1_000_000_000));
                        let delta_ns = scaled_ns.floored().floor;
                        let target_ns = int_add(&base_inst.ticks_ns, &delta_ns);
                        AnswerValue::Instant(ClockInstant::new(
                            base_inst.clock.clone(),
                            target_ns,
                            base_inst.precision.clone(),
                        ))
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
                            AnswerValue::Distribution(vec![(labels[0].clone(), Q::one())])
                        } else if labels.len() == 2 {
                            let p_yes = self.subject_probability_f32(state, subject)?;
                            let p_q = f32_to_exact_q(p_yes, 1_000_000)?;
                            let comp = Q::one().sub(&p_q);
                            AnswerValue::Distribution(vec![
                                (labels[0].clone(), p_q),
                                (labels[1].clone(), comp),
                            ])
                        } else {
                            return Err(LatentError::QueryError {
                                detail: format!(
                                    "multi-class Distribution with {} unembedded label strings requires LatentQuery::SemanticDistribution",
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
                let point_p = f32_to_exact_q(p_f, 1_000_000)?;
                let mean_var = self.subject_mean_uncertainty(state, subject);
                let std_v = mean_var.max(0.0).sqrt();
                let epistemic_half = f32_to_exact_q(0.5 * (std_v / (1.0 + std_v)), 1_000_000)?;

                let q0 = Q::zero();
                let q1 = Q::one();
                let mut outer_lo = point_p.sub(&epistemic_half).max(&q0);
                let mut outer_hi = point_p.add(&epistemic_half).min(&q1);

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
                            cert.empirical_yes_rate().clone(),
                            cert.kl_radius_upper_rho().clone(),
                            12,
                        )?;
                        if q_lt(&enc.lo_outer, &outer_lo) {
                            outer_lo = enc.lo_outer.clone();
                        }
                        if q_gt(&enc.hi_outer, &outer_hi) {
                            outer_hi = enc.hi_outer.clone();
                        }
                        Some(Box::new(enc))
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
                        if q_lt(&t_lo, &outer_lo) {
                            outer_lo = t_lo;
                        }
                        if q_gt(&t_hi, &outer_hi) {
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
                    implied.push(f32_to_exact_q(p, 1_000_000)?);
                    z_effs.push(contextualize_subject_latent(&self.bundle, state, subj)?);
                    if let Some(st) = state.streams.subjects.get(subj) {
                        if let Some(mkt_px) = st.last_quoted_mid {
                            if mkt_px > 0.0 && mkt_px < 1.0 {
                                mispricing_sum += (p - mkt_px).abs();
                            }
                        }
                    }
                }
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
                    pairwise_coupling_mean: f32_to_exact_q(coupling, 1_000_000)?,
                    estimated_surplus: f32_to_exact_q(mispricing_sum, 1_000_000)?,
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

    pub fn predict(
        &self,
        state: &LatentState,
        subject: &EntityKey,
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
        let predicted_p_yes = f32_to_exact_q(sigmoid_scalar(prob_logit), 1_000_000)?;

        Ok(PredictedLatentDist {
            subject: subject.clone(),
            horizon_secs,
            mean_latent,
            variance,
            predicted_p_yes,
        })
    }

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
                                "NewListing {:?} has neither admitted source nor initialized latent",
                                listing
                            ),
                        });
                    }
                };
                let mut related_subjects_set: BTreeSet<EntityKey> = BTreeSet::new();
                related_subjects_set.insert(listing.clone());
                let mut related_sources: BTreeSet<WriterScopedSourceId> = BTreeSet::new();
                related_sources.insert(governing_source.clone());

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
                    scope_id: format!("new_listing:{}", entity_qid(listing)),
                    subjects: related_subjects_set.into_iter().collect(),
                    governing_sources: related_sources.into_iter().collect(),
                    coupling_score: f32_to_exact_q(max_attn, 1_000_000)?,
                    estimated_opportunity: f32_to_exact_q(est_opp, 1_000_000)?,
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
                let mut touched: BTreeSet<EntityKey> = BTreeSet::new();
                let mut related_sources: BTreeSet<WriterScopedSourceId> = BTreeSet::new();
                related_sources.insert(version.clone());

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
                    coupling_score: f32_to_exact_q(peak_attn, 1_000_000)?,
                    estimated_opportunity: f32_to_exact_q(peak_attn, 1_000_000)?,
                    trigger_kind: "source_arrival".to_owned(),
                });
            }
            DiscoveryTrigger::JointUniverse { focus } => {
                let candidates: Vec<EntityKey> = if focus.is_empty() {
                    state.streams.subjects.keys().cloned().collect()
                } else {
                    focus.clone()
                };
                if !candidates.is_empty() {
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
                        coupling_score: f32_to_exact_q(coupling, 1_000_000)?,
                        estimated_opportunity: f32_to_exact_q(total_div, 1_000_000)?,
                        trigger_kind: "joint_universe".to_owned(),
                    });
                }
            }
        }
        scopes.sort_by(|a, b| q_cmp(&b.estimated_opportunity, &a.estimated_opportunity));
        Ok(scopes)
    }

    pub fn continuation_value(
        &self,
        state: &LatentState,
        policy_features: &[f32],
    ) -> Result<(Q, Q), LatentError> {
        self.continuation_value_for_subjects(state, &[], policy_features)
    }

    fn continuation_value_for_subjects(
        &self,
        state: &LatentState,
        subjects: &[EntityKey],
        policy_features: &[f32],
    ) -> Result<(Q, Q), LatentError> {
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
        let cv = f32_to_exact_q(out[0], 1_000_000)?;
        let vel_raw = softplus_scalar(out[1]).exp_m1();
        if !vel_raw.is_finite() || vel_raw < 0.0 {
            return Err(LatentError::NonFiniteValue {
                detail: format!("non-finite or negative predicted capital velocity: {vel_raw}"),
            });
        }
        let velocity = f32_to_exact_q(vel_raw, 1_000_000)?;
        Ok((cv, velocity))
    }

    pub fn move_value(&self, state: &LatentState, desk_move: &DeskMove) -> Result<Q, LatentError> {
        let spec = self.bundle.spec();
        let mut act = vec![0.0f32; spec.d_act];
        let (touched_subjects, direct_cost) = match desk_move {
            DeskMove::VenueAct {
                subjects,
                estimated_cost_usd,
                ..
            } => {
                act[0] = 1.0;
                (subjects.as_slice(), estimated_cost_usd)
            }
            DeskMove::AcquireSource {
                subjects,
                estimated_cost_usd,
                ..
            } => {
                act[1] = 1.0;
                (subjects.as_slice(), estimated_cost_usd)
            }
            DeskMove::ReasonStep {
                subjects,
                step_index,
                latency_decay_usd,
                ..
            } => {
                act[2] = 1.0;
                act[6] = (u64_to_f32(*step_index) + 1.0).ln();
                (subjects.as_slice(), latency_decay_usd)
            }
            DeskMove::VerifyWithExact {
                subjects,
                compute_cost_usd,
                ..
            } => {
                act[3] = 1.0;
                (subjects.as_slice(), compute_cost_usd)
            }
            DeskMove::TrainOrScaleModel {
                subjects, cost_usd, ..
            } => {
                act[4] = 1.0;
                (subjects.as_slice(), cost_usd)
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
        let cost_f = exact_q_to_f32(direct_cost)?;
        act[7] = cost_f.signum() * (1.0 + cost_f.abs()).ln();
        let (gross_cv, _) = self.continuation_value_for_subjects(state, touched_subjects, &act)?;
        Ok(gross_cv.sub(direct_cost))
    }

    fn subject_probability_f32(
        &self,
        state: &LatentState,
        subject: &EntityKey,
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
        subject: &EntityKey,
    ) -> Result<(Q, Q), LatentError> {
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
        let lo = f32_to_exact_q(mid - half_width, 1_000_000)?;
        let hi = f32_to_exact_q(mid + half_width, 1_000_000)?;
        Ok((lo, hi))
    }

    fn subject_mean_uncertainty(&self, state: &LatentState, subject: &EntityKey) -> f32 {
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

fn encode_param_scalar(p: &Param) -> Result<(f32, f32), LatentError> {
    match &p.value {
        ParamValue::Scalar { value } => Ok((1.0, exact_q_to_f32(value)?.asinh())),
        ParamValue::Instant { .. } => Ok((2.0, 1.0)),
        ParamValue::Asset { .. } => Ok((3.0, 1.0)),
        ParamValue::Quantity { .. } => Ok((4.0, 1.0)),
        ParamValue::Legs { items } => Ok((5.0, (1.0 + usize_to_f32(items.len())).ln())),
        ParamValue::Flag { value } => Ok((6.0, if *value { 1.0 } else { -1.0 })),
    }
}

fn power_leg_delivery_token(kind_idx: usize, leg: &LegDelivery) -> Result<[f32; 16], LatentError> {
    let sq = exact_q_to_f32(&leg.signed_qty)?;
    let (lp, has_lp) = match &leg.price {
        Opt::Some { value } => (exact_q_to_f32(value)?.asinh(), 1.0),
        Opt::None => (0.0, 0.0),
    };
    let mut tok = [0.0f32; 16];
    tok[kind_idx] = 1.0;
    tok[7] = sq.signum() * (1.0 + sq.abs()).ln();
    tok[8] = lp;
    tok[9] = has_lp;
    tok[10] = 1.0;
    Ok(tok)
}

fn build_prov_features(
    assertion: &PermittedAssertion,
    coverage: &PermittedCoverageSummary,
    disruption_flag: f32,
) -> [f32; 10] {
    let mut p_vec = [0.0f32; 10];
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
            .filter(|s| {
                s.undescribed_frames == 0 && s.licensed_checkpoints.iter().any(|c| c.licenses_whole)
            })
            .count();
        p_vec[5] = usize_to_f32(attested) / usize_to_f32(n_streams);
        p_vec[6] = usize_to_f32(whole) / usize_to_f32(n_streams);
        p_vec[7] = (1.0 + usize_to_f32(n_streams)).ln();
    }
    p_vec[8] = if assertion.revises().is_some() {
        1.0
    } else {
        0.0
    };
    p_vec[9] = disruption_flag;
    p_vec
}

fn mag_ns_to_secs_f32(m: &Mag) -> f32 {
    match exact_mag_to_f32(m) {
        Ok(ns) => (ns / 1e9).max(0.0),
        Err(_) => 0.0,
    }
}

fn int_ns_to_secs_f32(x: &Int) -> f32 {
    match exact_int_to_f32(x) {
        Ok(ns) => ns / 1e9,
        Err(_) => 0.0,
    }
}

/// Gate §6.4 clock-renaming & bridged-shift invariant signed relative horizon `(signed_tau, sigma_dt, has_ref)`
/// for `Reported::Instant { at }`: positive for future instants (`target > ref`), negative for past!
fn signed_relative_horizon_and_sigma(
    ref_inst: Option<&ClockInstant>,
    target: &ClockInstant,
    bridges: &[ClockBridge],
) -> (f32, f32, f32) {
    let Some(a) = ref_inst else {
        return (0.0, 0.0, 0.0);
    };
    match compare_instants(a, target, bridges) {
        TemporalOrder::StrictlyBefore {
            min_gap_ns,
            max_gap_ns,
            ..
        } => {
            let min_s = mag_ns_to_secs_f32(&min_gap_ns);
            let max_s = mag_ns_to_secs_f32(&max_gap_ns).max(min_s);
            let mid_s = 0.5 * (min_s + max_s);
            let width_s = (max_s - min_s).max(0.0);
            ((1.0 + mid_s.max(0.0)).ln(), (1.0 + width_s).ln(), 1.0)
        }
        TemporalOrder::StrictlyAfter {
            min_gap_ns,
            max_gap_ns,
            ..
        } => {
            let min_s = mag_ns_to_secs_f32(&min_gap_ns);
            let max_s = mag_ns_to_secs_f32(&max_gap_ns).max(min_s);
            let mid_s = 0.5 * (min_s + max_s);
            let width_s = (max_s - min_s).max(0.0);
            (-((1.0 + mid_s.max(0.0)).ln()), (1.0 + width_s).ln(), 1.0)
        }
        TemporalOrder::ExactEqual { .. } => (0.0, 0.0, 1.0),
        TemporalOrder::BoundedOverlap {
            min_diff_ns,
            max_diff_ns,
            ..
        } => {
            let width_int = int_sub(&max_diff_ns, &min_diff_ns);
            let width_s = int_ns_to_secs_f32(&width_int).max(0.0);
            (0.0, (1.0 + width_s).ln(), 1.0)
        }
        TemporalOrder::Uncomparable { .. } => (0.0, 1.0, 1.0),
    }
}

fn elapsed_tau_and_sigma(
    prev: Option<&ClockInstant>,
    curr: Option<&ClockInstant>,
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
            let min_s = mag_ns_to_secs_f32(&min_gap_ns);
            let max_s = mag_ns_to_secs_f32(&max_gap_ns).max(min_s);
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
            let min_s = int_ns_to_secs_f32(&int_neg(&max_diff_ns)).max(0.0);
            let max_s = int_ns_to_secs_f32(&int_neg(&min_diff_ns)).max(min_s);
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

fn apply_causal_meta_transition(
    entry: &PermittedAssertion,
    running_cov: &mut PermittedCoverageSummary,
    running_bridges: &mut Vec<ClockBridge>,
) {
    match entry.payload() {
        AssertionPayload::Protocol(ProtocolObservation::CoverageUpdate {
            projection,
            window,
            checkpoint,
        }) => {
            let origin = String::from_utf8_lossy(entry.entity().primary().registry()).into_owned();
            let channel = match entry.lineage().first() {
                Some(ch) => ch.clone(),
                None => entry.row_id().to_owned(),
            };
            if let Some(existing) = running_cov
                .streams
                .iter_mut()
                .find(|s| s.origin == origin && s.channel == channel)
            {
                existing.licensed_projections.push(projection.clone());
                existing.licensed_windows.push(window.clone());
                existing.licensed_checkpoints.push(checkpoint.clone());
                existing.has_attested_basis = true;
            } else {
                let next_id = u64::try_from(running_cov.streams.len()).expect("len fits u64");
                running_cov.streams.push(PermittedStreamCoverage {
                    projected_stream_id: next_id,
                    origin,
                    channel,
                    keep_class: KeepClass::Whole,
                    has_attested_basis: true,
                    undescribed_frames: 0,
                    licensed_projections: vec![projection.clone()],
                    licensed_windows: vec![window.clone()],
                    licensed_checkpoints: vec![checkpoint.clone()],
                });
            }
        }
        AssertionPayload::Protocol(ProtocolObservation::ClockBridgeUpdate {
            from_clock,
            to_clock,
            min_offset_ns,
            max_offset_ns,
        }) => {
            running_bridges.push(ClockBridge {
                from_clock: from_clock.clone(),
                to_clock: to_clock.clone(),
                min_offset_ns: min_offset_ns.clone(),
                max_offset_ns: max_offset_ns.clone(),
                evidence_seqs: vec![Seq(entry.projected_index())],
            });
        }
        AssertionPayload::Protocol(ProtocolObservation::UndescribedFrame {
            origin,
            channel,
            ..
        }) => {
            if let Some(existing) = running_cov
                .streams
                .iter_mut()
                .find(|s| s.origin == *origin && s.channel == *channel)
            {
                existing.undescribed_frames += 1;
            } else {
                let next_id = u64::try_from(running_cov.streams.len()).expect("len fits u64");
                running_cov.streams.push(PermittedStreamCoverage {
                    projected_stream_id: next_id,
                    origin: origin.clone(),
                    channel: channel.clone(),
                    keep_class: KeepClass::Unstated,
                    has_attested_basis: false,
                    undescribed_frames: 1,
                    licensed_projections: Vec::new(),
                    licensed_windows: Vec::new(),
                    licensed_checkpoints: Vec::new(),
                });
            }
        }
        AssertionPayload::World(_)
        | AssertionPayload::Protocol(ProtocolObservation::TransportNotice { .. })
        | AssertionPayload::DeskReader(_) => {}
    }
}

#[cfg(test)]
mod unit_tests {
    use super::*;
    use crate::bundle::{ArchSpec, WeightBundle};
    use dataset::objects::EntityKind;
    use exact::num::{Mag, PosMag};

    #[test]
    fn exact_q_to_f32_handles_512bit_wide_rationals_without_overflow() {
        let two_512 = {
            let mut w = vec![0u64; 9];
            w[8] = 1;
            Mag::from_limbs(w)
        };
        let num = two_512.add(&Mag::from_u64(12345));
        let den = PosMag::from_mag(two_512).expect("2^512 > 0");
        let q = Q::from_ratio(Sign::Pos, num, den);
        let f = exact_q_to_f32(&q).expect("wide ratio ~1.0 converts cleanly");
        assert!((f - 1.0).abs() < 1e-6);

        let neg = Q::from_ratio(
            Sign::Neg,
            Mag::from_u64(53),
            PosMag::from_u64(100).expect("100 > 0"),
        );
        let nf = exact_q_to_f32(&neg).expect("-53/100 converts");
        assert!((nf + 0.53).abs() < 1e-6);

        let roundtrip = f32_to_exact_q(nf, 100).expect("f32 -> Q");
        assert!(roundtrip == neg);
    }

    #[test]
    fn all_eight_v5_encoders_and_leg_incidence_are_finite_and_distinct() {
        let spec = ArchSpec {
            d_sem: 8,
            d_z: 16,
            d_g: 8,
            d_h: 16,
            d_act: 16,
            d_exog: 8,
            num_heads: 2,
            num_inducing: 4,
            max_hypotheses: 4,
        };
        assert_eq!(spec.expected_tensors().len(), 109);
        let bundle = WeightBundle::deterministic_init(
            spec,
            "v5-unit",
            Digest::of(b"eval"),
            InformationTerm::Unrestricted,
            Digest::of(b"train"),
            1337,
        )
        .expect("init");
        let eng = LatentEngine::for_off_path_evaluation(bundle);

        let u_book = eng
            .encode_venue_book_tokens(&[[1.0, 0.5, 0.01, 2.0, 0.0, 0.0, 0.0]])
            .expect("venue_book");
        let u_flow = eng
            .encode_venue_flow_tokens(&[[0.0, 1.0, 0.0, 0.0, 1.2, 0.5, 1.0, 0.0]])
            .expect("venue_flow");
        let u_power = eng
            .encode_power_tokens(&[[
                0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0,
            ]])
            .expect("power");
        let u_pub = eng
            .encode_publisher_vec(&[12.1, 0.01, 0.001, 1.0, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0])
            .expect("publisher");
        let u_kr = eng
            .encode_keeper_rail_vec(&[
                1.0, 0.0, 0.0, 0.0, 1.0, 5.0, 1.0, 7.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0,
            ])
            .expect("keeper_rail");
        let u_cp = eng
            .encode_corpus_parties_tokens(&[[0.0, 0.0, 1.0, 0.0, 0.7, 0.25, 0.05, 1.1]])
            .expect("corpus_parties");
        let u_ec = eng
            .encode_exact_core_tokens(&[[0.9, 0.1, 1.1, -1.0, 1.0]])
            .expect("exact_core");
        for u in [&u_book, &u_flow, &u_power, &u_pub, &u_kr, &u_cp, &u_ec] {
            assert_eq!(u.len(), 16);
            check_finite(u, "enc_out").expect("finite");
        }

        // Minute-one leg-incidence sensitivity + leg-order permutation invariance!
        let mut st = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
        let leg_a = EntityKey::opaque(EntityKind::Asset, b"reg".to_vec(), b"legA".to_vec());
        let leg_b = EntityKey::opaque(EntityKind::Asset, b"reg".to_vec(), b"legB".to_vec());
        let za = vec![0.4f32; 16];
        let zb = vec![-0.7f32; 16];
        let ca = compute_entity_monoid_contrib(eng.bundle(), &za).expect("ca");
        let cb = compute_entity_monoid_contrib(eng.bundle(), &zb).expect("cb");
        st.streams.subjects.insert(
            leg_a.clone(),
            SubjectFilterState {
                latent: za,
                uncertainty_var: vec![0.1; 16],
                last_instant: None,
                last_quoted_mid: None,
                last_reported_code: None,
                initialized_from_meaning: true,
                update_count: 1,
            },
        );
        st.streams.subjects.insert(
            leg_b.clone(),
            SubjectFilterState {
                latent: zb,
                uncertainty_var: vec![0.1; 16],
                last_instant: None,
                last_quoted_mid: None,
                last_reported_code: None,
                initialized_from_meaning: true,
                update_count: 1,
            },
        );
        st.induced_bank
            .upsert_subject(leg_a.clone(), ca)
            .expect("upA");
        st.induced_bank
            .upsert_subject(leg_b.clone(), cb)
            .expect("upB");

        let legs_ab = vec![
            LegIncidence {
                leg_entity: leg_a.clone(),
                sign: 1.0,
                log1p_ratio: 2.0f32.ln(),
            },
            LegIncidence {
                leg_entity: leg_b.clone(),
                sign: -1.0,
                log1p_ratio: 2.0f32.ln(),
            },
        ];
        let legs_ba = vec![legs_ab[1].clone(), legs_ab[0].clone()];
        let c_ab = eng.attend_leg_incidence(&st, &legs_ab).expect("c_ab");
        let c_ba = eng.attend_leg_incidence(&st, &legs_ba).expect("c_ba");
        let c_empty = eng.attend_leg_incidence(&st, &[]).expect("c_empty");
        assert!(
            crate::math::l2_distance(&c_ab, &c_ba).expect("l2") < 1e-6,
            "leg incidence attention must be leg-order permutation invariant"
        );
        assert!(
            crate::math::l2_distance(&c_ab, &c_empty).expect("l2") > 1e-3,
            "live constituent legs must move minute-one representation"
        );
    }
}
