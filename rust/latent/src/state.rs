//! Kernel-native orthogonal 3-coordinate latent state `z_t = (S_t, F_t, A_t)` on opaque
//! [`EntityKey`] identities, arbitrary-precision [`exact::num::Q`], and [`ClockInstant`]
//! (`Realization/Latent.lean` Eqs. 4–5, `2026-12-07-lcf-kernel-spec.md`).
//!
//! - **`CorpusState` (`S_t`):** `reading::passage::PayloadStore` + `SourceBindingMap` + pretrained
//!   semantic block states (`d_sem`-d) and cross-block-attended source representations (`d_z`),
//!   indexed by opaque [`EntityKey`] with exact permutation invariance (`corpus_digest`).
//! - **`StreamFilterBank` (`F_t`):** per-entity continuous-time neural SSM states + structural
//!   multi-leg algebraic incidence (`entity_legs` from `AgreementSpec.legs` / `ListingTerms.legs`
//!   / `ExerciseEntry::Amend`) + shared multi-venue factor `g_t` (`d_g`).
//! - **`ProvenanceWorkspace` (`A_t`):** 5-stratum non-interfering workspace enforcing
//!   `ProvenanceStratum::flows_to`.
//! - **`InducedUniverseBank`:** exact `i128` ($2^{30}$) additive monoid across ALL active sources
//!   and entities with zero subtraction drift and exact $O(M \cdot d_z)$ self-exclusion.

use std::collections::{BTreeMap, BTreeSet};

use dataset::clock::{compare_instants, ClockBridge, ClockInstant, TemporalOrder};
use dataset::evaluator::{PermittedCoverageSummary, ProvenanceStratum};
use dataset::num_util::{int_sub, q_div};
use dataset::objects::{EntityKey, OpaqueScopedKey};
use dataset::permission::InformationTerm;
use exact::num::{Int, Mag, Sign, Q};
use reading::passage::{
    PayloadStore, SourceBindingMap, SourceStatus, SourceVersionBinding, WriterScopedSourceId,
};
use sha2::{Digest as _, Sha256};
use tape::record::Digest;

use crate::bundle::ArchSpec;
use crate::math::{f32_to_exact_q, i128_to_f32, l2_distance};
use crate::LatentError;

/// One algebraic leg of a multi-leg agreement/combo (`AgreementSpec.legs`, `ListingTerms.legs`,
/// `ExerciseEntry::Amend.updated_legs`) for minute-one algebraic leg-incidence attention!
#[derive(Debug, Clone, PartialEq)]
pub struct LegIncidence {
    pub leg_entity: EntityKey,
    /// `+1.0` for `Sign::Pos`, `-1.0` for `Sign::Neg`.
    pub sign: f32,
    /// `ln(1 + ratio)` computed from exact `PosQ` via `exact_q_to_f32`.
    pub log1p_ratio: f32,
}

/// Pretrained semantic block representation + neural cross-block-attended source state (`S_t`).
#[derive(Debug, Clone, PartialEq)]
pub struct EncodedSource {
    pub binding_id: WriterScopedSourceId,
    pub payload_digest: Digest,
    pub semantic_blocks: Vec<Vec<f32>>,
    pub vec_z: Vec<f32>,
}

/// Coordinate 1 (`S_t`): permutation-invariant writer-scoped governing corpus with exact byte
/// addressability and pretrained block-level semantic memory.
#[derive(Debug, Clone, Default)]
pub struct CorpusState {
    pub payloads: PayloadStore,
    pub bindings: SourceBindingMap,
    pub encoded: BTreeMap<WriterScopedSourceId, EncodedSource>,
    /// Opaque entity-to-source links connecting contracts/agreements to governing sources.
    pub subject_sources: BTreeMap<EntityKey, BTreeSet<WriterScopedSourceId>>,
    /// Functional uniqueness table `(encoder_digest.0, payload_digest.0) -> output_blocks_digest`.
    transform_outputs: BTreeMap<([u8; 32], [u8; 32]), Digest>,
}

impl CorpusState {
    pub fn new() -> Self {
        CorpusState::default()
    }

    pub fn verify_and_record_transform(
        &mut self,
        encoder_digest: Digest,
        payload_digest: Digest,
        output_blocks_digest: Digest,
    ) -> Result<(), LatentError> {
        let key = (encoder_digest.0, payload_digest.0);
        if let Some(&prev) = self.transform_outputs.get(&key) {
            if prev != output_blocks_digest {
                return Err(LatentError::DigestMismatch {
                    expected: prev,
                    actual: output_blocks_digest,
                });
            }
        } else {
            self.transform_outputs.insert(key, output_blocks_digest);
        }
        Ok(())
    }

    pub fn fetch_admitted_bytes(&self, digest: Digest) -> Option<&[u8]> {
        self.payloads.fetch_by_digest(digest)
    }

    pub fn link_subject_source(
        &mut self,
        subject: EntityKey,
        source_id: WriterScopedSourceId,
    ) -> Result<(), LatentError> {
        if !self.encoded.contains_key(&source_id) {
            return Err(LatentError::QueryError {
                detail: format!(
                    "cannot link entity {:?} to unadmitted source {}/{}/{}",
                    subject, source_id.authority, source_id.source_key, source_id.version_id
                ),
            });
        }
        self.subject_sources
            .entry(subject)
            .or_default()
            .insert(source_id);
        Ok(())
    }

    /// Canonical permutation-invariant SHA-256 digest of `S_t` (`Latent.lean` Eq. 4).
    pub fn corpus_digest(&self) -> Digest {
        let mut h = Sha256::new();
        h.update(self.bindings.state_digest().0);
        let count = u64::try_from(self.encoded.len()).expect("len fits u64");
        h.update(count.to_le_bytes());
        for (id, enc) in &self.encoded {
            hash_str(&mut h, &id.authority);
            hash_str(&mut h, &id.source_key);
            hash_str(&mut h, &id.version_id);
            h.update(enc.payload_digest.0);
            for &v in &enc.vec_z {
                h.update(v.to_le_bytes());
            }
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&h.finalize());
        Digest(out)
    }

    pub fn active_encoded_sources(&self) -> Vec<(&WriterScopedSourceId, &EncodedSource)> {
        let mut out = Vec::new();
        for (id, enc) in &self.encoded {
            if let Some(binding) = self.bindings.get(id) {
                match binding.status {
                    SourceStatus::Active => out.push((id, enc)),
                    SourceStatus::Withdrawn { .. } => {}
                }
            }
        }
        out
    }

    pub fn binding(&self, id: &WriterScopedSourceId) -> Option<&SourceVersionBinding> {
        self.bindings.get(id)
    }
}

/// Per-entity continuous-time neural SSM filter state inside `F_t`.
#[derive(Debug, Clone, PartialEq)]
pub struct SubjectFilterState {
    pub latent: Vec<f32>,
    pub uncertainty_var: Vec<f32>,
    pub last_instant: Option<ClockInstant>,
    pub last_quoted_mid: Option<f32>,
    /// Last opaque publisher status code (`Reported::Code`) seen for this entity, used strictly
    /// for Gate §6.4 bijection-invariant `code_changed` detection (zero raw bytes in features!).
    pub last_reported_code: Option<OpaqueScopedKey>,
    pub initialized_from_meaning: bool,
    pub update_count: u64,
}

/// Coordinate 2 (`F_t`): per-entity continuous-time neural SSM filters, structural multi-leg
/// incidence, and shared cross-venue market-factor summary `g_t`.
#[derive(Debug, Clone, PartialEq)]
pub struct StreamFilterBank {
    pub subjects: BTreeMap<EntityKey, SubjectFilterState>,
    /// Structural multi-leg algebraic incidence (`AgreementSpec.legs`, `ListingTerms.legs`,
    /// `ExerciseEntry::Amend.updated_legs`) powering minute-one algebraic leg attention!
    pub entity_legs: BTreeMap<EntityKey, Vec<LegIncidence>>,
    pub market_factor: Vec<f32>,
    pub last_global_instant: Option<ClockInstant>,
}

impl StreamFilterBank {
    pub fn new(spec: ArchSpec) -> Self {
        StreamFilterBank {
            subjects: BTreeMap::new(),
            entity_legs: BTreeMap::new(),
            market_factor: vec![0.0f32; spec.d_g],
            last_global_instant: None,
        }
    }
}

/// One typed entry in the 5-stratum provenance workspace (`A_t`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkspaceFact {
    pub fact_id: String,
    pub stratum: ProvenanceStratum,
    pub payload_digest: Digest,
    pub source_strata: Vec<ProvenanceStratum>,
}

/// Coordinate 3 (`A_t`): 5-stratum non-interfering workspace (`S1.WorkspaceProvenance`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProvenanceWorkspace {
    facts: BTreeMap<String, WorkspaceFact>,
}

impl ProvenanceWorkspace {
    pub fn new() -> Self {
        ProvenanceWorkspace::default()
    }

    pub fn insert_checked(&mut self, fact: WorkspaceFact) -> Result<(), LatentError> {
        for &src in &fact.source_strata {
            if !src.flows_to(fact.stratum) {
                return Err(LatentError::StratumViolation {
                    detail: format!(
                        "illegal provenance flow from {:?} into {:?} on fact `{}`",
                        src, fact.stratum, fact.fact_id
                    ),
                });
            }
        }
        self.facts.insert(fact.fact_id.clone(), fact);
        Ok(())
    }

    pub fn fork_with_hypothesis(&self, fact: WorkspaceFact) -> Result<Self, LatentError> {
        if fact.stratum != ProvenanceStratum::QueryHyp {
            return Err(LatentError::StratumViolation {
                detail: format!(
                    "fork_with_hypothesis requires ProvenanceStratum::QueryHyp, got {:?}",
                    fact.stratum
                ),
            });
        }
        let mut forked = self.clone();
        forked.insert_checked(fact)?;
        Ok(forked)
    }

    pub fn persistent_facts(&self) -> Vec<&WorkspaceFact> {
        self.facts
            .values()
            .filter(|f| f.stratum != ProvenanceStratum::QueryHyp)
            .collect()
    }

    pub fn len(&self) -> usize {
        self.facts.len()
    }

    pub fn is_empty(&self) -> bool {
        self.facts.is_empty()
    }
}

/// One entity's exact fixed-point (`2^30`) learned-sharpness additive monoid contribution to the
/// `M = spec.num_inducing` canonical universe slots.
#[derive(Debug, Clone, PartialEq)]
pub struct EntityMonoidContrib {
    pub num_scaled: Vec<i128>,
    pub den_scaled: Vec<i128>,
}

/// Exact `i128` commutative/associative additive monoid maintaining the `M = spec.num_inducing`
/// induced universe summary slots across ALL active sources `S_t` and entities `F_t`.
#[derive(Debug, Clone)]
pub struct InducedUniverseBank {
    pub num_inducing: usize,
    pub num_heads: usize,
    pub d_z: usize,
    pub total_num: Vec<i128>,
    pub total_den: Vec<i128>,
    pub entity_count: usize,
    pub source_contribs: BTreeMap<WriterScopedSourceId, EntityMonoidContrib>,
    pub subject_contribs: BTreeMap<EntityKey, EntityMonoidContrib>,
}

impl InducedUniverseBank {
    pub fn empty(spec: ArchSpec) -> Self {
        InducedUniverseBank {
            num_inducing: spec.num_inducing,
            num_heads: spec.num_heads,
            d_z: spec.d_z,
            total_num: vec![0i128; spec.num_inducing * spec.d_z],
            total_den: vec![0i128; spec.num_inducing * spec.num_heads],
            entity_count: 0,
            source_contribs: BTreeMap::new(),
            subject_contribs: BTreeMap::new(),
        }
    }

    fn add_contrib(&mut self, c: &EntityMonoidContrib) -> Result<(), LatentError> {
        if c.num_scaled.len() != self.total_num.len() || c.den_scaled.len() != self.total_den.len()
        {
            return Err(LatentError::TensorShape {
                detail: "EntityMonoidContrib shape mismatch against InducedUniverseBank".to_owned(),
            });
        }
        for (acc, &v) in self.total_num.iter_mut().zip(c.num_scaled.iter()) {
            *acc = acc
                .checked_add(v)
                .ok_or_else(|| LatentError::NonFiniteValue {
                    detail: "InducedUniverseBank numerator i128 overflow".to_owned(),
                })?;
        }
        for (acc, &v) in self.total_den.iter_mut().zip(c.den_scaled.iter()) {
            *acc = acc
                .checked_add(v)
                .ok_or_else(|| LatentError::NonFiniteValue {
                    detail: "InducedUniverseBank denominator i128 overflow".to_owned(),
                })?;
        }
        self.entity_count += 1;
        Ok(())
    }

    fn sub_contrib(&mut self, c: &EntityMonoidContrib) -> Result<(), LatentError> {
        for (acc, &v) in self.total_num.iter_mut().zip(c.num_scaled.iter()) {
            *acc = acc
                .checked_sub(v)
                .ok_or_else(|| LatentError::NonFiniteValue {
                    detail: "InducedUniverseBank numerator i128 underflow".to_owned(),
                })?;
        }
        for (acc, &v) in self.total_den.iter_mut().zip(c.den_scaled.iter()) {
            *acc = acc
                .checked_sub(v)
                .ok_or_else(|| LatentError::NonFiniteValue {
                    detail: "InducedUniverseBank denominator i128 underflow".to_owned(),
                })?;
        }
        self.entity_count =
            self.entity_count
                .checked_sub(1)
                .ok_or_else(|| LatentError::NonFiniteValue {
                    detail: "InducedUniverseBank entity_count underflow".to_owned(),
                })?;
        Ok(())
    }

    pub fn upsert_source(
        &mut self,
        id: WriterScopedSourceId,
        contrib: EntityMonoidContrib,
    ) -> Result<(), LatentError> {
        if let Some(prev) = self.source_contribs.remove(&id) {
            self.sub_contrib(&prev)?;
        }
        self.add_contrib(&contrib)?;
        self.source_contribs.insert(id, contrib);
        Ok(())
    }

    pub fn remove_source(&mut self, id: &WriterScopedSourceId) -> Result<(), LatentError> {
        if let Some(prev) = self.source_contribs.remove(id) {
            self.sub_contrib(&prev)?;
        }
        Ok(())
    }

    pub fn upsert_subject(
        &mut self,
        subject: EntityKey,
        contrib: EntityMonoidContrib,
    ) -> Result<(), LatentError> {
        if let Some(prev) = self.subject_contribs.remove(&subject) {
            self.sub_contrib(&prev)?;
        }
        self.add_contrib(&contrib)?;
        self.subject_contribs.insert(subject, contrib);
        Ok(())
    }

    pub fn materialize_slots(
        &self,
        exclude_source: Option<&WriterScopedSourceId>,
        exclude_subject: Option<&EntityKey>,
    ) -> Result<Option<Vec<Vec<f32>>>, LatentError> {
        let excl_src = exclude_source.and_then(|id| self.source_contribs.get(id));
        let excl_subj = exclude_subject.and_then(|s| self.subject_contribs.get(s));
        let excl_count = usize::from(excl_src.is_some()) + usize::from(excl_subj.is_some());
        if self.entity_count <= excl_count {
            return Ok(None);
        }
        let d_head = self.d_z / self.num_heads;
        let mut slots = Vec::with_capacity(self.num_inducing);
        for m in 0..self.num_inducing {
            let mut slot_vec = vec![0.0f32; self.d_z];
            for h in 0..self.num_heads {
                let den_idx = m * self.num_heads + h;
                let mut den = self.total_den[den_idx];
                if let Some(c) = excl_src {
                    den = den.checked_sub(c.den_scaled[den_idx]).ok_or_else(|| {
                        LatentError::NonFiniteValue {
                            detail: "InducedUniverseBank self-exclude den underflow".to_owned(),
                        }
                    })?;
                }
                if let Some(c) = excl_subj {
                    den = den.checked_sub(c.den_scaled[den_idx]).ok_or_else(|| {
                        LatentError::NonFiniteValue {
                            detail: "InducedUniverseBank self-exclude den underflow".to_owned(),
                        }
                    })?;
                }
                if den <= 0 {
                    return Err(LatentError::NonFiniteValue {
                        detail: format!(
                            "InducedUniverseBank non-positive denominator ({den}) at slot {m} head {h}"
                        ),
                    });
                }
                let den_f = i128_to_f32(den);
                let head_base = m * self.d_z + h * d_head;
                let out_base = h * d_head;
                for d in 0..d_head {
                    let num_idx = head_base + d;
                    let mut num = self.total_num[num_idx];
                    if let Some(c) = excl_src {
                        num = num.checked_sub(c.num_scaled[num_idx]).ok_or_else(|| {
                            LatentError::NonFiniteValue {
                                detail: "InducedUniverseBank self-exclude num underflow".to_owned(),
                            }
                        })?;
                    }
                    if let Some(c) = excl_subj {
                        num = num.checked_sub(c.num_scaled[num_idx]).ok_or_else(|| {
                            LatentError::NonFiniteValue {
                                detail: "InducedUniverseBank self-exclude num underflow".to_owned(),
                            }
                        })?;
                    }
                    slot_vec[out_base + d] = i128_to_f32(num) / den_f;
                }
            }
            slots.push(slot_vec);
        }
        Ok(Some(slots))
    }

    pub fn stage1_attention_share(
        &self,
        contrib: &EntityMonoidContrib,
        exclude_source: Option<&WriterScopedSourceId>,
        exclude_subject: Option<&EntityKey>,
    ) -> Result<Vec<f32>, LatentError> {
        let excl_src = exclude_source.and_then(|id| self.source_contribs.get(id));
        let excl_subj = exclude_subject.and_then(|s| self.subject_contribs.get(s));
        let inv_h = 1.0f32 / crate::math::usize_to_f32(self.num_heads);
        let mut out = vec![0.0f32; self.num_inducing];
        for (m, dst) in out.iter_mut().enumerate() {
            let mut acc = 0.0f32;
            for h in 0..self.num_heads {
                let idx = m * self.num_heads + h;
                let mut z_mh = self.total_den[idx];
                if let Some(c) = excl_src {
                    z_mh = z_mh.checked_sub(c.den_scaled[idx]).ok_or_else(|| {
                        LatentError::NonFiniteValue {
                            detail: "stage1_attention_share den underflow".to_owned(),
                        }
                    })?;
                }
                if let Some(c) = excl_subj {
                    z_mh = z_mh.checked_sub(c.den_scaled[idx]).ok_or_else(|| {
                        LatentError::NonFiniteValue {
                            detail: "stage1_attention_share den underflow".to_owned(),
                        }
                    })?;
                }
                if z_mh > 0 {
                    acc += (i128_to_f32(contrib.den_scaled[idx]) / i128_to_f32(z_mh)) * inv_h;
                }
            }
            *dst = acc;
        }
        Ok(out)
    }
}

/// Complete orthogonal latent state `z_t = (S_t, F_t, A_t)` bound strictly to an active
/// [`InformationTerm`] and custody-free permitted projection progress.
#[derive(Debug, Clone)]
pub struct LatentState {
    pub spec: ArchSpec,
    pub term: InformationTerm,
    pub permitted_step: u64,
    pub projection_digest: Digest,
    pub corpus: CorpusState,
    pub streams: StreamFilterBank,
    pub workspace: ProvenanceWorkspace,
    pub active_coverage: PermittedCoverageSummary,
    pub induced_bank: InducedUniverseBank,
}

impl LatentState {
    pub fn empty(spec: ArchSpec, term: InformationTerm) -> Result<Self, LatentError> {
        spec.validate()?;
        Ok(LatentState {
            spec,
            term,
            permitted_step: 0,
            projection_digest: Digest::of(b"latent-state-empty-v5"),
            corpus: CorpusState::new(),
            streams: StreamFilterBank::new(spec),
            workspace: ProvenanceWorkspace::new(),
            active_coverage: PermittedCoverageSummary {
                streams: Vec::new(),
            },
            induced_bank: InducedUniverseBank::empty(spec),
        })
    }

    pub fn state_distance(&self, other: &Self) -> Result<Q, LatentError> {
        self.state_distance_with_bridges(other, &[])
    }

    /// Clock-bridge-aware behavioral latent distance `distZ(z_1, z_2 | bridges)` in arbitrary-precision
    /// `exact::num::Q`!
    pub fn state_distance_with_bridges(
        &self,
        other: &Self,
        bridges: &[ClockBridge],
    ) -> Result<Q, LatentError> {
        if self.spec != other.spec {
            return Err(LatentError::TensorShape {
                detail: "cannot compare LatentStates with distinct ArchSpecs".to_owned(),
            });
        }
        let mut continuous_total =
            l2_distance(&self.streams.market_factor, &other.streams.market_factor)?;
        let mut exact_temporal_total = instant_behavioral_distance_exact(
            self.streams.last_global_instant.as_ref(),
            other.streams.last_global_instant.as_ref(),
            bridges,
        )?;
        let zero_z = vec![0.0f32; self.spec.d_z];

        let mut all_subjects: BTreeSet<&EntityKey> = BTreeSet::new();
        for s in self.streams.subjects.keys() {
            all_subjects.insert(s);
        }
        for s in other.streams.subjects.keys() {
            all_subjects.insert(s);
        }
        for s in all_subjects {
            let (a, va, pa, ia) = match self.streams.subjects.get(s) {
                Some(st) => (
                    st.latent.as_slice(),
                    st.uncertainty_var.as_slice(),
                    st.last_quoted_mid,
                    st.last_instant.as_ref(),
                ),
                None => (zero_z.as_slice(), zero_z.as_slice(), None, None),
            };
            let (b, vb, pb, ib) = match other.streams.subjects.get(s) {
                Some(st) => (
                    st.latent.as_slice(),
                    st.uncertainty_var.as_slice(),
                    st.last_quoted_mid,
                    st.last_instant.as_ref(),
                ),
                None => (zero_z.as_slice(), zero_z.as_slice(), None, None),
            };
            continuous_total += l2_distance(a, b)?;
            continuous_total += l2_distance(va, vb)?;
            continuous_total += match (pa, pb) {
                (Some(x), Some(y)) => (x.asinh() - y.asinh()).abs(),
                (Some(_), None) | (None, Some(_)) => 1.0,
                (None, None) => 0.0,
            };
            exact_temporal_total =
                exact_temporal_total.add(&instant_behavioral_distance_exact(ia, ib, bridges)?);
        }

        let mut all_sources: BTreeSet<&WriterScopedSourceId> = BTreeSet::new();
        for id in self.corpus.encoded.keys() {
            all_sources.insert(id);
        }
        for id in other.corpus.encoded.keys() {
            all_sources.insert(id);
        }
        for id in all_sources {
            let a = match self.corpus.encoded.get(id) {
                Some(enc) => enc.vec_z.as_slice(),
                None => zero_z.as_slice(),
            };
            let b = match other.corpus.encoded.get(id) {
                Some(enc) => enc.vec_z.as_slice(),
                None => zero_z.as_slice(),
            };
            continuous_total += l2_distance(a, b)?;
        }

        let cont_q = f32_to_exact_q(continuous_total, 1_000_000)?;
        Ok(cont_q.add(&exact_temporal_total))
    }
}

/// Exact arbitrary-precision clock-bridge-aware behavioral distance between two optional
/// [`ClockInstant`]s in `exact::num::Q` (ZERO `i128` overflow, ZERO float `1e-6` floor!).
fn instant_behavioral_distance_exact(
    a: Option<&ClockInstant>,
    b: Option<&ClockInstant>,
    bridges: &[ClockBridge],
) -> Result<Q, LatentError> {
    let ns_per_sec = Q::from_u64(1_000_000_000);
    match (a, b) {
        (None, None) => Ok(Q::zero()),
        (Some(_), None) | (None, Some(_)) => Ok(Q::one()),
        (Some(lhs), Some(rhs)) => match compare_instants(lhs, rhs, bridges) {
            TemporalOrder::ExactEqual { .. } => Ok(Q::zero()),
            TemporalOrder::StrictlyBefore {
                min_gap_ns,
                max_gap_ns,
                ..
            }
            | TemporalOrder::StrictlyAfter {
                min_gap_ns,
                max_gap_ns,
                ..
            } => {
                // mid_s + width_s = (3*hi - lo) / (2 * 10^9)
                let lo_q = Int::of(Sign::Pos, min_gap_ns).to_q();
                let hi_q = Int::of(Sign::Pos, max_gap_ns).to_q();
                let three_hi = Q::from_u64(3).mul(&hi_q);
                let num = three_hi.sub(&lo_q).max(&Q::zero());
                let den = Q::from_u64(2).mul(&ns_per_sec);
                q_div(&num, &den).map_err(LatentError::from)
            }
            TemporalOrder::BoundedOverlap {
                min_diff_ns,
                max_diff_ns,
                ..
            } => {
                let width_int = int_sub(&max_diff_ns, &min_diff_ns);
                let width_mag = match width_int {
                    Int::Zero => Mag::zero(),
                    Int::Of {
                        sign: Sign::Pos,
                        mag,
                    } => mag.into_mag(),
                    Int::Of {
                        sign: Sign::Neg,
                        mag: _,
                    } => Mag::zero(),
                };
                let num = Int::of(Sign::Pos, width_mag).to_q();
                q_div(&num, &ns_per_sec).map_err(LatentError::from)
            }
            TemporalOrder::Uncomparable { .. } => Ok(Q::one()),
        },
    }
}

fn hash_str(h: &mut Sha256, s: &str) {
    let len = u64::try_from(s.len()).expect("string len fits u64");
    h.update(len.to_le_bytes());
    h.update(s.as_bytes());
}
