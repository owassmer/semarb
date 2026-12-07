//! Orthogonal 3-coordinate latent state `z_t = (S_t, F_t, A_t)` (`Realization/Latent.lean` Eqs.
//! 4–5, `NORTH_STAR_AND_REALITY.md` §2, `2026-12-07-centre-latent-reading-model.md` §2).
//!
//! - **`CorpusState` (`S_t`):** `reading::passage::PayloadStore` + `SourceBindingMap` + pretrained
//!   semantic block states (`d_sem`-dimensional embeddings from `bge-small-en-v1.5` / `bison-1` /
//!   Gemma 4 31B, ZERO hashed n-grams!) and cross-block-attended source representations (`d_z`).
//!   Exact permutation invariance (`corpus_digest()` over canonical `BTreeMap`) and collision-checked
//!   finite admitted byte recovery (`fetch_admitted_bytes`).
//! - **`StreamFilterBank` (`F_t`):** per-subject continuous-time neural SSM states (initialized via
//!   `init_subject_from_meaning` BEFORE the first print!) coupled through a shared multi-venue
//!   market-factor summary `g_t` (`d_g`), carrying explicit clock-uncertainty variance `uncertainty_var`.
//! - **`ProvenanceWorkspace` (`A_t`):** 5-stratum non-interfering workspace (`RecordObs`,
//!   `CorpusDecl`, `DefEq`, `NormConseq`, isolated ephemeral `QueryHyp`) enforcing
//!   `ProvenanceStratum::flows_to`.

use std::collections::{BTreeMap, BTreeSet};

use dataset::clock::{compare_instants, ClockBridge, Instant, TemporalOrder};
use dataset::evaluator::{PermittedCoverageSummary, ProvenanceStratum};
use dataset::objects::SubjectId;
use dataset::permission::InformationTerm;
use dataset::rat::ExactRat;
use reading::passage::{
    PayloadStore, SourceBindingMap, SourceStatus, SourceVersionBinding, WriterScopedSourceId,
};
use sha2::{Digest as _, Sha256};
use tape::record::Digest;

use crate::bundle::ArchSpec;
use crate::math::{f32_to_exact_rat, i128_to_f32, l2_distance};
use crate::LatentError;

/// Pretrained semantic block representation + neural cross-block-attended source state (`S_t`).
#[derive(Debug, Clone, PartialEq)]
pub struct EncodedSource {
    pub binding_id: WriterScopedSourceId,
    pub payload_digest: Digest,
    /// Pretrained transformer block embeddings (`K x d_sem`, e.g., 384-d BGE / 3072-d Gemma 4 31B).
    pub semantic_blocks: Vec<Vec<f32>>,
    /// Neural cross-block-attended source representation `s_i in R^{d_z}`.
    pub vec_z: Vec<f32>,
}

/// Coordinate 1 (`S_t`): permutation-invariant writer-scoped governing corpus with exact byte
/// addressability and pretrained block-level semantic memory.
#[derive(Debug, Clone, Default)]
pub struct CorpusState {
    pub payloads: PayloadStore,
    pub bindings: SourceBindingMap,
    pub encoded: BTreeMap<WriterScopedSourceId, EncodedSource>,
    /// Optional subject-to-source links connecting contracts/listings to their governing sources.
    pub subject_sources: BTreeMap<SubjectId, BTreeSet<WriterScopedSourceId>>,
    /// Functional uniqueness table `(encoder_digest.0, payload_digest.0) -> output_blocks_digest`
    /// (`sierra-centre-a399a10.md` §2: forbids distinct semantic blocks on identical `(encoder, bytes)`!).
    transform_outputs: BTreeMap<([u8; 32], [u8; 32]), Digest>,
}

impl CorpusState {
    pub fn new() -> Self {
        CorpusState::default()
    }

    /// Enforce functional uniqueness `(encoder_digest, payload_digest) -> output_blocks_digest`.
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

    /// Recover exact raw bytes strictly over the finite collision-checked admitted payload store
    /// (`Latent.lean` Eq. 5 `bytesAddressable`).
    pub fn fetch_admitted_bytes(&self, digest: Digest) -> Option<&[u8]> {
        self.payloads.fetch_by_digest(digest)
    }

    /// Link a writer-scoped subject (e.g. a contract or agreement) to an admitted governing source.
    pub fn link_subject_source(
        &mut self,
        subject: SubjectId,
        source_id: WriterScopedSourceId,
    ) -> Result<(), LatentError> {
        if !self.encoded.contains_key(&source_id) {
            return Err(LatentError::QueryError {
                detail: format!(
                    "cannot link subject {} to unadmitted source {}/{}/{}",
                    subject.key, source_id.authority, source_id.source_key, source_id.version_id
                ),
            });
        }
        self.subject_sources
            .entry(subject)
            .or_default()
            .insert(source_id);
        Ok(())
    }

    /// Canonical permutation-invariant SHA-256 digest of `S_t`: admitting sources in ANY order
    /// produces a bit-identical digest (`Latent.lean` Eq. 4 `corpusPermInvariant`)!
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

    /// Iterate strictly over active (non-withdrawn) encoded sources in canonical order.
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

    /// Convenience accessor for a binding by writer-scoped ID.
    pub fn binding(&self, id: &WriterScopedSourceId) -> Option<&SourceVersionBinding> {
        self.bindings.get(id)
    }
}

/// Per-subject continuous-time neural SSM filter state inside `F_t`.
#[derive(Debug, Clone, PartialEq)]
pub struct SubjectFilterState {
    pub latent: Vec<f32>,
    /// Positive epistemic & clock-uncertainty variance accumulator (`len == d_z`).
    pub uncertainty_var: Vec<f32>,
    pub last_instant: Option<Instant>,
    /// General continuous quoted executable price/value in `R` (covers binary `[0, 1]` contracts,
    /// `$90k` crypto futures/perps, option verticals, credit spreads, and scalar settlements alike!).
    pub last_quoted_mid: Option<f32>,
    /// True when this subject was initialized directly from its governing meaning via
    /// `init_subject_from_meaning` BEFORE its first market print!
    pub initialized_from_meaning: bool,
    pub update_count: u64,
}

/// Coordinate 2 (`F_t`): per-subject continuous-time neural SSM filters coupled through a shared
/// cross-venue / cross-asset market-factor summary `g_t`.
#[derive(Debug, Clone, PartialEq)]
pub struct StreamFilterBank {
    pub subjects: BTreeMap<SubjectId, SubjectFilterState>,
    /// Shared cross-venue market-factor summary `g_t in R^{d_g}` (explicitly cross-coordinate!).
    pub market_factor: Vec<f32>,
    pub last_global_instant: Option<Instant>,
}

impl StreamFilterBank {
    pub fn new(spec: ArchSpec) -> Self {
        StreamFilterBank {
            subjects: BTreeMap::new(),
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
///
/// Enforces `ProvenanceStratum::flows_to`: NO downward flow from `QueryHyp` into persistent
/// strata (`RecordObs`, `CorpusDecl`, `DefEq`, `NormConseq`), and `RecordObs` stays orthogonal to
/// `CorpusDecl`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProvenanceWorkspace {
    facts: BTreeMap<String, WorkspaceFact>,
}

impl ProvenanceWorkspace {
    pub fn new() -> Self {
        ProvenanceWorkspace::default()
    }

    /// Insert a fact strictly verifying that every contributing source stratum flows legally into
    /// `target_stratum` (`s.flows_to(target_stratum)`).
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

    /// Fork an ephemeral workspace carrying an added `QueryHyp` without mutating `self`.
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

/// One entity's exact fixed-point (`2^30`) QK-norm additive monoid contribution to the
/// `M = spec.num_inducing` canonical universe slots (enabling constant `O(M * d_z)` incremental
/// updates/withdrawals/self-exclusion and exact `O(N * M)` 2-hop Chapman-Kolmogorov attention
/// discovery across 180,000+ active markets!).
#[derive(Debug, Clone, PartialEq)]
pub struct EntityMonoidContrib {
    /// Fixed-point weighted value numerators (`len == num_inducing * d_z`).
    pub num_scaled: Vec<i128>,
    /// Fixed-point attention weight denominators (`len == num_inducing * num_heads`).
    pub den_scaled: Vec<i128>,
}

/// Exact `i128` commutative/associative additive monoid maintaining the `M = spec.num_inducing`
/// induced universe summary slots across ALL active sources `S_t` and subjects `F_t`.
///
/// Purely derived from `(S_t, F_t)` — NOT an independent coordinate in `state_distance` — and
/// algebraically invariant to insertion, update, and withdrawal order (`Eq. 1` & `Eq. 4` exact!).
#[derive(Debug, Clone)]
pub struct InducedUniverseBank {
    pub num_inducing: usize,
    pub num_heads: usize,
    pub d_z: usize,
    pub total_num: Vec<i128>,
    pub total_den: Vec<i128>,
    pub entity_count: usize,
    pub source_contribs: BTreeMap<WriterScopedSourceId, EntityMonoidContrib>,
    pub subject_contribs: BTreeMap<SubjectId, EntityMonoidContrib>,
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
        subject: SubjectId,
        contrib: EntityMonoidContrib,
    ) -> Result<(), LatentError> {
        if let Some(prev) = self.subject_contribs.remove(&subject) {
            self.sub_contrib(&prev)?;
        }
        self.add_contrib(&contrib)?;
        self.subject_contribs.insert(subject, contrib);
        Ok(())
    }

    /// Materialize the `M = num_inducing` universe summary slots in `O(M * d_z)` constant time,
    /// excluding optional `exclude_source` and `exclude_subject` by exact `i128` subtraction!
    pub fn materialize_slots(
        &self,
        exclude_source: Option<&WriterScopedSourceId>,
        exclude_subject: Option<&SubjectId>,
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

    /// Exact head-averaged Stage-1 attention share `alpha_{m -> e} = (1/H) sum_h w_{m,h}(e) / Z_{m,h}`
    /// (`len == num_inducing`, summing to `1.0` across all active entities `e` for every slot `m`).
    /// Combines with Stage-2 slot attention `beta(q)` via Chapman-Kolmogorov `sum_m beta_m * alpha_{m -> e}`
    /// for exact `O(N * M)` learned-attention `discover` with ZERO cosine proxy!
    pub fn stage1_attention_share(
        &self,
        contrib: &EntityMonoidContrib,
        exclude_source: Option<&WriterScopedSourceId>,
        exclude_subject: Option<&SubjectId>,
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
/// [`InformationTerm`] and custody-free permitted projection progress (ZERO raw tape `Seq`/`Cut`!).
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
    /// Exact `O(1)`-updatable additive-monoid induced universe summary bank (derived from `S_t ∪ F_t`).
    pub induced_bank: InducedUniverseBank,
}

impl LatentState {
    pub fn empty(spec: ArchSpec, term: InformationTerm) -> Result<Self, LatentError> {
        spec.validate()?;
        Ok(LatentState {
            spec,
            term,
            permitted_step: 0,
            projection_digest: Digest::of(b"latent-state-empty-v1"),
            corpus: CorpusState::new(),
            streams: StreamFilterBank::new(spec),
            workspace: ProvenanceWorkspace::new(),
            active_coverage: PermittedCoverageSummary {
                streams: Vec::new(),
            },
            induced_bank: InducedUniverseBank::empty(spec),
        })
    }

    /// Canonical behavioral latent distance `distZ(z_1, z_2)` as an exact rational (`ExactRat` on
    /// grid `1_000_000`), comparing ONLY the behavioral representation `(S_t, F_t)` including
    /// clock-bridge-aware temporal coordinates (delegates to [`Self::state_distance_with_bridges`]
    /// with `&[]`).
    pub fn state_distance(&self, other: &Self) -> Result<ExactRat, LatentError> {
        self.state_distance_with_bridges(other, &[])
    }

    /// Clock-bridge-aware behavioral latent distance `distZ(z_1, z_2 | bridges)`
    /// (`sierra-centre-a399a10.md` §4):
    /// - Strictly `0` when two histories differ ONLY by a shifted clock domain linked by an exact
    ///   attested [`ClockBridge`] (gauge-equivalent shifted clocks collapse!);
    /// - Strictly `> 0` when two prefixes have distinct `last_instant` or `last_global_instant`
    ///   (e.g. `t = 0` vs `t = 100s`), matching behavioral separation under any common future event!
    pub fn state_distance_with_bridges(
        &self,
        other: &Self,
        bridges: &[ClockBridge],
    ) -> Result<ExactRat, LatentError> {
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

        // Compare subject stream latents, uncertainty, continuous quoted mids, and exact bridged
        // instants across union.
        let mut all_subjects: BTreeSet<&SubjectId> = BTreeSet::new();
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
            exact_temporal_total = exact_temporal_total
                .checked_add(instant_behavioral_distance_exact(ia, ib, bridges)?)?;
        }

        // Compare active corpus source vectors across the union of source bindings.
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

        let cont_rat = f32_to_exact_rat(continuous_total, 1_000_000)?;
        cont_rat
            .checked_add(exact_temporal_total)
            .map_err(LatentError::from)
    }
}

/// Exact rational clock-bridge-aware behavioral distance between two optional [`Instant`]s
/// (ZERO float `1e-6` floor!):
/// - `0` iff both are `None` or `compare_instants` yields `ExactEqual`;
/// - Exact `(mid_ns + width_ns) / 10^9 > 0` for ANY positive nanosecond bridged separation
///   (even `1 ns` yields exact `1/1_000_000_000 > 0`!);
/// - Exact `(max_diff_ns - min_diff_ns) / 10^9` on `BoundedOverlap`;
/// - Exact `1` on missing-vs-present instant or `Uncomparable` domains.
fn instant_behavioral_distance_exact(
    a: Option<&Instant>,
    b: Option<&Instant>,
    bridges: &[ClockBridge],
) -> Result<ExactRat, LatentError> {
    const NS_PER_SEC: i128 = 1_000_000_000;
    match (a, b) {
        (None, None) => Ok(ExactRat::ZERO),
        (Some(_), None) | (None, Some(_)) => Ok(ExactRat::ONE),
        (Some(lhs), Some(rhs)) => match compare_instants(lhs, rhs, bridges) {
            TemporalOrder::ExactEqual { .. } => Ok(ExactRat::ZERO),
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
                let lo = min_gap_ns.max(0);
                let hi = max_gap_ns.max(lo);
                // mid_ns = (lo + hi) / 2, width_ns = hi - lo => mid_s + width_s = (3*hi - lo) / (2 * 10^9)
                let num = hi
                    .checked_mul(3)
                    .and_then(|v| v.checked_sub(lo))
                    .ok_or_else(|| LatentError::NonFiniteValue {
                        detail: "temporal gap overflow in instant_behavioral_distance_exact"
                            .to_owned(),
                    })?;
                let den = NS_PER_SEC
                    .checked_mul(2)
                    .ok_or_else(|| LatentError::NonFiniteValue {
                        detail: "NS_PER_SEC overflow".to_owned(),
                    })?;
                Ok(ExactRat::new(num, den)?)
            }
            TemporalOrder::BoundedOverlap {
                min_diff_ns,
                max_diff_ns,
                ..
            } => {
                let width = max_diff_ns
                    .checked_sub(min_diff_ns)
                    .ok_or_else(|| LatentError::NonFiniteValue {
                        detail: "overlap width overflow".to_owned(),
                    })?
                    .max(0);
                Ok(ExactRat::new(width, NS_PER_SEC)?)
            }
            TemporalOrder::Uncomparable { .. } => Ok(ExactRat::ONE),
        },
    }
}

fn hash_str(h: &mut Sha256, s: &str) {
    let len = u64::try_from(s.len()).expect("string len fits u64");
    h.update(len.to_le_bytes());
    h.update(s.as_bytes());
}
