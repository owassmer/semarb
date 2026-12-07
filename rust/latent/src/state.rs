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
    pub last_price_hint: Option<f32>,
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
        let mut total = l2_distance(&self.streams.market_factor, &other.streams.market_factor)?;
        total += instant_behavioral_distance(
            self.streams.last_global_instant.as_ref(),
            other.streams.last_global_instant.as_ref(),
            bridges,
        );
        let zero_z = vec![0.0f32; self.spec.d_z];

        // Compare subject stream latents, uncertainty, price hints, and bridged instants across union.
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
                    st.last_price_hint,
                    st.last_instant.as_ref(),
                ),
                None => (zero_z.as_slice(), zero_z.as_slice(), None, None),
            };
            let (b, vb, pb, ib) = match other.streams.subjects.get(s) {
                Some(st) => (
                    st.latent.as_slice(),
                    st.uncertainty_var.as_slice(),
                    st.last_price_hint,
                    st.last_instant.as_ref(),
                ),
                None => (zero_z.as_slice(), zero_z.as_slice(), None, None),
            };
            total += l2_distance(a, b)?;
            total += l2_distance(va, vb)?;
            total += match (pa, pb) {
                (Some(x), Some(y)) => (x - y).abs(),
                (Some(_), None) | (None, Some(_)) => 1.0,
                (None, None) => 0.0,
            };
            total += instant_behavioral_distance(ia, ib, bridges);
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
            total += l2_distance(a, b)?;
        }

        f32_to_exact_rat(total, 1_000_000)
    }
}

/// Symmetric clock-bridge-aware behavioral distance between two optional [`Instant`]s:
/// `0.0` iff both are `None` or `compare_instants` yields `ExactEqual`; strictly `> 0.0` for any
/// positive bridged separation, precision overlap discrepancy, or unbridged domain mismatch.
fn instant_behavioral_distance(
    a: Option<&Instant>,
    b: Option<&Instant>,
    bridges: &[ClockBridge],
) -> f32 {
    match (a, b) {
        (None, None) => 0.0,
        (Some(_), None) | (None, Some(_)) => 1.0,
        (Some(lhs), Some(rhs)) => match compare_instants(lhs, rhs, bridges) {
            TemporalOrder::ExactEqual { .. } => 0.0,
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
                let min_s = i128_to_f32(min_gap_ns.max(0)) / 1e9;
                let max_s = i128_to_f32(max_gap_ns.max(min_gap_ns)) / 1e9;
                let mid_s = 0.5 * (min_s + max_s);
                let width_s = (max_s - min_s).max(0.0);
                // Ensure any positive nanosecond gap yields a strictly positive finite float distance.
                let raw = mid_s.ln_1p() + width_s.ln_1p();
                if raw > 0.0 {
                    raw
                } else {
                    1e-6
                }
            }
            TemporalOrder::BoundedOverlap {
                min_diff_ns,
                max_diff_ns,
                ..
            } => {
                let width_s = i128_to_f32((max_diff_ns - min_diff_ns).max(0)) / 1e9;
                width_s.ln_1p()
            }
            TemporalOrder::Uncomparable { .. } => 1.0,
        },
    }
}

fn hash_str(h: &mut Sha256, s: &str) {
    let len = u64::try_from(s.len()).expect("string len fits u64");
    h.update(len.to_le_bytes());
    h.update(s.as_bytes());
}
