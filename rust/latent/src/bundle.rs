//! Content-addressed, custody-free [`WeightBundle`] (`manifest.json` + little-endian `f32`
//! `weights.bin`) for kernel-native **`semarb-zstar-v5`** (109 gauge-free canonical tensors) on
//! arbitrary-precision `exact::num::Q`, with canonical SHA-256 `bundle_digest` and
//! cut-authenticated activation (`2026-12-07-lcf-kernel-spec.md` §2).

use std::collections::BTreeMap;
use std::fmt;

use dataset::num_util::{hash_q, parse_q_ratio, q_to_ratio_string};
use dataset::objects::Dataset;
use dataset::permission::InformationTerm;
use dataset::scoring::LikelihoodKlBallCertificate;
use dataset::{Cut, Digest, Seq};
use exact::num::Q;
use serde_json::Value as JsonValue;
use sha2::{Digest as _, Sha256};

use crate::math::{check_finite, usize_to_f32};
use crate::LatentError;

pub const ARCHITECTURE_VERSION: &str = "semarb-zstar-v5";

/// Schema-driven dimensions of kernel-native **`semarb-zstar-v5`** (109 gauge-free canonical tensors):
///
/// - **8 mechanism-orthogonal lossless typed encoders (`-> R^{d_z}`)** matching ALL 7
///   `exact::history::Written` mechanisms + `ProtocolObservation` + `DeskReaderRecord`
///   exhaustively with ZERO wildcards, exact `UnitSpec::quantity` scaling, and renaming-invariant
///   `Shape` topology (Gate §6.4 equivariant by construction!).
/// - **Minute-one algebraic leg incidence (`init.leg_proj` + `init.leg_q`):** initializes new
///   multi-leg agreements by attending over BOTH `constituting_source` blocks AND live states
///   `{(sign_i, ln(1+ratio_i), z_{leg_i})}` of constituent legs before the first print!
/// - **$O(M \cdot d_z)$ exact `i128` ($2^{30}$) learned-sharpness `InducedUniverseBank`**
///   ($B = 16\ln 2$, `4.29B : 1` dynamic selectivity) and exact $O(N \cdot M)$ Chapman-Kolmogorov
///   2-hop learned-attention `discover`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArchSpec {
    pub d_sem: usize,
    pub d_z: usize,
    pub d_g: usize,
    pub d_h: usize,
    pub d_act: usize,
    pub d_exog: usize,
    pub num_heads: usize,
    pub num_inducing: usize,
    pub max_hypotheses: usize,
}

impl ArchSpec {
    pub const fn bge_small_default() -> Self {
        ArchSpec {
            d_sem: 384,
            d_z: 128,
            d_g: 64,
            d_h: 128,
            d_act: 16,
            d_exog: 16,
            num_heads: 4,
            num_inducing: 16,
            max_hypotheses: 4,
        }
    }

    pub fn validate(&self) -> Result<(), LatentError> {
        if self.d_sem == 0
            || self.d_z == 0
            || self.d_g == 0
            || self.d_h == 0
            || self.d_act == 0
            || self.d_exog == 0
            || self.num_heads == 0
            || self.num_inducing == 0
            || self.max_hypotheses == 0
        {
            return Err(LatentError::TensorShape {
                detail: "all ArchSpec dimensions must be > 0".to_owned(),
            });
        }
        if !self.d_z.is_multiple_of(self.num_heads) {
            return Err(LatentError::TensorShape {
                detail: format!(
                    "d_z({}) must be divisible by num_heads({})",
                    self.d_z, self.num_heads
                ),
            });
        }
        Ok(())
    }

    /// Canonical ordered 109-tensor gauge-free schema shared bit-for-bit with `model/architecture.py`!
    /// (Zero dead additive key biases before softmax — every tensor is strictly identifiable!)
    pub fn expected_tensors(&self) -> Vec<(String, Vec<usize>)> {
        let s = self;
        let ssm_in = 3 * s.d_z + s.d_g + 2;
        let g_gate_in = s.d_g + s.d_z;
        let init_in = 3 * s.d_z + s.d_g;
        let dyn_in = s.d_z + s.d_g + s.d_act + s.d_exog + 1;
        let reas_in = s.d_h + s.d_z + s.d_g + 8;
        let val_in = s.d_z + s.d_g + s.d_act;

        vec![
            // 1. Source cross-block encoder E_src (S_t, 14 gauge-free tensors)
            ("src.blk1.w".to_owned(), vec![s.d_z, s.d_sem]),
            ("src.blk1.b".to_owned(), vec![s.d_z]),
            ("src.blk2.w".to_owned(), vec![s.d_z, s.d_z]),
            ("src.blk2.b".to_owned(), vec![s.d_z]),
            ("src.ln_blk.gamma".to_owned(), vec![s.d_z]),
            ("src.ln_blk.beta".to_owned(), vec![s.d_z]),
            ("src.pool_q".to_owned(), vec![s.d_z]),
            ("src.wk.w".to_owned(), vec![s.d_z, s.d_z]),
            ("src.wv.w".to_owned(), vec![s.d_z, s.d_z]),
            ("src.wv.b".to_owned(), vec![s.d_z]),
            ("src.wo.w".to_owned(), vec![s.d_z, s.d_z]),
            ("src.wo.b".to_owned(), vec![s.d_z]),
            ("src.ln_out.gamma".to_owned(), vec![s.d_z]),
            ("src.ln_out.beta".to_owned(), vec![s.d_z]),
            // 2. Eight mechanism-orthogonal lossless typed ingress encoders -> R^{d_z} (37 tensors)
            // 2a. Venue Book & TradeFlow (BookSnapshot | LevelNow | LevelChange | Row* | Trade | Attestation; 5 tensors)
            ("enc.venue_book.w1".to_owned(), vec![s.d_z, 7]),
            ("enc.venue_book.b1".to_owned(), vec![s.d_z]),
            ("enc.venue_book.pool_q".to_owned(), vec![s.d_z]),
            ("enc.venue_book.wo".to_owned(), vec![s.d_z, s.d_z]),
            ("enc.venue_book.bo".to_owned(), vec![s.d_z]),
            // 2b. Venue Flow & RFQ firehose (Fill | InterestStep | Refusal | ListingTerms; 5 tensors)
            ("enc.venue_flow.w1".to_owned(), vec![s.d_z, 8]),
            ("enc.venue_flow.b1".to_owned(), vec![s.d_z]),
            ("enc.venue_flow.pool_q".to_owned(), vec![s.d_z]),
            ("enc.venue_flow.wo".to_owned(), vec![s.d_z, s.d_z]),
            ("enc.venue_flow.bo".to_owned(), vec![s.d_z]),
            // 2c. Power & Catastrophic-Tail ExerciseEntry (Fix | Convert | Halt | Bust | Liquidate | Amend | Terminate; 5 tensors)
            ("enc.power.w1".to_owned(), vec![s.d_z, 16]),
            ("enc.power.b1".to_owned(), vec![s.d_z]),
            ("enc.power.pool_q".to_owned(), vec![s.d_z]),
            ("enc.power.wo".to_owned(), vec![s.d_z, s.d_z]),
            ("enc.power.bo".to_owned(), vec![s.d_z]),
            // 2d. Publisher ReportEntry (unit-normalized value, signed innovation, relative return, revises, 5-dim Shape; 4 tensors)
            ("enc.publisher.w1".to_owned(), vec![s.d_z, 10]),
            ("enc.publisher.b1".to_owned(), vec![s.d_z]),
            ("enc.publisher.w2".to_owned(), vec![s.d_z, s.d_z]),
            ("enc.publisher.b2".to_owned(), vec![s.d_z]),
            // 2e. Keeper (Posting | Attestation | Entitlement) & Rail (RailEntry) encoder (4 tensors)
            ("enc.keeper_rail.w1".to_owned(), vec![s.d_z, 16]),
            ("enc.keeper_rail.b1".to_owned(), vec![s.d_z]),
            ("enc.keeper_rail.w2".to_owned(), vec![s.d_z, s.d_z]),
            ("enc.keeper_rail.b2".to_owned(), vec![s.d_z]),
            // 2f. Corpus, Parties, SystemOneReply (S1RPLY02) & Protocol/Desk meta set encoder (5 tensors)
            ("enc.corpus_parties.w1".to_owned(), vec![s.d_z, 8]),
            ("enc.corpus_parties.b1".to_owned(), vec![s.d_z]),
            ("enc.corpus_parties.pool_q".to_owned(), vec![s.d_z]),
            ("enc.corpus_parties.wo".to_owned(), vec![s.d_z, s.d_z]),
            ("enc.corpus_parties.bo".to_owned(), vec![s.d_z]),
            // 2g. ExactCoreVerdict & arbitrary-arity graded CashCompletion set encoder (5 tensors)
            ("enc.exact_core.w1".to_owned(), vec![s.d_z, 5]),
            ("enc.exact_core.b1".to_owned(), vec![s.d_z]),
            ("enc.exact_core.pool_q".to_owned(), vec![s.d_z]),
            ("enc.exact_core.wo".to_owned(), vec![s.d_z, s.d_z]),
            ("enc.exact_core.bo".to_owned(), vec![s.d_z]),
            // 2h. Orthogonal ViewAttribution, Coverage, Revision & Transport/Undescribed FiLM modulator (4 tensors)
            ("enc.prov.gw".to_owned(), vec![s.d_z, 10]),
            ("enc.prov.gb".to_owned(), vec![s.d_z]),
            ("enc.prov.bw".to_owned(), vec![s.d_z, 10]),
            ("enc.prov.bb".to_owned(), vec![s.d_z]),
            // 3. Shared O(1) Induced Universe Memory + live cross-entity attention xent.* (14 gauge-free tensors)
            ("xent.induce".to_owned(), vec![s.num_inducing, s.d_z]),
            ("xent.ind_wk.w".to_owned(), vec![s.d_z, s.d_z]),
            ("xent.ind_wk.b".to_owned(), vec![s.d_z]),
            ("xent.ind_wv.w".to_owned(), vec![s.d_z, s.d_z]),
            ("xent.ind_wv.b".to_owned(), vec![s.d_z]),
            ("xent.wq.w".to_owned(), vec![s.d_z, s.d_z]),
            ("xent.wq.b".to_owned(), vec![s.d_z]),
            ("xent.wk.w".to_owned(), vec![s.d_z, s.d_z]),
            ("xent.wv.w".to_owned(), vec![s.d_z, s.d_z]),
            ("xent.wv.b".to_owned(), vec![s.d_z]),
            ("xent.wo.w".to_owned(), vec![s.d_z, s.d_z]),
            ("xent.wo.b".to_owned(), vec![s.d_z]),
            ("xent.ln.gamma".to_owned(), vec![s.d_z]),
            ("xent.ln.beta".to_owned(), vec![s.d_z]),
            // 4. Minute-one semantic + algebraic leg-incidence initializer (5 tensors)
            ("init.leg_proj.w".to_owned(), vec![s.d_z, s.d_z + 2]),
            ("init.leg_proj.b".to_owned(), vec![s.d_z]),
            ("init.leg_q".to_owned(), vec![s.d_z]),
            ("init.w1".to_owned(), vec![s.d_z, init_in]),
            ("init.b1".to_owned(), vec![s.d_z]),
            // 5. Continuous-time neural SSM + shared factor g_t (F_t, 10 tensors)
            ("ssm.log_lambda".to_owned(), vec![s.d_z]),
            ("ssm.gate.w".to_owned(), vec![s.d_z, ssm_in]),
            ("ssm.gate.b".to_owned(), vec![s.d_z]),
            ("ssm.cand.w".to_owned(), vec![s.d_z, ssm_in]),
            ("ssm.cand.b".to_owned(), vec![s.d_z]),
            ("ssm.g_log_lambda".to_owned(), vec![s.d_g]),
            ("ssm.f_to_g.w".to_owned(), vec![s.d_g, s.d_z]),
            ("ssm.f_to_g.b".to_owned(), vec![s.d_g]),
            ("ssm.g_gate.w".to_owned(), vec![s.d_g, g_gate_in]),
            ("ssm.g_gate.b".to_owned(), vec![s.d_g]),
            // 6. Action- and exogenous-conditioned dynamics predictor P_phi (6 tensors)
            ("dyn.hidden.w".to_owned(), vec![s.d_z, dyn_in]),
            ("dyn.hidden.b".to_owned(), vec![s.d_z]),
            ("dyn.mu.w".to_owned(), vec![s.d_z, s.d_z]),
            ("dyn.mu.b".to_owned(), vec![s.d_z]),
            ("dyn.logvar.w".to_owned(), vec![s.d_z, s.d_z]),
            ("dyn.logvar.b".to_owned(), vec![s.d_z]),
            // 7. Claim-order-permutation-equivariant FiLM CEGIS reasoner R_psi (12 tensors)
            ("reas.init.w".to_owned(), vec![s.d_h, s.d_z + s.d_g]),
            ("reas.init.b".to_owned(), vec![s.d_h]),
            ("reas.gate.w".to_owned(), vec![s.d_h, reas_in]),
            ("reas.gate.b".to_owned(), vec![s.d_h]),
            ("reas.cand.w".to_owned(), vec![s.d_h, reas_in]),
            ("reas.cand.b".to_owned(), vec![s.d_h]),
            ("reas.voi.w".to_owned(), vec![2, s.d_h]),
            ("reas.voi.b".to_owned(), vec![2]),
            ("reas.film.w".to_owned(), vec![2 * s.d_z, s.d_h]),
            ("reas.film.b".to_owned(), vec![2 * s.d_z]),
            ("reas.prop.w".to_owned(), vec![2, s.d_h + s.d_z + s.d_g]),
            ("reas.prop.b".to_owned(), vec![2]),
            // 8. Whole polymorphic readout & unified meta-agency value heads (11 gauge-free tensors)
            ("read.prob.w".to_owned(), vec![2, s.d_z + s.d_g]),
            ("read.prob.b".to_owned(), vec![2]),
            ("read.cash.w".to_owned(), vec![3, s.d_z + s.d_g]),
            ("read.cash.b".to_owned(), vec![3]),
            ("read.sem.wq.w".to_owned(), vec![s.d_z, s.d_z + s.d_g]),
            ("read.sem.wq.b".to_owned(), vec![s.d_z]),
            ("read.sem.wk.w".to_owned(), vec![s.d_z, s.d_z]),
            ("read.time.w".to_owned(), vec![1, s.d_z + s.d_g]),
            ("read.time.b".to_owned(), vec![1]),
            ("val.cont.w".to_owned(), vec![2, val_in]),
            ("val.cont.b".to_owned(), vec![2]),
        ]
    }
}

/// Metadata for one tensor stored contiguously in little-endian `f32` `weights.bin`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TensorMeta {
    pub name: String,
    pub shape: Vec<usize>,
    pub offset_floats: usize,
    pub len_floats: usize,
}

/// Scoped calibration certificate record embedded canonically inside [`WeightBundleManifest`]
/// using arbitrary-precision `exact::num::Q`.
#[derive(Clone, PartialEq, Eq)]
pub struct ScopedCalibrationSummary {
    pub scope_id: String,
    pub population_id: String,
    pub causal_selected_step: u64,
    pub causal_issued_step: u64,
    pub causal_revealed_step: u64,
    pub proper_brier: Option<Q>,
    pub escrow_e_value: Option<Q>,
    pub kl_certificate: Option<LikelihoodKlBallCertificate>,
    pub realized_net_cash_usd: Option<Q>,
}

impl fmt::Debug for ScopedCalibrationSummary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ScopedCalibrationSummary")
            .field("scope_id", &self.scope_id)
            .field("population_id", &self.population_id)
            .field(
                "proper_brier",
                &self.proper_brier.as_ref().map(q_to_ratio_string),
            )
            .field(
                "escrow_e_value",
                &self.escrow_e_value.as_ref().map(q_to_ratio_string),
            )
            .field("kl_certificate", &self.kl_certificate)
            .field(
                "realized_net_cash_usd",
                &self.realized_net_cash_usd.as_ref().map(q_to_ratio_string),
            )
            .finish()
    }
}

/// Canonical manifest of a portable [`WeightBundle`] (ZERO raw tape custody fields!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WeightBundleManifest {
    pub architecture_version: String,
    pub model_id: String,
    pub spec: ArchSpec,
    pub evaluator_version_digest: Digest,
    pub parent_bundle_digest: Option<Digest>,
    pub information_term: InformationTerm,
    pub permitted_training_digest: Digest,
    pub weights_sha256: Digest,
    pub tensors: Vec<TensorMeta>,
    pub calibration: Vec<ScopedCalibrationSummary>,
}

/// Loaded, verified, immutable content-addressed [`WeightBundle`].
#[derive(Debug, Clone)]
pub struct WeightBundle {
    manifest: WeightBundleManifest,
    bundle_digest: Digest,
    weights: Vec<f32>,
    tensor_index: BTreeMap<String, (usize, usize)>,
}

/// **LCF-sealed** cut-authenticated authorization activating a specific [`WeightBundle`] for desk
/// use (`2026-12-07-lcf-kernel-spec.md` §2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthorizedActivation {
    bundle_digest: Digest,
    authorized_scope: String,
    authorization_digest: Digest,
    recorded_authorization_seq: Seq,
    activated_at_cut: Cut,
}

impl AuthorizedActivation {
    pub fn verify_on(
        bundle: &WeightBundle,
        recorded_authorization_seq: Seq,
        activated_at_cut: Cut,
        dataset: &Dataset,
    ) -> Result<Self, LatentError> {
        if activated_at_cut == Cut::empty() || activated_at_cut.next.0 == 0 {
            return Err(LatentError::UnauthorizedActivation {
                detail:
                    "cannot activate a WeightBundle on the empty cut without recorded authority"
                        .to_owned(),
            });
        }
        if recorded_authorization_seq.0 >= activated_at_cut.next.0 {
            return Err(LatentError::UnauthorizedActivation {
                detail: format!(
                    "authorization seq {} was not issued before activation cut {}",
                    recorded_authorization_seq.0, activated_at_cut.next.0
                ),
            });
        }
        dataset
            .assert_authenticated_cut(activated_at_cut)
            .map_err(|err| LatentError::UnauthorizedActivation {
                detail: format!("activation cut not authenticated on dataset: {err}"),
            })?;
        let Some(rec_auth) = dataset.recorded_authorization(recorded_authorization_seq) else {
            return Err(LatentError::UnauthorizedActivation {
                detail: format!(
                    "no constitutive RecordedAuthorization exists on dataset at seq {} (What::Began alone is never authorization!)",
                    recorded_authorization_seq.0
                ),
            });
        };
        if rec_auth.recorded_at_cut().next > activated_at_cut.next {
            return Err(LatentError::UnauthorizedActivation {
                detail: format!(
                    "RecordedAuthorization at seq {} became usable at cut {} > activation cut {}",
                    recorded_authorization_seq.0,
                    rec_auth.recorded_at_cut().next.0,
                    activated_at_cut.next.0
                ),
            });
        }
        if rec_auth.bundle_digest() != bundle.bundle_digest {
            return Err(LatentError::UnauthorizedActivation {
                detail: format!(
                    "RecordedAuthorization bundle_digest {} != loaded bundle {}",
                    rec_auth.bundle_digest(),
                    bundle.bundle_digest
                ),
            });
        }
        Ok(AuthorizedActivation {
            bundle_digest: bundle.bundle_digest,
            authorized_scope: rec_auth.authorized_scope().to_owned(),
            authorization_digest: rec_auth.authorization_digest(),
            recorded_authorization_seq,
            activated_at_cut,
        })
    }

    pub fn bundle_digest(&self) -> Digest {
        self.bundle_digest
    }

    pub fn authorized_scope(&self) -> &str {
        &self.authorized_scope
    }

    pub fn authorization_digest(&self) -> Digest {
        self.authorization_digest
    }

    pub fn recorded_authorization_seq(&self) -> Seq {
        self.recorded_authorization_seq
    }

    pub fn activated_at_cut(&self) -> Cut {
        self.activated_at_cut
    }
}

fn hash_str(h: &mut Sha256, s: &str) {
    let len = u64::try_from(s.len()).expect("string len fits u64");
    h.update(len.to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_opt_q(h: &mut Sha256, opt: Option<&Q>) {
    match opt {
        Some(r) => {
            h.update([1u8]);
            hash_q(h, r);
        }
        None => h.update([0u8]),
    }
}

/// Compute the canonical SHA-256 `bundle_digest` committing to EVERY semantic field of the
/// manifest and the exact `weights_sha256` (ZERO run/cut custody!).
pub fn compute_bundle_digest(m: &WeightBundleManifest) -> Digest {
    let mut h = Sha256::new();
    hash_str(&mut h, &m.architecture_version);
    hash_str(&mut h, &m.model_id);
    for dim in [
        m.spec.d_sem,
        m.spec.d_z,
        m.spec.d_g,
        m.spec.d_h,
        m.spec.d_act,
        m.spec.d_exog,
        m.spec.num_heads,
        m.spec.num_inducing,
        m.spec.max_hypotheses,
    ] {
        h.update(u64::try_from(dim).expect("dim fits u64").to_le_bytes());
    }
    h.update(m.evaluator_version_digest.0);
    match m.parent_bundle_digest {
        Some(p) => {
            h.update([1u8]);
            h.update(p.0);
        }
        None => h.update([0u8]),
    }
    match &m.information_term {
        InformationTerm::Unrestricted => h.update([0u8]),
        InformationTerm::Restricted {
            term_id,
            party,
            purpose,
            source_authority_ref,
        } => {
            h.update([1u8]);
            hash_str(&mut h, term_id);
            hash_str(&mut h, party);
            hash_str(&mut h, purpose);
            hash_str(&mut h, source_authority_ref);
        }
    }
    h.update(m.permitted_training_digest.0);
    h.update(m.weights_sha256.0);
    h.update(
        u64::try_from(m.tensors.len())
            .expect("len fits u64")
            .to_le_bytes(),
    );
    for t in &m.tensors {
        hash_str(&mut h, &t.name);
        h.update(
            u64::try_from(t.shape.len())
                .expect("len fits u64")
                .to_le_bytes(),
        );
        for &d in &t.shape {
            h.update(u64::try_from(d).expect("dim fits u64").to_le_bytes());
        }
        h.update(
            u64::try_from(t.offset_floats)
                .expect("fits u64")
                .to_le_bytes(),
        );
        h.update(u64::try_from(t.len_floats).expect("fits u64").to_le_bytes());
    }
    h.update(
        u64::try_from(m.calibration.len())
            .expect("len fits u64")
            .to_le_bytes(),
    );
    for c in &m.calibration {
        hash_str(&mut h, &c.scope_id);
        hash_str(&mut h, &c.population_id);
        h.update(c.causal_selected_step.to_le_bytes());
        h.update(c.causal_issued_step.to_le_bytes());
        h.update(c.causal_revealed_step.to_le_bytes());
        hash_opt_q(&mut h, c.proper_brier.as_ref());
        hash_opt_q(&mut h, c.escrow_e_value.as_ref());
        match &c.kl_certificate {
            Some(kl) => {
                h.update([1u8]);
                h.update(kl.sample_count_t().to_le_bytes());
                hash_q(&mut h, kl.min_observed_likelihood());
                hash_q(&mut h, kl.log_regret_bound_r());
                hash_q(&mut h, kl.survival_alpha());
                hash_q(&mut h, kl.kl_radius_upper_rho());
                hash_str(&mut h, kl.scope_id());
                hash_str(&mut h, kl.population_id());
            }
            None => h.update([0u8]),
        }
        hash_opt_q(&mut h, c.realized_net_cash_usd.as_ref());
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&h.finalize());
    Digest(out)
}

impl WeightBundle {
    pub fn deterministic_init(
        spec: ArchSpec,
        model_id: impl Into<String>,
        evaluator_version_digest: Digest,
        information_term: InformationTerm,
        permitted_training_digest: Digest,
        seed: u64,
    ) -> Result<Self, LatentError> {
        spec.validate()?;
        let schema = spec.expected_tensors();
        let mut weights = Vec::new();
        let mut tensors = Vec::with_capacity(schema.len());
        let mut rng_state = seed ^ 0x9E37_79B9_7F4A_7C15;

        for (name, shape) in schema {
            let mut len = 1usize;
            for &d in &shape {
                len = len.checked_mul(d).ok_or_else(|| LatentError::TensorShape {
                    detail: format!("tensor `{name}` shape overflow"),
                })?;
            }
            let offset_floats = weights.len();
            if name.ends_with(".gamma") {
                weights.extend(std::iter::repeat_n(1.0f32, len));
            } else if name.ends_with(".b")
                || name.ends_with(".b1")
                || name.ends_with(".b2")
                || name.ends_with(".bo")
                || name.ends_with(".gb")
                || name.ends_with(".bb")
                || name.ends_with(".beta")
                || name.ends_with(".log_lambda")
                || name.ends_with(".g_log_lambda")
            {
                let init_v = if name.contains("log_lambda") {
                    -1.0f32
                } else {
                    0.0f32
                };
                weights.extend(std::iter::repeat_n(init_v, len));
            } else {
                let fan_in = if shape.len() >= 2 { shape[1] } else { shape[0] };
                let scale = (1.0f32 / usize_to_f32(fan_in).max(1.0)).sqrt() * 0.5;
                for _ in 0..len {
                    rng_state = rng_state.wrapping_add(0x9E37_79B9_7F4A_7C15);
                    let mut z = rng_state;
                    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                    z ^= z >> 31;
                    let low16 = u16::try_from(z & 0xFFFF).expect("16-bit mask fits u16");
                    let u = (f32::from(low16) / 65535.0) * 2.0 - 1.0;
                    weights.push(u * scale);
                }
            }
            tensors.push(TensorMeta {
                name,
                shape,
                offset_floats,
                len_floats: len,
            });
        }

        let raw_bytes = floats_to_le_bytes(&weights);
        let weights_sha256 = Digest::of(&raw_bytes);
        let manifest = WeightBundleManifest {
            architecture_version: ARCHITECTURE_VERSION.to_owned(),
            model_id: model_id.into(),
            spec,
            evaluator_version_digest,
            parent_bundle_digest: None,
            information_term,
            permitted_training_digest,
            weights_sha256,
            tensors,
            calibration: Vec::new(),
        };
        Self::from_parts(manifest, weights)
    }

    pub fn from_parts(
        manifest: WeightBundleManifest,
        weights: Vec<f32>,
    ) -> Result<Self, LatentError> {
        if manifest.architecture_version != ARCHITECTURE_VERSION {
            return Err(LatentError::BundleIntegrity {
                detail: format!(
                    "unsupported architecture_version `{}` (expected `{ARCHITECTURE_VERSION}`)",
                    manifest.architecture_version
                ),
            });
        }
        manifest.spec.validate()?;
        check_finite(&weights, "weights")?;

        let raw_bytes = floats_to_le_bytes(&weights);
        let actual_sha = Digest::of(&raw_bytes);
        if actual_sha != manifest.weights_sha256 {
            return Err(LatentError::DigestMismatch {
                expected: manifest.weights_sha256,
                actual: actual_sha,
            });
        }

        let expected = manifest.spec.expected_tensors();
        if manifest.tensors.len() != expected.len() {
            return Err(LatentError::TensorShape {
                detail: format!(
                    "manifest tensor count {} != expected {}",
                    manifest.tensors.len(),
                    expected.len()
                ),
            });
        }

        let mut tensor_index = BTreeMap::new();
        let mut cursor = 0usize;
        for (meta, (exp_name, exp_shape)) in manifest.tensors.iter().zip(expected.iter()) {
            if &meta.name != exp_name || &meta.shape != exp_shape {
                return Err(LatentError::TensorShape {
                    detail: format!(
                        "tensor mismatch: got `{}` {:?}, expected `{exp_name}` {exp_shape:?}",
                        meta.name, meta.shape
                    ),
                });
            }
            let mut exp_len = 1usize;
            for &d in exp_shape {
                exp_len = exp_len
                    .checked_mul(d)
                    .ok_or_else(|| LatentError::TensorShape {
                        detail: format!("tensor `{exp_name}` len overflow"),
                    })?;
            }
            if meta.len_floats != exp_len || meta.offset_floats != cursor {
                return Err(LatentError::TensorShape {
                    detail: format!(
                        "tensor `{exp_name}` offset/len ({}, {}) != expected ({cursor}, {exp_len})",
                        meta.offset_floats, meta.len_floats
                    ),
                });
            }
            cursor = cursor
                .checked_add(exp_len)
                .ok_or_else(|| LatentError::TensorShape {
                    detail: "total weights length overflow".to_owned(),
                })?;
            tensor_index.insert(meta.name.clone(), (meta.offset_floats, meta.len_floats));
        }
        if weights.len() != cursor {
            return Err(LatentError::TensorShape {
                detail: format!(
                    "weights float len {} != manifest total {cursor}",
                    weights.len()
                ),
            });
        }

        for cal in &manifest.calibration {
            if !(cal.causal_selected_step <= cal.causal_issued_step
                && cal.causal_issued_step < cal.causal_revealed_step)
            {
                return Err(LatentError::BundleIntegrity {
                    detail: format!(
                        "calibration scope `{}` violates strict causality ({} <= {} < {})",
                        cal.scope_id,
                        cal.causal_selected_step,
                        cal.causal_issued_step,
                        cal.causal_revealed_step
                    ),
                });
            }
        }

        let bundle_digest = compute_bundle_digest(&manifest);
        Ok(WeightBundle {
            manifest,
            bundle_digest,
            weights,
            tensor_index,
        })
    }

    pub fn load_and_verify(
        manifest_json_bytes: &[u8],
        weights_le_bytes: &[u8],
    ) -> Result<Self, LatentError> {
        if !weights_le_bytes.len().is_multiple_of(4) {
            return Err(LatentError::BundleIntegrity {
                detail: format!(
                    "weights.bin byte length {} is not a multiple of 4",
                    weights_le_bytes.len()
                ),
            });
        }
        let (chunks, _) = weights_le_bytes.as_chunks::<4>();
        let mut weights = Vec::with_capacity(chunks.len());
        for &arr in chunks {
            weights.push(f32::from_le_bytes(arr));
        }

        let root: JsonValue = serde_json::from_slice(manifest_json_bytes).map_err(|err| {
            LatentError::BundleIntegrity {
                detail: format!("manifest.json parse error: {err}"),
            }
        })?;
        let obj = as_object(&root, "manifest root")?;
        let architecture_version = req_str(obj, "architecture_version")?;
        let model_id = req_str(obj, "model_id")?;
        let spec_obj = as_object(req_field(obj, "spec")?, "spec")?;
        let spec = ArchSpec {
            d_sem: req_usize(spec_obj, "d_sem")?,
            d_z: req_usize(spec_obj, "d_z")?,
            d_g: req_usize(spec_obj, "d_g")?,
            d_h: req_usize(spec_obj, "d_h")?,
            d_act: req_usize(spec_obj, "d_act")?,
            d_exog: req_usize(spec_obj, "d_exog")?,
            num_heads: req_usize(spec_obj, "num_heads")?,
            num_inducing: req_usize(spec_obj, "num_inducing")?,
            max_hypotheses: req_usize(spec_obj, "max_hypotheses")?,
        };
        let evaluator_version_digest =
            parse_hex_digest(&req_str(obj, "evaluator_version_digest")?)?;
        let parent_bundle_digest = match req_field(obj, "parent_bundle_digest")? {
            JsonValue::Null => None,
            JsonValue::String(s) => Some(parse_hex_digest(s)?),
            JsonValue::Bool(_)
            | JsonValue::Number(_)
            | JsonValue::Array(_)
            | JsonValue::Object(_) => {
                return Err(LatentError::BundleIntegrity {
                    detail: "parent_bundle_digest must be hex string or null".to_owned(),
                });
            }
        };
        let info_obj = as_object(req_field(obj, "information_term")?, "information_term")?;
        let information_term = match req_str(info_obj, "kind")?.as_str() {
            "unrestricted" => InformationTerm::Unrestricted,
            "restricted" => {
                let term_id = req_str(info_obj, "term_id")?;
                let party = req_str(info_obj, "party")?;
                let purpose = req_str(info_obj, "purpose")?;
                let source_authority_ref = req_str(info_obj, "source_authority_ref")?;
                InformationTerm::Restricted {
                    term_id,
                    party,
                    purpose,
                    source_authority_ref,
                }
            }
            other => {
                return Err(LatentError::BundleIntegrity {
                    detail: format!("unknown information_term kind `{other}`"),
                });
            }
        };
        let permitted_training_digest =
            parse_hex_digest(&req_str(obj, "permitted_training_digest")?)?;
        let weights_sha256 = parse_hex_digest(&req_str(obj, "weights_sha256")?)?;

        let tensors_arr = as_array(req_field(obj, "tensors")?, "tensors")?;
        let mut tensors = Vec::with_capacity(tensors_arr.len());
        for t_val in tensors_arr {
            let t_obj = as_object(t_val, "tensor entry")?;
            let name = req_str(t_obj, "name")?;
            let shape_arr = as_array(req_field(t_obj, "shape")?, "tensor shape")?;
            let mut shape = Vec::with_capacity(shape_arr.len());
            for sv in shape_arr {
                shape.push(parse_json_usize(sv, "shape dim")?);
            }
            let offset_floats = req_usize(t_obj, "offset_floats")?;
            let len_floats = req_usize(t_obj, "len_floats")?;
            tensors.push(TensorMeta {
                name,
                shape,
                offset_floats,
                len_floats,
            });
        }

        let cal_arr = as_array(req_field(obj, "calibration")?, "calibration")?;
        let mut calibration = Vec::with_capacity(cal_arr.len());
        for c_val in cal_arr {
            let c_obj = as_object(c_val, "calibration entry")?;
            let scope_id = req_str(c_obj, "scope_id")?;
            let population_id = req_str(c_obj, "population_id")?;
            let causal_selected_step = req_u64(c_obj, "causal_selected_step")?;
            let causal_issued_step = req_u64(c_obj, "causal_issued_step")?;
            let causal_revealed_step = req_u64(c_obj, "causal_revealed_step")?;
            let proper_brier = opt_q(req_field(c_obj, "proper_brier")?)?;
            let escrow_e_value = opt_q(req_field(c_obj, "escrow_e_value")?)?;
            let kl_certificate = match req_field(c_obj, "kl_certificate")? {
                JsonValue::Null => None,
                JsonValue::Object(kl_obj) => {
                    let outcomes_arr = as_array(req_field(kl_obj, "outcomes")?, "outcomes")?;
                    let mut outcomes = Vec::with_capacity(outcomes_arr.len());
                    for ov in outcomes_arr {
                        match ov {
                            JsonValue::Bool(b) => outcomes.push(*b),
                            JsonValue::Null
                            | JsonValue::Number(_)
                            | JsonValue::String(_)
                            | JsonValue::Array(_)
                            | JsonValue::Object(_) => {
                                return Err(LatentError::BundleIntegrity {
                                    detail: "kl_certificate.outcomes must contain booleans"
                                        .to_owned(),
                                });
                            }
                        }
                    }
                    let probs_arr =
                        as_array(req_field(kl_obj, "pred_yes_probs")?, "pred_yes_probs")?;
                    let mut pred_yes_probs = Vec::with_capacity(probs_arr.len());
                    for pv in probs_arr {
                        pred_yes_probs.push(parse_q_value(pv, "pred_yes_prob")?);
                    }
                    let cand_yes_prob = req_q(kl_obj, "cand_yes_prob")?;
                    let regret_r = req_q(kl_obj, "log_regret_bound_r")?;
                    let alpha = req_q(kl_obj, "survival_alpha")?;
                    let rho = req_q(kl_obj, "kl_radius_upper_rho")?;
                    let kl_scope = req_str(kl_obj, "scope_id")?;
                    let kl_pop = req_str(kl_obj, "population_id")?;
                    let cert = LikelihoodKlBallCertificate::verified_from_observations(
                        &outcomes,
                        &pred_yes_probs,
                        cand_yes_prob,
                        regret_r,
                        alpha,
                        rho,
                        kl_scope,
                        kl_pop,
                    )?;
                    Some(cert)
                }
                JsonValue::Bool(_)
                | JsonValue::Number(_)
                | JsonValue::String(_)
                | JsonValue::Array(_) => {
                    return Err(LatentError::BundleIntegrity {
                        detail: "kl_certificate must be object or null".to_owned(),
                    });
                }
            };
            let realized_net_cash_usd = opt_q(req_field(c_obj, "realized_net_cash_usd")?)?;
            calibration.push(ScopedCalibrationSummary {
                scope_id,
                population_id,
                causal_selected_step,
                causal_issued_step,
                causal_revealed_step,
                proper_brier,
                escrow_e_value,
                kl_certificate,
                realized_net_cash_usd,
            });
        }

        let claimed_digest = match obj.get("bundle_digest") {
            Some(JsonValue::String(s)) => Some(parse_hex_digest(s)?),
            Some(JsonValue::Null) | None => None,
            Some(
                JsonValue::Bool(_)
                | JsonValue::Number(_)
                | JsonValue::Array(_)
                | JsonValue::Object(_),
            ) => {
                return Err(LatentError::BundleIntegrity {
                    detail: "bundle_digest must be hex string or null".to_owned(),
                });
            }
        };

        let manifest = WeightBundleManifest {
            architecture_version,
            model_id,
            spec,
            evaluator_version_digest,
            parent_bundle_digest,
            information_term,
            permitted_training_digest,
            weights_sha256,
            tensors,
            calibration,
        };
        let bundle = Self::from_parts(manifest, weights)?;
        if let Some(expected) = claimed_digest {
            if bundle.bundle_digest != expected {
                return Err(LatentError::DigestMismatch {
                    expected,
                    actual: bundle.bundle_digest,
                });
            }
        }
        Ok(bundle)
    }

    pub fn manifest(&self) -> &WeightBundleManifest {
        &self.manifest
    }

    pub fn bundle_digest(&self) -> Digest {
        self.bundle_digest
    }

    pub fn spec(&self) -> ArchSpec {
        self.manifest.spec
    }

    pub fn information_term(&self) -> &InformationTerm {
        &self.manifest.information_term
    }

    pub fn tensor(&self, name: &str) -> Result<&[f32], LatentError> {
        let Some(&(offset, len)) = self.tensor_index.get(name) else {
            return Err(LatentError::TensorShape {
                detail: format!("missing required tensor `{name}`"),
            });
        };
        Ok(&self.weights[offset..offset + len])
    }

    pub fn to_json_and_bytes(&self) -> (Vec<u8>, Vec<u8>) {
        let m = &self.manifest;
        let mut s = String::new();
        s.push_str("{\n");
        s.push_str(&format!(
            "  \"architecture_version\": \"{}\",\n",
            escape_json(&m.architecture_version)
        ));
        s.push_str(&format!(
            "  \"model_id\": \"{}\",\n",
            escape_json(&m.model_id)
        ));
        s.push_str(&format!(
            "  \"bundle_digest\": \"{}\",\n",
            digest_hex(self.bundle_digest)
        ));
        s.push_str(&format!(
            "  \"spec\": {{\"d_sem\": {}, \"d_z\": {}, \"d_g\": {}, \"d_h\": {}, \"d_act\": {}, \"d_exog\": {}, \"num_heads\": {}, \"num_inducing\": {}, \"max_hypotheses\": {}}},\n",
            m.spec.d_sem,
            m.spec.d_z,
            m.spec.d_g,
            m.spec.d_h,
            m.spec.d_act,
            m.spec.d_exog,
            m.spec.num_heads,
            m.spec.num_inducing,
            m.spec.max_hypotheses
        ));
        s.push_str(&format!(
            "  \"evaluator_version_digest\": \"{}\",\n",
            digest_hex(m.evaluator_version_digest)
        ));
        match m.parent_bundle_digest {
            Some(p) => s.push_str(&format!(
                "  \"parent_bundle_digest\": \"{}\",\n",
                digest_hex(p)
            )),
            None => s.push_str("  \"parent_bundle_digest\": null,\n"),
        }
        match &m.information_term {
            InformationTerm::Unrestricted => {
                s.push_str("  \"information_term\": {\"kind\": \"unrestricted\"},\n");
            }
            InformationTerm::Restricted {
                term_id,
                party,
                purpose,
                source_authority_ref,
            } => {
                s.push_str(&format!(
                    "  \"information_term\": {{\"kind\": \"restricted\", \"term_id\": \"{}\", \"party\": \"{}\", \"purpose\": \"{}\", \"source_authority_ref\": \"{}\"}},\n",
                    escape_json(term_id),
                    escape_json(party),
                    escape_json(purpose),
                    escape_json(source_authority_ref)
                ));
            }
        }
        s.push_str(&format!(
            "  \"permitted_training_digest\": \"{}\",\n",
            digest_hex(m.permitted_training_digest)
        ));
        s.push_str(&format!(
            "  \"weights_sha256\": \"{}\",\n",
            digest_hex(m.weights_sha256)
        ));
        s.push_str("  \"tensors\": [\n");
        for (idx, t) in m.tensors.iter().enumerate() {
            let dims: Vec<String> = t.shape.iter().map(usize::to_string).collect();
            let comma = if idx + 1 < m.tensors.len() { "," } else { "" };
            s.push_str(&format!(
                "    {{\"name\": \"{}\", \"shape\": [{}], \"offset_floats\": {}, \"len_floats\": {}}}{comma}\n",
                escape_json(&t.name),
                dims.join(", "),
                t.offset_floats,
                t.len_floats
            ));
        }
        s.push_str("  ],\n");
        s.push_str("  \"calibration\": [\n");
        for (idx, c) in m.calibration.iter().enumerate() {
            let comma = if idx + 1 < m.calibration.len() {
                ","
            } else {
                ""
            };
            let kl_json = match &c.kl_certificate {
                Some(kl) => format!(
                    "{{\"sample_count_t\": {}, \"min_observed_likelihood\": \"{}\", \"log_regret_bound_r\": \"{}\", \"survival_alpha\": \"{}\", \"kl_radius_upper_rho\": \"{}\", \"scope_id\": \"{}\", \"population_id\": \"{}\"}}",
                    kl.sample_count_t(),
                    q_to_ratio_string(kl.min_observed_likelihood()),
                    q_to_ratio_string(kl.log_regret_bound_r()),
                    q_to_ratio_string(kl.survival_alpha()),
                    q_to_ratio_string(kl.kl_radius_upper_rho()),
                    escape_json(kl.scope_id()),
                    escape_json(kl.population_id())
                ),
                None => "null".to_owned(),
            };
            s.push_str(&format!(
                "    {{\"scope_id\": \"{}\", \"population_id\": \"{}\", \"causal_selected_step\": {}, \"causal_issued_step\": {}, \"causal_revealed_step\": {}, \"proper_brier\": {}, \"escrow_e_value\": {}, \"kl_certificate\": {kl_json}, \"realized_net_cash_usd\": {}}}{comma}\n",
                escape_json(&c.scope_id),
                escape_json(&c.population_id),
                c.causal_selected_step,
                c.causal_issued_step,
                c.causal_revealed_step,
                opt_q_json(c.proper_brier.as_ref()),
                opt_q_json(c.escrow_e_value.as_ref()),
                opt_q_json(c.realized_net_cash_usd.as_ref())
            ));
        }
        s.push_str("  ]\n");
        s.push_str("}\n");
        (s.into_bytes(), floats_to_le_bytes(&self.weights))
    }
}

fn floats_to_le_bytes(weights: &[f32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(weights.len() * 4);
    for &w in weights {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

pub fn digest_hex(d: Digest) -> String {
    let mut s = String::with_capacity(64);
    for b in d.0 {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

pub fn parse_hex_digest(hex: &str) -> Result<Digest, LatentError> {
    if hex.len() != 64 {
        return Err(LatentError::BundleIntegrity {
            detail: format!("hex digest length {} != 64", hex.len()),
        });
    }
    let bytes = hex.as_bytes();
    let mut out = [0u8; 32];
    for i in 0..32 {
        let hi = hex_nibble(bytes[2 * i])?;
        let lo = hex_nibble(bytes[2 * i + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Ok(Digest(out))
}

fn hex_nibble(b: u8) -> Result<u8, LatentError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        other => Err(LatentError::BundleIntegrity {
            detail: format!("invalid hex byte {other}"),
        }),
    }
}

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn opt_q_json(opt: Option<&Q>) -> String {
    match opt {
        Some(r) => format!("\"{}\"", q_to_ratio_string(r)),
        None => "null".to_owned(),
    }
}

/// A JSON object of the manifest: its keys, each with what it holds.
type JsonObject = serde_json::Map<String, JsonValue>;

fn as_object<'a>(v: &'a JsonValue, label: &str) -> Result<&'a JsonObject, LatentError> {
    match v {
        JsonValue::Object(m) => Ok(m),
        JsonValue::Null
        | JsonValue::Bool(_)
        | JsonValue::Number(_)
        | JsonValue::String(_)
        | JsonValue::Array(_) => Err(LatentError::BundleIntegrity {
            detail: format!("expected JSON object for {label}"),
        }),
    }
}

fn as_array<'a>(v: &'a JsonValue, label: &str) -> Result<&'a [JsonValue], LatentError> {
    match v {
        JsonValue::Array(a) => Ok(a.as_slice()),
        JsonValue::Null
        | JsonValue::Bool(_)
        | JsonValue::Number(_)
        | JsonValue::String(_)
        | JsonValue::Object(_) => Err(LatentError::BundleIntegrity {
            detail: format!("expected JSON array for {label}"),
        }),
    }
}

fn req_field<'a>(obj: &'a JsonObject, key: &str) -> Result<&'a JsonValue, LatentError> {
    obj.get(key).ok_or_else(|| LatentError::BundleIntegrity {
        detail: format!("missing required field `{key}`"),
    })
}

fn req_str(obj: &JsonObject, key: &str) -> Result<String, LatentError> {
    match req_field(obj, key)? {
        JsonValue::String(s) => Ok(s.clone()),
        JsonValue::Null
        | JsonValue::Bool(_)
        | JsonValue::Number(_)
        | JsonValue::Array(_)
        | JsonValue::Object(_) => Err(LatentError::BundleIntegrity {
            detail: format!("expected JSON string for `{key}`"),
        }),
    }
}

fn parse_json_u64(v: &JsonValue, label: &str) -> Result<u64, LatentError> {
    match v {
        JsonValue::Number(n) => n.as_u64().ok_or_else(|| LatentError::BundleIntegrity {
            detail: format!("invalid u64 `{n}` for {label}"),
        }),
        JsonValue::Null
        | JsonValue::Bool(_)
        | JsonValue::String(_)
        | JsonValue::Array(_)
        | JsonValue::Object(_) => Err(LatentError::BundleIntegrity {
            detail: format!("expected JSON integer for {label}"),
        }),
    }
}

fn parse_json_usize(v: &JsonValue, label: &str) -> Result<usize, LatentError> {
    let raw = parse_json_u64(v, label)?;
    usize::try_from(raw).map_err(|_| LatentError::BundleIntegrity {
        detail: format!("integer {raw} overflows usize for {label}"),
    })
}

fn req_u64(obj: &JsonObject, key: &str) -> Result<u64, LatentError> {
    parse_json_u64(req_field(obj, key)?, key)
}

fn req_usize(obj: &JsonObject, key: &str) -> Result<usize, LatentError> {
    parse_json_usize(req_field(obj, key)?, key)
}

fn req_q(obj: &JsonObject, key: &str) -> Result<Q, LatentError> {
    parse_q_ratio(&req_str(obj, key)?).map_err(LatentError::from)
}

fn parse_q_value(v: &JsonValue, label: &str) -> Result<Q, LatentError> {
    match v {
        JsonValue::String(s) => parse_q_ratio(s).map_err(LatentError::from),
        JsonValue::Null
        | JsonValue::Bool(_)
        | JsonValue::Number(_)
        | JsonValue::Array(_)
        | JsonValue::Object(_) => Err(LatentError::BundleIntegrity {
            detail: format!("expected rational string for {label}"),
        }),
    }
}

fn opt_q(v: &JsonValue) -> Result<Option<Q>, LatentError> {
    match v {
        JsonValue::Null => Ok(None),
        JsonValue::String(s) => Ok(Some(parse_q_ratio(s).map_err(LatentError::from)?)),
        JsonValue::Bool(_) | JsonValue::Number(_) | JsonValue::Array(_) | JsonValue::Object(_) => {
            Err(LatentError::BundleIntegrity {
                detail: "expected rational string or null".to_owned(),
            })
        }
    }
}
