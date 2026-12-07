//! Gate Step 10 verifier measuring ALL FIVE realization equations of
//! `lean/SemArb/Realization/Latent.lean` over explicit [`MeasuredScope`]s:
//!
//! 1. **Eq. 1 (`Eq1_MeasuredEquivariance`):** `distZ(step(assimilate(pv), r), assimilate(pv + r)) <= tol_equiv`
//! 2. **Eq. 2 (`Eq2_MeasuredFaithfulness`):** scores **raw learned prediction BEFORE exact override**
//!    against independent answers/determinations (`max_raw_error <= tol_faith`)
//! 3. **Eq. 3 (`Eq3_FundedBisimulation` — TWO-SIDED!):**
//!    - Sufficiency (`distZ <= delta_same => |V1 - V2| <= tol_val`),
//!    - **Consequential separation (`|V1 - V2| > margin_val => distZ >= margin_z > 0`)** — rejects constant encoders!
//!    - **Gauge collapse (`gauge_equiv => distZ <= tol_gauge`)** — rejects vacuous raw-tape copies!
//! 4. **Eq. 4 (`Eq4_CorpusSetAndStreamFilter`):** bit-exact permutation invariance of `CorpusState`
//!    AND non-trivial minute-one initialization (`init_subject_from_meaning` before first print)
//! 5. **Eq. 5 (`Eq5_AddressableBytesAndForkRead`):** collision-checked finite admitted byte recovery
//!    AND non-disturbing read identity + permitted-factoring bit-identity.

use dataset::rat::ExactRat;

use crate::state::LatentState;
use crate::LatentError;

/// Explicit tolerances & margins for Gate Step 10 (`Latent.lean` §5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GateStep10Thresholds {
    pub scope_name: String,
    pub tol_equiv: ExactRat,
    pub tol_faith: ExactRat,
    pub delta_same: ExactRat,
    pub tol_val: ExactRat,
    pub margin_val: ExactRat,
    pub margin_z: ExactRat,
    pub tol_gauge: ExactRat,
}

/// One labeled continuation-value probe for `Eq3_FundedBisimulation`.
#[derive(Debug, Clone)]
pub struct BisimulationProbe<'a> {
    pub label: String,
    pub state: &'a LatentState,
    pub continuation_value: ExactRat,
}

/// Explicit gauge-equivalent state pair (e.g. re-encoded tape, permuted corpus, or barred-RFQ
/// padded tape) that MUST collapse to `distZ <= tol_gauge`!
#[derive(Debug, Clone)]
pub struct GaugePair<'a> {
    pub label: String,
    pub state_a: &'a LatentState,
    pub state_b: &'a LatentState,
}

/// Complete measured Gate Step 10 report with positive MECE pass/fail per equation (never hiding a
/// single failing sub-condition!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GateStep10Report {
    pub scope_name: String,
    pub eq1_max_equiv_dist: ExactRat,
    pub eq1_passed: bool,
    pub eq2_max_raw_error: ExactRat,
    pub eq2_passed: bool,
    pub eq3_sufficiency_passed: bool,
    pub eq3_consequential_separation_passed: bool,
    pub eq3_min_separated_z_dist: Option<ExactRat>,
    pub eq3_gauge_collapse_passed: bool,
    pub eq3_max_gauge_z_dist: ExactRat,
    pub eq4_corpus_perm_invariant: bool,
    pub eq4_minute_one_init_nonzero: bool,
    pub eq5_bytes_recoverable: bool,
    pub eq5_read_non_disturbing: bool,
    pub all_passed: bool,
    pub failures: Vec<String>,
}

/// Evaluate Gate Step 10 over measured Eq. 1–5 evidence and two-sided `Eq3_FundedBisimulation`
/// probes (directly enforcing `constant_encoder_fails_consequential_separation` and
/// `raw_tape_copy_fails_gauge_collapse`!).
#[allow(clippy::too_many_arguments)]
pub fn evaluate_gate_step_10(
    thresholds: &GateStep10Thresholds,
    equiv_pairs: &[(&LatentState, &LatentState)],
    raw_learned_errors: &[ExactRat],
    bisim_probes: &[BisimulationProbe<'_>],
    gauge_pairs: &[GaugePair<'_>],
    eq4_corpus_perm_invariant: bool,
    eq4_minute_one_init_nonzero: bool,
    eq5_bytes_recoverable: bool,
    eq5_read_non_disturbing: bool,
) -> Result<GateStep10Report, LatentError> {
    if thresholds.margin_z <= ExactRat::ZERO {
        return Err(LatentError::QueryError {
            detail: format!(
                "Eq3_FundedBisimulation requires margin_z > 0, got {}",
                thresholds.margin_z
            ),
        });
    }
    let mut failures = Vec::new();
    // Sierra 4170bd1 §5: Gate Step 10 MUST NOT pass vacuously on empty evidence lists!
    if equiv_pairs.is_empty() {
        failures.push("Eq1 vacuous: equiv_pairs must be non-empty".to_owned());
    }
    if raw_learned_errors.is_empty() {
        failures.push("Eq2 vacuous: raw_learned_errors must be non-empty".to_owned());
    }
    if bisim_probes.len() < 2 {
        failures.push("Eq3 vacuous: bisim_probes requires at least 2 states".to_owned());
    }
    if gauge_pairs.is_empty() {
        failures.push("Eq3 vacuous: gauge_pairs must be non-empty".to_owned());
    }

    // Eq. 1: Measured update equivariance.
    let mut eq1_max = ExactRat::ZERO;
    for (stepped, assimilated) in equiv_pairs {
        let d = stepped.state_distance(assimilated)?;
        if d > eq1_max {
            eq1_max = d;
        }
    }
    let eq1_passed = !equiv_pairs.is_empty() && eq1_max <= thresholds.tol_equiv;
    if !equiv_pairs.is_empty() && !eq1_passed {
        failures.push(format!(
            "Eq1 failed: max_equiv_dist {} > tol_equiv {}",
            eq1_max, thresholds.tol_equiv
        ));
    }

    // Eq. 2: Raw learned prediction faithfulness BEFORE exact override.
    let mut eq2_max = ExactRat::ZERO;
    for &err in raw_learned_errors {
        let abs_err = if err < ExactRat::ZERO {
            ExactRat::ZERO.checked_sub(err)?
        } else {
            err
        };
        if abs_err > eq2_max {
            eq2_max = abs_err;
        }
    }
    let eq2_passed = !raw_learned_errors.is_empty() && eq2_max <= thresholds.tol_faith;
    if !raw_learned_errors.is_empty() && !eq2_passed {
        failures.push(format!(
            "Eq2 failed: max_raw_error {} > tol_faith {}",
            eq2_max, thresholds.tol_faith
        ));
    }

    // Eq. 3a & 3b: Sufficiency AND Consequential Separation across all bisimulation probe pairs.
    let mut eq3_suff = bisim_probes.len() >= 2;
    let mut eq3_sep = bisim_probes.len() >= 2;
    let mut min_sep_dist: Option<ExactRat> = None;

    for i in 0..bisim_probes.len() {
        for j in (i + 1)..bisim_probes.len() {
            let p1 = &bisim_probes[i];
            let p2 = &bisim_probes[j];
            let dz = p1.state.state_distance(p2.state)?;
            let dv_raw = p1.continuation_value.checked_sub(p2.continuation_value)?;
            let dv = if dv_raw < ExactRat::ZERO {
                ExactRat::ZERO.checked_sub(dv_raw)?
            } else {
                dv_raw
            };
            if dz <= thresholds.delta_same && dv > thresholds.tol_val {
                eq3_suff = false;
                failures.push(format!(
                    "Eq3 sufficiency failed on ({}, {}): distZ={} <= {} but |dV|={} > {}",
                    p1.label, p2.label, dz, thresholds.delta_same, dv, thresholds.tol_val
                ));
            }
            if dv > thresholds.margin_val {
                min_sep_dist = match min_sep_dist {
                    None => Some(dz),
                    Some(cur) if dz < cur => Some(dz),
                    Some(cur) => Some(cur),
                };
                if dz < thresholds.margin_z {
                    eq3_sep = false;
                    failures.push(format!(
                        "Eq3 consequential separation failed on ({}, {}): |dV|={} > {} but distZ={} < margin_z={}",
                        p1.label, p2.label, dv, thresholds.margin_val, dz, thresholds.margin_z
                    ));
                }
            }
        }
    }

    // Require at least one separated pair (`dv > margin_val`) so vacuous equal-value probes fail Eq3b!
    if bisim_probes.len() >= 2 && min_sep_dist.is_none() {
        eq3_sep = false;
        failures.push(
            "Eq3 vacuous: no bisim_probes pair exceeded margin_val to witness separation"
                .to_owned(),
        );
    }

    // Eq. 3c: Gauge collapse (rules out vacuous raw-tape copies!).
    let mut eq3_gauge = !gauge_pairs.is_empty();
    let mut eq3_max_gauge = ExactRat::ZERO;
    for gp in gauge_pairs {
        let dz = gp.state_a.state_distance(gp.state_b)?;
        if dz > eq3_max_gauge {
            eq3_max_gauge = dz;
        }
        if dz > thresholds.tol_gauge {
            eq3_gauge = false;
            failures.push(format!(
                "Eq3 gauge collapse failed on `{}`: distZ={} > tol_gauge={}",
                gp.label, dz, thresholds.tol_gauge
            ));
        }
    }

    if !eq4_corpus_perm_invariant {
        failures.push("Eq4 failed: corpus_digest not permutation-invariant".to_owned());
    }
    if !eq4_minute_one_init_nonzero {
        failures
            .push("Eq4 failed: minute-one initSubjectFromMeaning produced zero state".to_owned());
    }
    if !eq5_bytes_recoverable {
        failures.push("Eq5 failed: admitted payload bytes not recoverable".to_owned());
    }
    if !eq5_read_non_disturbing {
        failures.push("Eq5 failed: read disturbed latent state".to_owned());
    }

    let all_passed = failures.is_empty();
    Ok(GateStep10Report {
        scope_name: thresholds.scope_name.clone(),
        eq1_max_equiv_dist: eq1_max,
        eq1_passed,
        eq2_max_raw_error: eq2_max,
        eq2_passed,
        eq3_sufficiency_passed: eq3_suff,
        eq3_consequential_separation_passed: eq3_sep,
        eq3_min_separated_z_dist: min_sep_dist,
        eq3_gauge_collapse_passed: eq3_gauge,
        eq3_max_gauge_z_dist: eq3_max_gauge,
        eq4_corpus_perm_invariant,
        eq4_minute_one_init_nonzero,
        eq5_bytes_recoverable,
        eq5_read_non_disturbing,
        all_passed,
        failures,
    })
}
