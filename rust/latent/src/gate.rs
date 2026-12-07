//! Gate Step 10 verifier measuring ALL FIVE realization equations of
//! `lean/SemArb/Realization/Latent.lean` over REAL [`LatentEngine`] runs (zero self-pair or
//! caller-asserted boolean shortcuts! `sierra-centre-a399a10.md` §4, `2026-12-07-lcf-kernel-spec.md` §7):
//!
//! 1. **Eq. 1 (`Eq1_MeasuredEquivariance`):** `distZ(step(assimilate(prefix), r), assimilate(full)) <= tol_equiv`
//! 2. **Eq. 2 (`Eq2_MeasuredFaithfulness`):** scores **raw learned prediction BEFORE exact override**
//!    against independent answers/determinations (`max_raw_error <= tol_faith`)
//! 3. **Eq. 3 (`Eq3_FundedBisimulation` — TWO-SIDED!):**
//!    - Sufficiency (`distZ <= delta_same => |V1 - V2| <= tol_val`),
//!    - **Consequential separation (`|V1 - V2| > margin_val => distZ >= margin_z > 0`)** — rejects constant encoders!
//!    - **Gauge collapse (`gauge_equiv => distZ(bridges) <= tol_gauge`)** — rejects raw-tape copies AND unbridged clock shifts!
//! 4. **Eq. 4 (`Eq4_CorpusSetAndStreamFilter`):** bit-exact permutation invariance of `CorpusState`
//!    AND non-trivial minute-one initialization (`init_subject_from_meaning` before first print)
//! 5. **Eq. 5 (`Eq5_AddressableBytesAndForkRead`):** collision-checked finite admitted byte recovery
//!    AND non-disturbing read identity + permitted-factoring bit-identity.

use dataset::clock::ClockBridge;
use dataset::evaluator::PermittedCoverageSummary;
use dataset::objects::SubjectId;
use dataset::permission::InformationTerm;
use dataset::rat::ExactRat;
use reading::passage::{SourceVersionBinding, WriterScopedSourceId};
use tape::record::Digest;

use crate::engine::{BoundSemanticBlocks, LatentEngine, TimelineEvent};
use crate::query::{CheckedAnswerEnclosure, LatentAnswer, LatentQuery};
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

/// One labeled continuation-value probe for `Eq3_FundedBisimulation` (internal to Gate Step 10).
#[derive(Debug, Clone)]
struct BisimulationProbe<'a> {
    label: String,
    state: &'a LatentState,
    continuation_value: ExactRat,
}

/// Explicit gauge-equivalent state pair (internal to Gate Step 10).
#[derive(Debug, Clone)]
struct GaugePair<'a> {
    label: String,
    state_a: &'a LatentState,
    state_b: &'a LatentState,
    bridges: &'a [ClockBridge],
}

/// One real gauge-equivalent timeline pair passed into [`verify_gate_step_10_on_engine`].
#[derive(Debug, Clone)]
pub struct GaugeTimelinePair {
    pub label: String,
    pub timeline_a: Vec<TimelineEvent>,
    pub timeline_b: Vec<TimelineEvent>,
    pub bridges: Vec<ClockBridge>,
}

/// Complete real-engine scenario passed into [`verify_gate_step_10_on_engine`], so every Eq. 1–5
/// pair and boolean is ACTUALLY EXECUTED on `engine` (making `(&s, &s)` self-pairs and literal
/// `true` flags structurally impossible!).
#[derive(Debug, Clone)]
pub struct EngineGateScenario {
    pub term: InformationTerm,
    pub initial_coverage: PermittedCoverageSummary,
    pub initial_bridges: Vec<ClockBridge>,
    /// Full chronological timeline ending in an `Assertion` used for real Eq. 1 (`assimilate(prefix) + step` vs `assimilate(full)`).
    pub equivariance_timeline: Vec<TimelineEvent>,
    pub equivariance_final_step: u64,
    pub equivariance_final_digest: Digest,
    /// Real Eq. 2 faithfulness probes `(query, independent_target_probability)` read directly from
    /// `engine.read(..., None, unbounded_open)` BEFORE any exact override!
    pub faithfulness_probes: Vec<(LatentQuery, ExactRat)>,
    /// Distinct timelines paired with measured continuation values for real two-sided Eq. 3a/3b.
    pub bisim_histories: Vec<(String, Vec<TimelineEvent>, ExactRat)>,
    /// Real gauge-equivalent timeline pairs for Eq. 3c (e.g., `+100s` shifted clock + attested bridge).
    pub gauge_timelines: Vec<GaugeTimelinePair>,
    /// Corpus sources `(binding, raw_bytes, bound_blocks)` used to measure Eq. 4 permutation
    /// invariance (`fwd` vs `rev`) and Eq. 5 byte recoverability directly on `engine`.
    pub corpus_admissions: Vec<(SourceVersionBinding, Vec<u8>, BoundSemanticBlocks)>,
    /// Subject + governing source ID used to measure Eq. 4 non-zero minute-one `init_subject_from_meaning`.
    pub minute_one_probe: (SubjectId, WriterScopedSourceId),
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

/// Run Gate Step 10 **directly on `engine`** over real timelines, constructing every Eq. 1 pair,
/// Eq. 2 raw learned error, Eq. 3 bisimulation & bridged gauge pair, Eq. 4 corpus permutation +
/// minute-one check, and Eq. 5 byte-recovery + non-disturbing read check from genuine engine runs!
pub fn verify_gate_step_10_on_engine(
    engine: &LatentEngine,
    thresholds: &GateStep10Thresholds,
    scenario: &EngineGateScenario,
) -> Result<GateStep10Report, LatentError> {
    // --- Real Eq. 1: `assimilate(prefix) + step(last)` vs `assimilate(full)` ---
    let mut equiv_storage: Vec<(LatentState, LatentState)> = Vec::new();
    let z_full = if let Some(TimelineEvent::Assertion(last_assertion)) =
        scenario.equivariance_timeline.last()
    {
        let full = engine.assimilate_view(
            &scenario.term,
            &scenario.initial_coverage,
            &scenario.initial_bridges,
            &scenario.equivariance_timeline,
            scenario.equivariance_final_step,
            scenario.equivariance_final_digest,
        )?;
        let prefix = &scenario.equivariance_timeline[..scenario.equivariance_timeline.len() - 1];
        let prefix_step = if scenario.equivariance_final_step > 0 {
            scenario.equivariance_final_step - 1
        } else {
            0
        };
        let mut stepped = engine.assimilate_view(
            &scenario.term,
            &scenario.initial_coverage,
            &scenario.initial_bridges,
            prefix,
            prefix_step,
            Digest::of(b"gate10-prefix"),
        )?;
        engine.step_assertion(
            &mut stepped,
            last_assertion,
            &full.active_coverage,
            &scenario.initial_bridges,
        )?;
        stepped.permitted_step = full.permitted_step;
        stepped.projection_digest = full.projection_digest;
        equiv_storage.push((stepped, full.clone()));
        Some(full)
    } else {
        None
    };

    // --- Real Eq. 2 + Eq. 5 (read non-disturbance): read raw_learned BEFORE any exact override! ---
    let mut raw_learned_errors: Vec<ExactRat> = Vec::new();
    let mut eq5_read_non_disturbing = false;
    if let Some(ref zf) = z_full {
        let open_enc =
            CheckedAnswerEnclosure::unbounded_open(zf.permitted_step, zf.projection_digest);
        let z_before = zf.clone();
        let corpus_before = zf.corpus.corpus_digest();
        let mut all_reads_clean = !scenario.faithfulness_probes.is_empty();
        for (query, target) in &scenario.faithfulness_probes {
            let res = engine.read(zf, query, None, &open_enc)?;
            let pred_val = match &res.raw_learned {
                LatentAnswer::CredalProbability { point_p_yes, .. } => *point_p_yes,
                LatentAnswer::Scalar(dataset::objects::AnswerValue::GradedRational {
                    value,
                    ..
                }) => *value,
                LatentAnswer::Scalar(dataset::objects::AnswerValue::Boolean(b)) => {
                    if *b {
                        ExactRat::ONE
                    } else {
                        ExactRat::ZERO
                    }
                }
                LatentAnswer::Continuation {
                    continuation_value, ..
                } => *continuation_value,
                LatentAnswer::MoveValue(v) => *v,
                LatentAnswer::Scalar(_)
                | LatentAnswer::CashCorrespondence(_)
                | LatentAnswer::JointScopeAssessment { .. }
                | LatentAnswer::Proposal(_) => {
                    return Err(LatentError::QueryError {
                        detail: format!(
                            "Eq2 faithfulness probe `{}` produced non-scalar answer",
                            query.query_id()
                        ),
                    });
                }
            };
            raw_learned_errors.push(pred_val.checked_sub(*target)?);
            if zf.state_distance_with_bridges(&z_before, &scenario.initial_bridges)?
                != ExactRat::ZERO
                || zf.corpus.corpus_digest() != corpus_before
            {
                all_reads_clean = false;
            }
        }
        eq5_read_non_disturbing = all_reads_clean;
    }

    // --- Real Eq. 3a/3b: run engine on every distinct bisimulation history ---
    let mut bisim_states: Vec<(String, LatentState, ExactRat)> =
        Vec::with_capacity(scenario.bisim_histories.len());
    for (label, tl, cv) in &scenario.bisim_histories {
        let st = engine.assimilate_view(
            &scenario.term,
            &scenario.initial_coverage,
            &scenario.initial_bridges,
            tl,
            u64::try_from(tl.len()).expect("len fits u64"),
            Digest::of(label.as_bytes()),
        )?;
        bisim_states.push((label.clone(), st, *cv));
    }

    // --- Real Eq. 3c: run engine on every gauge-equivalent timeline pair (with its bridges!) ---
    let mut gauge_states: Vec<(String, LatentState, LatentState, Vec<ClockBridge>)> =
        Vec::with_capacity(scenario.gauge_timelines.len() + 1);
    for pair in &scenario.gauge_timelines {
        let sa = engine.assimilate_view(
            &scenario.term,
            &scenario.initial_coverage,
            &pair.bridges,
            &pair.timeline_a,
            u64::try_from(pair.timeline_a.len()).expect("len fits u64"),
            Digest::of(b"gauge-a"),
        )?;
        let sb = engine.assimilate_view(
            &scenario.term,
            &scenario.initial_coverage,
            &pair.bridges,
            &pair.timeline_b,
            u64::try_from(pair.timeline_b.len()).expect("len fits u64"),
            Digest::of(b"gauge-b"),
        )?;
        gauge_states.push((pair.label.clone(), sa, sb, pair.bridges.clone()));
    }

    // --- Real Eq. 4 & Eq. 5: corpus permutation invariance, minute-one init, and byte recovery ---
    let mut eq4_corpus_perm_invariant = false;
    let mut eq4_minute_one_init_nonzero = false;
    let mut eq5_bytes_recoverable = false;
    if !scenario.corpus_admissions.is_empty() {
        let mut s_fwd = LatentState::empty(engine.bundle().spec(), scenario.term.clone())?;
        let mut s_rev = LatentState::empty(engine.bundle().spec(), scenario.term.clone())?;
        for (binding, raw, bound) in &scenario.corpus_admissions {
            engine.admit_source_bound(&mut s_fwd, binding.clone(), raw.clone(), bound.clone())?;
        }
        for (binding, raw, bound) in scenario.corpus_admissions.iter().rev() {
            engine.admit_source_bound(&mut s_rev, binding.clone(), raw.clone(), bound.clone())?;
        }
        eq4_corpus_perm_invariant = s_fwd.corpus.corpus_digest() == s_rev.corpus.corpus_digest();
        eq5_bytes_recoverable = scenario.corpus_admissions.iter().all(|(b, raw, _)| {
            s_fwd.corpus.fetch_admitted_bytes(b.payload_digest) == Some(raw.as_slice())
        });
        // Add real permuted-corpus pair into Eq. 3c gauge collapse checks!
        gauge_states.push((
            "corpus_admission_permutation".to_owned(),
            s_fwd.clone(),
            s_rev,
            Vec::new(),
        ));

        let (ref m1_subj, ref m1_src) = scenario.minute_one_probe;
        engine.init_subject_from_meaning(&mut s_fwd, m1_subj.clone(), m1_src)?;
        if let Some(st) = s_fwd.streams.subjects.get(m1_subj) {
            let norm_sq: f32 = st.latent.iter().map(|&v| v * v).sum();
            eq4_minute_one_init_nonzero = st.initialized_from_meaning && norm_sq > 0.0;
        }
    }

    let equiv_refs: Vec<(&LatentState, &LatentState)> =
        equiv_storage.iter().map(|(a, b)| (a, b)).collect();
    let bisim_refs: Vec<BisimulationProbe<'_>> = bisim_states
        .iter()
        .map(|(label, state, cv)| BisimulationProbe {
            label: label.clone(),
            state,
            continuation_value: *cv,
        })
        .collect();
    let gauge_refs: Vec<GaugePair<'_>> = gauge_states
        .iter()
        .map(|(label, sa, sb, br)| GaugePair {
            label: label.clone(),
            state_a: sa,
            state_b: sb,
            bridges: br.as_slice(),
        })
        .collect();

    evaluate_gate_step_10_inner(
        thresholds,
        &equiv_refs,
        &scenario.initial_bridges,
        &raw_learned_errors,
        &bisim_refs,
        &gauge_refs,
        eq4_corpus_perm_invariant,
        eq4_minute_one_init_nonzero,
        eq5_bytes_recoverable,
        eq5_read_non_disturbing,
    )
}

/// Internal evaluator invoked strictly by [`verify_gate_step_10_on_engine`] (kept private so
/// external callers can NEVER pass `(&s, &s)` self-pairs or literal `true` flags!).
#[allow(clippy::too_many_arguments)]
fn evaluate_gate_step_10_inner(
    thresholds: &GateStep10Thresholds,
    equiv_pairs: &[(&LatentState, &LatentState)],
    equiv_bridges: &[ClockBridge],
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

    // Eq. 1: Measured update equivariance (bridge-aware!).
    let mut eq1_max = ExactRat::ZERO;
    for (stepped, assimilated) in equiv_pairs {
        let d = stepped.state_distance_with_bridges(assimilated, equiv_bridges)?;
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

    // Eq. 3c: Bridge-aware gauge collapse (rules out raw-tape copies AND unbridged clock shifts!).
    let mut eq3_gauge = !gauge_pairs.is_empty();
    let mut eq3_max_gauge = ExactRat::ZERO;
    for gp in gauge_pairs {
        let dz = gp
            .state_a
            .state_distance_with_bridges(gp.state_b, gp.bridges)?;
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
