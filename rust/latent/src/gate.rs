//! Gate Step 10 verifier measuring ALL FIVE realization equations of
//! `lean/SemArb/Realization/Latent.lean` over REAL [`LatentEngine`] runs on opaque [`EntityKey`]
//! identities and arbitrary-precision `exact::num::Q`!

use std::fmt;

use dataset::clock::ClockBridge;
use dataset::evaluator::PermittedCoverageSummary;
use dataset::num_util::{q_gt, q_le, q_lt, q_to_ratio_string};
use dataset::objects::{AnswerValue, EntityKey};
use dataset::permission::InformationTerm;
use exact::num::Q;
use reading::passage::{SourceVersionBinding, WriterScopedSourceId};
use tape::record::Digest;

use crate::engine::{BoundSemanticBlocks, LatentEngine, TimelineEvent};
use crate::query::{CheckedAnswerEnclosure, LatentAnswer, LatentQuery};
use crate::state::LatentState;
use crate::LatentError;

/// Explicit tolerances & margins for Gate Step 10 (`Latent.lean` §5) in arbitrary-precision `Q`.
#[derive(Clone, PartialEq, Eq)]
pub struct GateStep10Thresholds {
    pub scope_name: String,
    pub tol_equiv: Q,
    pub tol_faith: Q,
    pub delta_same: Q,
    pub tol_val: Q,
    pub margin_val: Q,
    pub margin_z: Q,
    pub tol_gauge: Q,
}

impl fmt::Debug for GateStep10Thresholds {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GateStep10Thresholds")
            .field("scope_name", &self.scope_name)
            .field("tol_equiv", &q_to_ratio_string(&self.tol_equiv))
            .field("tol_faith", &q_to_ratio_string(&self.tol_faith))
            .field("margin_z", &q_to_ratio_string(&self.margin_z))
            .finish()
    }
}

#[derive(Clone)]
struct BisimulationProbe<'a> {
    label: String,
    state: &'a LatentState,
    continuation_value: Q,
}

#[derive(Clone)]
struct GaugePair<'a> {
    label: String,
    state_a: &'a LatentState,
    state_b: &'a LatentState,
    bridges: &'a [ClockBridge],
}

#[derive(Debug, Clone)]
pub struct GaugeTimelinePair {
    pub label: String,
    pub timeline_a: Vec<TimelineEvent>,
    pub timeline_b: Vec<TimelineEvent>,
    pub bridges: Vec<ClockBridge>,
}

#[derive(Clone)]
pub struct EngineGateScenario {
    pub term: InformationTerm,
    pub initial_coverage: PermittedCoverageSummary,
    pub initial_bridges: Vec<ClockBridge>,
    pub equivariance_timeline: Vec<TimelineEvent>,
    pub equivariance_final_step: u64,
    pub equivariance_final_digest: Digest,
    pub faithfulness_probes: Vec<(LatentQuery, Q)>,
    pub bisim_histories: Vec<(String, Vec<TimelineEvent>, Q)>,
    pub gauge_timelines: Vec<GaugeTimelinePair>,
    pub corpus_admissions: Vec<(SourceVersionBinding, Vec<u8>, BoundSemanticBlocks)>,
    pub minute_one_probe: (EntityKey, WriterScopedSourceId),
}

#[derive(Clone, PartialEq, Eq)]
pub struct GateStep10Report {
    pub scope_name: String,
    pub eq1_max_equiv_dist: Q,
    pub eq1_passed: bool,
    pub eq2_max_raw_error: Q,
    pub eq2_passed: bool,
    pub eq3_sufficiency_passed: bool,
    pub eq3_consequential_separation_passed: bool,
    pub eq3_min_separated_z_dist: Option<Q>,
    pub eq3_gauge_collapse_passed: bool,
    pub eq3_max_gauge_z_dist: Q,
    pub eq4_corpus_perm_invariant: bool,
    pub eq4_minute_one_init_nonzero: bool,
    pub eq5_bytes_recoverable: bool,
    pub eq5_read_non_disturbing: bool,
    pub all_passed: bool,
    pub failures: Vec<String>,
}

impl fmt::Debug for GateStep10Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GateStep10Report")
            .field("scope_name", &self.scope_name)
            .field("eq1_passed", &self.eq1_passed)
            .field("eq2_passed", &self.eq2_passed)
            .field("eq3_sufficiency_passed", &self.eq3_sufficiency_passed)
            .field(
                "eq3_consequential_separation_passed",
                &self.eq3_consequential_separation_passed,
            )
            .field("eq3_gauge_collapse_passed", &self.eq3_gauge_collapse_passed)
            .field("all_passed", &self.all_passed)
            .field("failures", &self.failures)
            .finish()
    }
}

pub fn verify_gate_step_10_on_engine(
    engine: &LatentEngine,
    thresholds: &GateStep10Thresholds,
    scenario: &EngineGateScenario,
) -> Result<GateStep10Report, LatentError> {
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

    let mut raw_learned_errors: Vec<Q> = Vec::new();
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
                LatentAnswer::CredalProbability { point_p_yes, .. } => point_p_yes.clone(),
                LatentAnswer::Scalar(AnswerValue::GradedRational { value, .. }) => value.clone(),
                LatentAnswer::Scalar(AnswerValue::Boolean(b)) => {
                    if *b {
                        Q::one()
                    } else {
                        Q::zero()
                    }
                }
                LatentAnswer::Continuation {
                    continuation_value, ..
                } => continuation_value.clone(),
                LatentAnswer::MoveValue(v) => v.clone(),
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
            raw_learned_errors.push(pred_val.sub(target));
            if zf.state_distance_with_bridges(&z_before, &scenario.initial_bridges)? != Q::zero()
                || zf.corpus.corpus_digest() != corpus_before
            {
                all_reads_clean = false;
            }
        }
        eq5_read_non_disturbing = all_reads_clean;
    }

    let mut bisim_states: Vec<(String, LatentState, Q)> =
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
        bisim_states.push((label.clone(), st, cv.clone()));
    }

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
            continuation_value: cv.clone(),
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

#[allow(clippy::too_many_arguments)]
fn evaluate_gate_step_10_inner(
    thresholds: &GateStep10Thresholds,
    equiv_pairs: &[(&LatentState, &LatentState)],
    equiv_bridges: &[ClockBridge],
    raw_learned_errors: &[Q],
    bisim_probes: &[BisimulationProbe<'_>],
    gauge_pairs: &[GaugePair<'_>],
    eq4_corpus_perm_invariant: bool,
    eq4_minute_one_init_nonzero: bool,
    eq5_bytes_recoverable: bool,
    eq5_read_non_disturbing: bool,
) -> Result<GateStep10Report, LatentError> {
    if !thresholds.margin_z.is_positive() {
        return Err(LatentError::QueryError {
            detail: format!(
                "Eq3_FundedBisimulation requires margin_z > 0, got {}",
                q_to_ratio_string(&thresholds.margin_z)
            ),
        });
    }
    let mut failures = Vec::new();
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

    let mut eq1_max = Q::zero();
    for (stepped, assimilated) in equiv_pairs {
        let d = stepped.state_distance_with_bridges(assimilated, equiv_bridges)?;
        if q_gt(&d, &eq1_max) {
            eq1_max = d;
        }
    }
    let eq1_passed = !equiv_pairs.is_empty() && q_le(&eq1_max, &thresholds.tol_equiv);
    if !equiv_pairs.is_empty() && !eq1_passed {
        failures.push(format!(
            "Eq1 failed: max_equiv_dist {} > tol_equiv {}",
            q_to_ratio_string(&eq1_max),
            q_to_ratio_string(&thresholds.tol_equiv)
        ));
    }

    let mut eq2_max = Q::zero();
    for err in raw_learned_errors {
        let abs_err = if err.is_negative() {
            err.neg()
        } else {
            err.clone()
        };
        if q_gt(&abs_err, &eq2_max) {
            eq2_max = abs_err;
        }
    }
    let eq2_passed = !raw_learned_errors.is_empty() && q_le(&eq2_max, &thresholds.tol_faith);
    if !raw_learned_errors.is_empty() && !eq2_passed {
        failures.push(format!(
            "Eq2 failed: max_raw_error {} > tol_faith {}",
            q_to_ratio_string(&eq2_max),
            q_to_ratio_string(&thresholds.tol_faith)
        ));
    }

    let mut eq3_suff = bisim_probes.len() >= 2;
    let mut eq3_sep = bisim_probes.len() >= 2;
    let mut min_sep_dist: Option<Q> = None;

    for i in 0..bisim_probes.len() {
        for j in (i + 1)..bisim_probes.len() {
            let p1 = &bisim_probes[i];
            let p2 = &bisim_probes[j];
            let dz = p1.state.state_distance(p2.state)?;
            let dv_raw = p1.continuation_value.sub(&p2.continuation_value);
            let dv = if dv_raw.is_negative() {
                dv_raw.neg()
            } else {
                dv_raw
            };
            if q_le(&dz, &thresholds.delta_same) && q_gt(&dv, &thresholds.tol_val) {
                eq3_suff = false;
                failures.push(format!(
                    "Eq3 sufficiency failed on ({}, {}): distZ={} <= {} but |dV|={} > {}",
                    p1.label,
                    p2.label,
                    q_to_ratio_string(&dz),
                    q_to_ratio_string(&thresholds.delta_same),
                    q_to_ratio_string(&dv),
                    q_to_ratio_string(&thresholds.tol_val)
                ));
            }
            if q_gt(&dv, &thresholds.margin_val) {
                min_sep_dist = match min_sep_dist {
                    None => Some(dz.clone()),
                    Some(cur) if q_lt(&dz, &cur) => Some(dz.clone()),
                    Some(cur) => Some(cur),
                };
                if q_lt(&dz, &thresholds.margin_z) {
                    eq3_sep = false;
                    failures.push(format!(
                        "Eq3 consequential separation failed on ({}, {}): |dV|={} > {} but distZ={} < margin_z={}",
                        p1.label,
                        p2.label,
                        q_to_ratio_string(&dv),
                        q_to_ratio_string(&thresholds.margin_val),
                        q_to_ratio_string(&dz),
                        q_to_ratio_string(&thresholds.margin_z)
                    ));
                }
            }
        }
    }

    if bisim_probes.len() >= 2 && min_sep_dist.is_none() {
        eq3_sep = false;
        failures.push(
            "Eq3 vacuous: no bisim_probes pair exceeded margin_val to witness separation"
                .to_owned(),
        );
    }

    let mut eq3_gauge = !gauge_pairs.is_empty();
    let mut eq3_max_gauge = Q::zero();
    for gp in gauge_pairs {
        let dz = gp
            .state_a
            .state_distance_with_bridges(gp.state_b, gp.bridges)?;
        if q_gt(&dz, &eq3_max_gauge) {
            eq3_max_gauge = dz.clone();
        }
        if q_gt(&dz, &thresholds.tol_gauge) {
            eq3_gauge = false;
            failures.push(format!(
                "Eq3 gauge collapse failed on `{}`: distZ={} > tol_gauge={}",
                gp.label,
                q_to_ratio_string(&dz),
                q_to_ratio_string(&thresholds.tol_gauge)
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
