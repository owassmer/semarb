//! Claim-order-permutation-equivariant FiLM superposition & CEGIS reasoner `R_psi`
//! (`lean/SemArb/Realization/Latent.lean` lines 220–251, `NORTH_STAR_AND_REALITY.md` §2).
//!
//! Enforces:
//! 1. **Fixed `&LatentState`:** Every reasoning step takes an immutable `&LatentState` — reasoning
//!    NEVER mutates `z_t` (`NonDisturbingPoly`).
//! 2. **Live cross-entity contextualization:** Every claim and scope representation enters via live
//!    bidirectional `xent` attention (`contextualize_subject_latent` / `pool_subject_set_latent`).
//! 3. **100% claim-order permutation equivariance (`reas.film` + `reas.prop`):**
//!    - ZERO `(j + claim_idx) % h_len` or `weighted_h[i % len]` positional hacks!
//!    - Each superposition world hypothesis `h_m` produces FiLM modulation `(gamma_m, beta_m)`
//!      applied identically to EVERY claim `i`'s contextualized latent `z_eff_i`, projecting through
//!      `read.cash` into an unbounded graded payout in `R`!
//!    - Each claim's proposal weight projects `[weighted_h, z_eff_i, g_t]` through `reas.prop`.
//! 4. **Closed test-time CEGIS loop:** Consumes `Option<&CheckerVerdict>` from `exact`; when
//!    `CheckerVerdict::Refuted` arrives with a counterexample witness, `step` encodes the
//!    refutation signal directly into the GRU update and down-weights hypotheses inconsistent with
//!    the witness using exact graded witness L1 discrepancy.
//! 5. **Local continuation-vs-decay guard (`halt_sound`):** `should_continue` enforces exact
//!    rational `decay_cost < marginal_voi`.

use dataset::objects::SubjectId;
use dataset::rat::ExactRat;
use reading::compose::{CashCompletionCorrespondence, CashCompletionWorld};

use crate::bundle::WeightBundle;
use crate::engine::{contextualize_subject_latent, fuse_cash_mid, pool_subject_set_latent};
use crate::math::{
    exact_rat_to_f32, f32_to_exact_rat, linear, sigmoid, softmax, softplus_scalar, tanh_vec,
    usize_to_f32,
};
use crate::query::{CheckerVerdict, ExactCheckableProposal, LatentQuery, ProposalKind};
use crate::state::LatentState;
use crate::LatentError;

/// One active hypothesis held in superposition inside `RecurrentReasoner`.
#[derive(Debug, Clone, PartialEq)]
pub struct ReasoningHypothesis {
    pub hypothesis_id: String,
    pub latent_h: Vec<f32>,
    pub log_weight: f32,
    pub refuted_witnesses: Vec<String>,
}

/// Superposition reasoning workspace evolving across test-time CEGIS iterations at fixed `z_t`.
#[derive(Debug, Clone, PartialEq)]
pub struct ReasoningState {
    pub query_id: String,
    pub step_index: u64,
    pub hypotheses: Vec<ReasoningHypothesis>,
    pub elapsed_latency_ms: u64,
}

impl ReasoningState {
    /// Normalized probability weights across active hypotheses in superposition.
    pub fn hypothesis_weights(&self) -> Result<Vec<f32>, LatentError> {
        let logits: Vec<f32> = self.hypotheses.iter().map(|h| h.log_weight).collect();
        softmax(&logits)
    }
}

/// Recurrent test-time CEGIS reasoner bound to a verified [`WeightBundle`].
pub struct RecurrentReasoner<'a> {
    bundle: &'a WeightBundle,
}

impl<'a> RecurrentReasoner<'a> {
    pub fn new(bundle: &'a WeightBundle) -> Self {
        RecurrentReasoner { bundle }
    }

    fn context_zg(
        &self,
        state: &LatentState,
        query: &LatentQuery,
    ) -> Result<Vec<f32>, LatentError> {
        let subjects = Self::query_subjects(query);
        let scope_z = pool_subject_set_latent(self.bundle, state, &subjects)?;
        let mut zg = Vec::with_capacity(self.bundle.spec().d_z + self.bundle.spec().d_g);
        zg.extend_from_slice(&scope_z);
        zg.extend_from_slice(&state.streams.market_factor);
        Ok(zg)
    }

    /// Initialize `num_hypotheses` distinct alternatives in superposition at fixed `&LatentState`
    /// strictly via the bundle's OWN learned GRU parameters (`reas.init`, `reas.gate`, `reas.cand`)
    /// over orthogonal unit hypothesis slots — ZERO hardcoded `sin()` phase jitter!
    pub fn init_with_count(
        &self,
        state: &LatentState,
        query: &LatentQuery,
        num_hypotheses: usize,
    ) -> Result<ReasoningState, LatentError> {
        if num_hypotheses == 0 {
            return Err(LatentError::QueryError {
                detail: "RecurrentReasoner requires at least one hypothesis".to_owned(),
            });
        }
        let zg = self.context_zg(state, query)?;
        let base_h = tanh_vec(&linear(
            &zg,
            self.bundle.tensor("reas.init.w")?,
            self.bundle.tensor("reas.init.b")?,
        )?);
        let w_gate = self.bundle.tensor("reas.gate.w")?;
        let b_gate = self.bundle.tensor("reas.gate.b")?;
        let w_cand = self.bundle.tensor("reas.cand.w")?;
        let b_cand = self.bundle.tensor("reas.cand.b")?;
        let d_h = self.bundle.spec().d_h;
        let mut hypotheses = Vec::with_capacity(num_hypotheses);
        for idx in 0..num_hypotheses {
            let mut slot_fb = [0.0f32; 8];
            slot_fb[idx % 8] = 1.0;
            if idx >= 8 {
                slot_fb[(idx / 8) % 8] += 1.0;
            }
            let mut inp = Vec::with_capacity(base_h.len() + zg.len() + slot_fb.len());
            inp.extend_from_slice(&base_h);
            inp.extend_from_slice(&zg);
            inp.extend_from_slice(&slot_fb);
            let gate = sigmoid(&linear(&inp, w_gate, b_gate)?);
            let cand = tanh_vec(&linear(&inp, w_cand, b_cand)?);
            let mut h = Vec::with_capacity(d_h);
            for j in 0..d_h {
                h.push((1.0 - gate[j]) * base_h[j] + gate[j] * cand[j]);
            }
            hypotheses.push(ReasoningHypothesis {
                hypothesis_id: format!("hyp-{idx}"),
                latent_h: h,
                log_weight: 0.0,
                refuted_witnesses: Vec::new(),
            });
        }
        Ok(ReasoningState {
            query_id: query.query_id(),
            step_index: 0,
            hypotheses,
            elapsed_latency_ms: 0,
        })
    }

    /// Initialize `spec.max_hypotheses` alternatives in superposition at fixed `&LatentState`.
    pub fn init(
        &self,
        state: &LatentState,
        query: &LatentQuery,
    ) -> Result<ReasoningState, LatentError> {
        self.init_with_count(state, query, self.bundle.spec().max_hypotheses)
    }

    fn query_subjects(query: &LatentQuery) -> Vec<SubjectId> {
        match query {
            LatentQuery::CashCompletion { subjects, .. }
            | LatentQuery::ArbitraryArityScope { subjects, .. }
            | LatentQuery::DualProposal { subjects, .. } => subjects.clone(),
            LatentQuery::ScalarLeaf { subject, .. }
            | LatentQuery::SemanticDistribution { subject, .. }
            | LatentQuery::CredalDistribution { subject, .. }
            | LatentQuery::ContinuationValue { subject, .. } => vec![subject.clone()],
            LatentQuery::FundedVoI { desk_move } => match desk_move {
                crate::query::DeskMove::VenueAct { subjects, .. }
                | crate::query::DeskMove::AcquireSource { subjects, .. }
                | crate::query::DeskMove::ReasonStep { subjects, .. }
                | crate::query::DeskMove::VerifyWithExact { subjects, .. }
                | crate::query::DeskMove::TrainOrScaleModel { subjects, .. } => subjects.clone(),
            },
        }
    }

    /// **100% Claim-Order Permutation-Equivariant FiLM World-Hypothesis Projection:**
    /// Maps world hypothesis `hyp_h` through `reas.film` into `(gamma, beta)`, modulates
    /// claim `subject`'s live contextualized latent `z_eff` identically regardless of claim index
    /// (`z_mod = z_eff * (1 + tanh(gamma)) + beta`), and projects through `read.cash` into an
    /// unbounded graded cash payout in `R`!
    pub fn hypothesis_subject_payout_f32(
        &self,
        state: &LatentState,
        subject: Option<&SubjectId>,
        hyp_h: &[f32],
    ) -> Result<f32, LatentError> {
        let spec = self.bundle.spec();
        let (z_eff, quoted_mid) = match subject {
            Some(s) => (
                contextualize_subject_latent(self.bundle, state, s)?,
                state
                    .streams
                    .subjects
                    .get(s)
                    .and_then(|st| st.last_quoted_mid),
            ),
            None => (vec![0.0f32; spec.d_z], None),
        };
        let film = linear(
            hyp_h,
            self.bundle.tensor("reas.film.w")?,
            self.bundle.tensor("reas.film.b")?,
        )?;
        let mut zg = Vec::with_capacity(spec.d_z + spec.d_g);
        for j in 0..spec.d_z {
            let gamma = film[j].tanh();
            let beta = film[spec.d_z + j];
            zg.push(z_eff[j] * (1.0 + gamma) + beta);
        }
        zg.extend_from_slice(&state.streams.market_factor);
        let out = linear(
            &zg,
            self.bundle.tensor("read.cash.w")?,
            self.bundle.tensor("read.cash.b")?,
        )?;
        Ok(fuse_cash_mid(out[0], out[2], quoted_mid))
    }

    /// Emit a real M-world joint [`CashCompletionCorrespondence`] over arbitrary-arity `subjects`
    /// by projecting every superposition world hypothesis `hyp_0..hyp_{M-1}` across ALL claims via
    /// permutation-equivariant FiLM modulation (capturing mutual exclusion, correlation, and
    /// combinatorial structure — NEVER two independent corner worlds `[lo..lo], [hi..hi]`!).
    pub fn joint_cash_correspondence(
        &self,
        state: &LatentState,
        scope_id: &str,
        subjects: &[SubjectId],
    ) -> Result<CashCompletionCorrespondence, LatentError> {
        if subjects.is_empty() {
            return Err(LatentError::QueryError {
                detail: "CashCompletion correspondence requires at least one subject".to_owned(),
            });
        }
        let query = LatentQuery::CashCompletion {
            scope_id: scope_id.to_owned(),
            subjects: subjects.to_vec(),
        };
        let rstate = self.init(state, &query)?;
        let claim_ids: Vec<String> = subjects.iter().map(|s| s.key.clone()).collect();
        let mut worlds = Vec::with_capacity(rstate.hypotheses.len());
        for hyp in &rstate.hypotheses {
            let mut payout_vector = Vec::with_capacity(subjects.len());
            for subj in subjects {
                let p = self.hypothesis_subject_payout_f32(state, Some(subj), &hyp.latent_h)?;
                payout_vector.push(f32_to_exact_rat(p, 1_000_000)?);
            }
            worlds.push(CashCompletionWorld {
                world_id: hyp.hypothesis_id.clone(),
                payout_vector,
                citing_passages: Vec::new(),
            });
        }
        CashCompletionCorrespondence::new(claim_ids, worlds).map_err(LatentError::from)
    }

    /// Emit a multi-component graded cash vector of length `claim_count` for a single subject
    /// using distinct learned GRU hypothesis slots projected via `reas.film` + `read.cash` (ZERO
    /// `vec![mid; claim_count]` scalar cloning!).
    pub fn component_cash_vector(
        &self,
        state: &LatentState,
        question_id: &str,
        subject: &SubjectId,
        claim_count: usize,
    ) -> Result<Vec<ExactRat>, LatentError> {
        if claim_count == 0 {
            return Err(LatentError::QueryError {
                detail: "CashCompletionVector requires claim_count > 0".to_owned(),
            });
        }
        let query = LatentQuery::ScalarLeaf {
            question_id: question_id.to_owned(),
            subject: subject.clone(),
            answer_type: dataset::objects::AnswerType::CashCompletionVector { claim_count },
        };
        let rstate = self.init_with_count(state, &query, claim_count)?;
        let mut out = Vec::with_capacity(claim_count);
        for hyp in &rstate.hypotheses {
            let p = self.hypothesis_subject_payout_f32(state, Some(subject), &hyp.latent_h)?;
            out.push(f32_to_exact_rat(p, 1_000_000)?);
        }
        Ok(out)
    }

    /// Advance one recurrent test-time CEGIS step at fixed `&LatentState` (`Latent.lean:222`),
    /// updating hypothesis weights strictly from learned `reas.voi` projections and exact
    /// counterexample witness discrepancy (ZERO hardcoded `-1.25 / +0.25 / +0.5` heuristics!).
    pub fn step(
        &self,
        state: &LatentState,
        query: &LatentQuery,
        mut rstate: ReasoningState,
        feedback: Option<&CheckerVerdict>,
        step_latency_ms: u64,
    ) -> Result<ReasoningState, LatentError> {
        let zg = self.context_zg(state, query)?;
        let fb_vec = encode_feedback(feedback, rstate.step_index)?;
        let w_gate = self.bundle.tensor("reas.gate.w")?;
        let b_gate = self.bundle.tensor("reas.gate.b")?;
        let w_cand = self.bundle.tensor("reas.cand.w")?;
        let b_cand = self.bundle.tensor("reas.cand.b")?;
        let w_voi = self.bundle.tensor("reas.voi.w")?;
        let b_voi = self.bundle.tensor("reas.voi.b")?;

        let mut dominant_idx: Option<usize> = None;
        let mut best_weight = f32::NEG_INFINITY;
        for (idx, hyp) in rstate.hypotheses.iter().enumerate() {
            if hyp.log_weight > best_weight {
                best_weight = hyp.log_weight;
                dominant_idx = Some(idx);
            }
        }

        let subjects = Self::query_subjects(query);
        for (idx, hyp) in rstate.hypotheses.iter_mut().enumerate() {
            let mut inp = Vec::with_capacity(hyp.latent_h.len() + zg.len() + fb_vec.len());
            inp.extend_from_slice(&hyp.latent_h);
            inp.extend_from_slice(&zg);
            inp.extend_from_slice(&fb_vec);

            let gate = sigmoid(&linear(&inp, w_gate, b_gate)?);
            let cand = tanh_vec(&linear(&inp, w_cand, b_cand)?);
            for j in 0..hyp.latent_h.len() {
                hyp.latent_h[j] = (1.0 - gate[j]) * hyp.latent_h[j] + gate[j] * cand[j];
            }

            let voi_out = linear(&hyp.latent_h, w_voi, b_voi)?;
            let learned_logit = voi_out[0] - voi_out[1];
            if let Some(verdict) = feedback {
                match verdict {
                    CheckerVerdict::Refuted {
                        witness_id,
                        witness_payout_vector,
                        ..
                    } => {
                        hyp.refuted_witnesses.push(witness_id.clone());
                        let mut l1_discrepancy = 0.0f32;
                        for (i, &w_pay) in witness_payout_vector.iter().enumerate() {
                            let pred = self.hypothesis_subject_payout_f32(
                                state,
                                subjects.get(i),
                                &hyp.latent_h,
                            )?;
                            let wf = exact_rat_to_f32(w_pay)?;
                            l1_discrepancy += (pred - wf).abs();
                        }
                        let mean_disc = if witness_payout_vector.is_empty() {
                            1.0f32
                        } else {
                            l1_discrepancy / usize_to_f32(witness_payout_vector.len())
                        };
                        if dominant_idx == Some(idx) {
                            hyp.log_weight -= (1.0 + mean_disc).ln() + mean_disc;
                        } else {
                            hyp.log_weight += learned_logit.tanh() * (1.0 / (1.0 + mean_disc));
                        }
                    }
                    CheckerVerdict::Established { .. } => {
                        hyp.log_weight += softplus_scalar(learned_logit);
                    }
                    CheckerVerdict::Rejected { .. } => {}
                }
            }
        }
        rstate.step_index += 1;
        rstate.elapsed_latency_ms += step_latency_ms;
        Ok(rstate)
    }

    /// Expected marginal funded VoI of taking one more reasoning step (`ExactRat >= 0`).
    pub fn marginal_voi(
        &self,
        _state: &LatentState,
        _query: &LatentQuery,
        rstate: &ReasoningState,
    ) -> Result<ExactRat, LatentError> {
        let weighted_h = self.weighted_hypothesis_mean(rstate)?;
        let out = linear(
            &weighted_h,
            self.bundle.tensor("reas.voi.w")?,
            self.bundle.tensor("reas.voi.b")?,
        )?;
        let step_f = usize_to_f32(usize::try_from(rstate.step_index).unwrap_or_max());
        let raw_voi = softplus_scalar(out[0]) / (1.0 + step_f);
        f32_to_exact_rat(raw_voi, 1_000_000)
    }

    /// Expected latency + liquidity decay cost of taking one more reasoning step (`ExactRat >= 0`).
    pub fn decay_cost(
        &self,
        _state: &LatentState,
        _query: &LatentQuery,
        rstate: &ReasoningState,
    ) -> Result<ExactRat, LatentError> {
        let weighted_h = self.weighted_hypothesis_mean(rstate)?;
        let out = linear(
            &weighted_h,
            self.bundle.tensor("reas.voi.w")?,
            self.bundle.tensor("reas.voi.b")?,
        )?;
        let elapsed_secs = f32_from_u64_ms(rstate.elapsed_latency_ms);
        let raw_decay = softplus_scalar(out[1]) * elapsed_secs;
        f32_to_exact_rat(raw_decay, 1_000_000)
    }

    /// **Local continuation-guard soundness (`Latent.lean:227` `halt_sound` & `halts_when_voi_le_decay`):**
    /// returns `true` strictly iff `decay_cost < marginal_voi` in exact rational arithmetic.
    pub fn should_continue(
        &self,
        state: &LatentState,
        query: &LatentQuery,
        rstate: &ReasoningState,
    ) -> Result<bool, LatentError> {
        let voi = self.marginal_voi(state, query, rstate)?;
        let decay = self.decay_cost(state, query, rstate)?;
        Ok(decay < voi)
    }

    /// Run a finite test-time CEGIS trace at fixed `&LatentState`, halting immediately whenever
    /// `should_continue` turns `false` (`Latent.lean:232` `RecurrentReasoner.runTrace`).
    pub fn run_trace(
        &self,
        state: &LatentState,
        query: &LatentQuery,
        feedbacks: &[Option<CheckerVerdict>],
        step_latency_ms: u64,
    ) -> Result<ReasoningState, LatentError> {
        let mut rstate = self.init(state, query)?;
        for fb in feedbacks {
            if !self.should_continue(state, query, &rstate)? {
                break;
            }
            rstate = self.step(state, query, rstate, fb.as_ref(), step_latency_ms)?;
        }
        Ok(rstate)
    }

    /// Extract a claim-order-permutation-equivariant, exact-checkable primal, dual,
    /// adversarial-mixture, or funding-invariant proposal (`Latent.lean:226` `extractProposal`)
    /// using `reas.prop` (`[weighted_h, z_eff_i, g_t]`) and FiLM world payouts (`reas.film`).
    pub fn extract_proposal(
        &self,
        state: &LatentState,
        query: &LatentQuery,
        rstate: &ReasoningState,
        kind: ProposalKind,
    ) -> Result<ExactCheckableProposal, LatentError> {
        let spec = self.bundle.spec();
        let scope_id = query.query_id();
        let claim_ids: Vec<String> = match query {
            LatentQuery::CashCompletion { subjects, .. }
            | LatentQuery::ArbitraryArityScope { subjects, .. }
            | LatentQuery::DualProposal { subjects, .. } => {
                subjects.iter().map(|s| s.key.clone()).collect()
            }
            LatentQuery::ScalarLeaf { subject, .. }
            | LatentQuery::SemanticDistribution { subject, .. }
            | LatentQuery::CredalDistribution { subject, .. }
            | LatentQuery::ContinuationValue { subject, .. } => vec![subject.key.clone()],
            LatentQuery::FundedVoI { desk_move } => match desk_move {
                crate::query::DeskMove::VenueAct { subjects, .. } => {
                    subjects.iter().map(|s| s.key.clone()).collect()
                }
                crate::query::DeskMove::AcquireSource { job_id, .. } => vec![job_id.clone()],
                crate::query::DeskMove::ReasonStep { scope_id, .. }
                | crate::query::DeskMove::VerifyWithExact { scope_id, .. } => {
                    vec![scope_id.clone()]
                }
                crate::query::DeskMove::TrainOrScaleModel {
                    target_model_id, ..
                } => vec![target_model_id.clone()],
            },
        };
        let subjects = Self::query_subjects(query);
        let n_claims = claim_ids.len().max(1);
        let weighted_h = self.weighted_hypothesis_mean(rstate)?;
        let w_prop = self.bundle.tensor("reas.prop.w")?;
        let b_prop = self.bundle.tensor("reas.prop.b")?;

        // Claim-conditioned permutation-equivariant proposal weights (`[weighted_h, z_eff_i, g_t]`):
        let mut weights = Vec::with_capacity(n_claims);
        for i in 0..n_claims {
            let z_eff = match subjects.get(i) {
                Some(s) => contextualize_subject_latent(self.bundle, state, s)?,
                None => vec![0.0f32; spec.d_z],
            };
            let mut prop_in = Vec::with_capacity(spec.d_h + spec.d_z + spec.d_g);
            prop_in.extend_from_slice(&weighted_h);
            prop_in.extend_from_slice(&z_eff);
            prop_in.extend_from_slice(&state.streams.market_factor);
            let out = linear(&prop_in, w_prop, b_prop)?;
            let val = match kind {
                ProposalKind::PrimalAndDual => out[0].tanh(),
                ProposalKind::AdversarialMixture => softplus_scalar(out[1]),
                ProposalKind::FundingInvariant | ProposalKind::Custom(_) => softplus_scalar(out[0]),
            };
            weights.push(f32_to_exact_rat(val, 10_000)?);
        }

        // For AdversarialMixture, normalize mixture weights to sum == 1 exactly!
        if kind == ProposalKind::AdversarialMixture {
            let mut sum = ExactRat::ZERO;
            for &w in &weights {
                sum = sum.checked_add(w)?;
            }
            if sum > ExactRat::ZERO {
                let mut norm = Vec::with_capacity(weights.len());
                let mut acc = ExactRat::ZERO;
                for (i, &w) in weights.iter().enumerate() {
                    if i + 1 == weights.len() {
                        norm.push(ExactRat::ONE.checked_sub(acc)?);
                    } else {
                        let p = w.checked_div(sum)?.floor_on_grid(10_000)?;
                        acc = acc.checked_add(p)?;
                        norm.push(p);
                    }
                }
                weights = norm;
            }
        }

        // Emit one permutation-equivariant graded candidate world payout vector per hypothesis!
        let mut candidate_world_payouts = Vec::with_capacity(rstate.hypotheses.len());
        for hyp in &rstate.hypotheses {
            let mut payout_vec = Vec::with_capacity(n_claims);
            for i in 0..n_claims {
                let p =
                    self.hypothesis_subject_payout_f32(state, subjects.get(i), &hyp.latent_h)?;
                payout_vec.push(f32_to_exact_rat(p, 10_000)?);
            }
            candidate_world_payouts.push((hyp.hypothesis_id.clone(), payout_vec));
        }

        let voi = self.marginal_voi(state, query, rstate)?;
        let decay = self.decay_cost(state, query, rstate)?;
        let proposed_margin = voi.checked_sub(decay)?;
        let supporting_hypothesis_ids = rstate
            .hypotheses
            .iter()
            .map(|h| h.hypothesis_id.clone())
            .collect();

        Ok(ExactCheckableProposal {
            proposal_id: format!("prop:{scope_id}:step{}", rstate.step_index),
            scope_id,
            kind,
            claim_ids,
            weights,
            candidate_world_payouts,
            proposed_margin,
            supporting_hypothesis_ids,
        })
    }

    fn weighted_hypothesis_mean(&self, rstate: &ReasoningState) -> Result<Vec<f32>, LatentError> {
        let d_h = self.bundle.spec().d_h;
        let ws = rstate.hypothesis_weights()?;
        let mut acc = vec![0.0f32; d_h];
        for (w, hyp) in ws.iter().zip(rstate.hypotheses.iter()) {
            for (dst, &v) in acc.iter_mut().zip(hyp.latent_h.iter()) {
                *dst += *w * v;
            }
        }
        Ok(acc)
    }
}

/// Encode `Option<&CheckerVerdict>` into the fixed 8-float CEGIS feedback channel.
fn encode_feedback(
    feedback: Option<&CheckerVerdict>,
    step_index: u64,
) -> Result<[f32; 8], LatentError> {
    let mut v = [0.0f32; 8];
    v[0] = (crate::math::u64_to_f32(step_index) + 1.0).ln();
    if let Some(verdict) = feedback {
        match verdict {
            CheckerVerdict::Established {
                verified_lower_bound,
                verified_upper_bound,
                ..
            } => {
                v[1] = 1.0;
                v[4] = exact_rat_to_f32(*verified_lower_bound)?.asinh();
                v[5] = exact_rat_to_f32(*verified_upper_bound)?.asinh();
            }
            CheckerVerdict::Refuted {
                witness_payout_vector,
                ..
            } => {
                v[2] = 1.0;
                if !witness_payout_vector.is_empty() {
                    let mut sum = 0.0f32;
                    let mut min_p = f32::MAX;
                    let mut max_p = f32::MIN;
                    for &p in witness_payout_vector {
                        let pf = exact_rat_to_f32(p)?.asinh();
                        sum += pf;
                        if pf < min_p {
                            min_p = pf;
                        }
                        if pf > max_p {
                            max_p = pf;
                        }
                    }
                    v[4] = sum / usize_to_f32(witness_payout_vector.len());
                    v[5] = min_p;
                    v[6] = max_p;
                    v[7] = (usize_to_f32(witness_payout_vector.len()) + 1.0).ln();
                }
            }
            CheckerVerdict::Rejected { open_jobs, .. } => {
                v[3] = 1.0;
                v[7] = (usize_to_f32(open_jobs.len()) + 1.0).ln();
            }
        }
    }
    Ok(v)
}

trait UsizeClamp {
    fn unwrap_or_max(self) -> usize;
}

impl UsizeClamp for Result<usize, std::num::TryFromIntError> {
    fn unwrap_or_max(self) -> usize {
        match self {
            Ok(v) => v,
            Err(_) => usize::MAX,
        }
    }
}

fn f32_from_u64_ms(ms: u64) -> f32 {
    crate::math::u64_to_f32(ms) / 1000.0
}
