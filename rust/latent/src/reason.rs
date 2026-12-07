//! Claim-order-permutation-equivariant FiLM superposition & CEGIS reasoner `R_psi` on opaque
//! [`EntityKey`] identities and arbitrary-precision `exact::num::Q` (`lean/SemArb/Realization/Latent.lean`).
//!
//! Zero `unwrap_or*`, zero `as` casts, zero `i128` rational overflow!

use dataset::num_util::{q_div, q_floor_on_grid, q_lt};
use dataset::objects::{AnswerType, EntityKey};
use exact::num::Q;
use reading::compose::{CashCompletionCorrespondence, CashCompletionWorld};

use crate::bridge::entity_qid;
use crate::bundle::WeightBundle;
use crate::engine::{contextualize_subject_latent, fuse_cash_mid, pool_subject_set_latent};
use crate::math::{
    exact_q_to_f32, f32_to_exact_q, linear, sigmoid, softmax, softplus_scalar, tanh_vec,
    u64_to_f32, usize_to_f32,
};
use crate::query::{CheckerVerdict, ExactCheckableProposal, LatentQuery, ProposalKind};
use crate::state::LatentState;
use crate::LatentError;

#[derive(Debug, Clone, PartialEq)]
pub struct ReasoningHypothesis {
    pub hypothesis_id: String,
    pub latent_h: Vec<f32>,
    pub log_weight: f32,
    pub refuted_witnesses: Vec<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ReasoningState {
    pub query_id: String,
    pub step_index: u64,
    pub hypotheses: Vec<ReasoningHypothesis>,
    pub elapsed_latency_ms: u64,
}

impl ReasoningState {
    pub fn hypothesis_weights(&self) -> Result<Vec<f32>, LatentError> {
        let logits: Vec<f32> = self.hypotheses.iter().map(|h| h.log_weight).collect();
        softmax(&logits)
    }
}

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

    pub fn init(
        &self,
        state: &LatentState,
        query: &LatentQuery,
    ) -> Result<ReasoningState, LatentError> {
        self.init_with_count(state, query, self.bundle.spec().max_hypotheses)
    }

    fn query_subjects(query: &LatentQuery) -> Vec<EntityKey> {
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

    pub fn hypothesis_subject_payout_f32(
        &self,
        state: &LatentState,
        subject: Option<&EntityKey>,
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

    pub fn joint_cash_correspondence(
        &self,
        state: &LatentState,
        scope_id: &str,
        subjects: &[EntityKey],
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
        let claim_ids: Vec<String> = subjects.iter().map(entity_qid).collect();
        let mut worlds = Vec::with_capacity(rstate.hypotheses.len());
        for hyp in &rstate.hypotheses {
            let mut payout_vector = Vec::with_capacity(subjects.len());
            for subj in subjects {
                let p = self.hypothesis_subject_payout_f32(state, Some(subj), &hyp.latent_h)?;
                payout_vector.push(f32_to_exact_q(p, 1_000_000)?);
            }
            worlds.push(CashCompletionWorld {
                world_id: hyp.hypothesis_id.clone(),
                payout_vector,
                citing_passages: Vec::new(),
            });
        }
        CashCompletionCorrespondence::new(claim_ids, worlds).map_err(LatentError::from)
    }

    pub fn component_cash_vector(
        &self,
        state: &LatentState,
        question_id: &str,
        subject: &EntityKey,
        claim_count: usize,
    ) -> Result<Vec<Q>, LatentError> {
        if claim_count == 0 {
            return Err(LatentError::QueryError {
                detail: "CashCompletionVector requires claim_count > 0".to_owned(),
            });
        }
        let query = LatentQuery::ScalarLeaf {
            question_id: question_id.to_owned(),
            subject: subject.clone(),
            answer_type: AnswerType::CashCompletionVector { claim_count },
        };
        let rstate = self.init_with_count(state, &query, claim_count)?;
        let mut out = Vec::with_capacity(claim_count);
        for hyp in &rstate.hypotheses {
            let p = self.hypothesis_subject_payout_f32(state, Some(subject), &hyp.latent_h)?;
            out.push(f32_to_exact_q(p, 1_000_000)?);
        }
        Ok(out)
    }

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
                        for (i, w_pay) in witness_payout_vector.iter().enumerate() {
                            let pred = self.hypothesis_subject_payout_f32(
                                state,
                                subjects.get(i),
                                &hyp.latent_h,
                            )?;
                            let wf = exact_q_to_f32(w_pay)?;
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

    pub fn marginal_voi(
        &self,
        _state: &LatentState,
        _query: &LatentQuery,
        rstate: &ReasoningState,
    ) -> Result<Q, LatentError> {
        let weighted_h = self.weighted_hypothesis_mean(rstate)?;
        let out = linear(
            &weighted_h,
            self.bundle.tensor("reas.voi.w")?,
            self.bundle.tensor("reas.voi.b")?,
        )?;
        let step_f = u64_to_f32(rstate.step_index);
        let raw_voi = softplus_scalar(out[0]) / (1.0 + step_f);
        f32_to_exact_q(raw_voi, 1_000_000)
    }

    pub fn decay_cost(
        &self,
        _state: &LatentState,
        _query: &LatentQuery,
        rstate: &ReasoningState,
    ) -> Result<Q, LatentError> {
        let weighted_h = self.weighted_hypothesis_mean(rstate)?;
        let out = linear(
            &weighted_h,
            self.bundle.tensor("reas.voi.w")?,
            self.bundle.tensor("reas.voi.b")?,
        )?;
        let elapsed_secs = f32_from_u64_ms(rstate.elapsed_latency_ms);
        let raw_decay = softplus_scalar(out[1]) * elapsed_secs;
        f32_to_exact_q(raw_decay, 1_000_000)
    }

    pub fn should_continue(
        &self,
        state: &LatentState,
        query: &LatentQuery,
        rstate: &ReasoningState,
    ) -> Result<bool, LatentError> {
        let voi = self.marginal_voi(state, query, rstate)?;
        let decay = self.decay_cost(state, query, rstate)?;
        Ok(q_lt(&decay, &voi))
    }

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
                subjects.iter().map(entity_qid).collect()
            }
            LatentQuery::ScalarLeaf { subject, .. }
            | LatentQuery::SemanticDistribution { subject, .. }
            | LatentQuery::CredalDistribution { subject, .. }
            | LatentQuery::ContinuationValue { subject, .. } => vec![entity_qid(subject)],
            LatentQuery::FundedVoI { desk_move } => match desk_move {
                crate::query::DeskMove::VenueAct { subjects, .. } => {
                    subjects.iter().map(entity_qid).collect()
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
            weights.push(f32_to_exact_q(val, 10_000)?);
        }

        if kind == ProposalKind::AdversarialMixture {
            let mut sum = Q::zero();
            for w in &weights {
                sum = sum.add(w);
            }
            if sum.is_positive() {
                let mut norm = Vec::with_capacity(weights.len());
                let mut acc = Q::zero();
                let q1 = Q::one();
                for (i, w) in weights.iter().enumerate() {
                    if i + 1 == weights.len() {
                        norm.push(q1.sub(&acc));
                    } else {
                        let ratio = q_div(w, &sum)?;
                        let p = q_floor_on_grid(&ratio, 10_000)?;
                        acc = acc.add(&p);
                        norm.push(p);
                    }
                }
                weights = norm;
            }
        }

        let mut candidate_world_payouts = Vec::with_capacity(rstate.hypotheses.len());
        for hyp in &rstate.hypotheses {
            let mut payout_vec = Vec::with_capacity(n_claims);
            for i in 0..n_claims {
                let p =
                    self.hypothesis_subject_payout_f32(state, subjects.get(i), &hyp.latent_h)?;
                payout_vec.push(f32_to_exact_q(p, 10_000)?);
            }
            candidate_world_payouts.push((hyp.hypothesis_id.clone(), payout_vec));
        }

        let voi = self.marginal_voi(state, query, rstate)?;
        let decay = self.decay_cost(state, query, rstate)?;
        let proposed_margin = voi.sub(&decay);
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

fn encode_feedback(
    feedback: Option<&CheckerVerdict>,
    step_index: u64,
) -> Result<[f32; 8], LatentError> {
    let mut v = [0.0f32; 8];
    v[0] = (u64_to_f32(step_index) + 1.0).ln();
    if let Some(verdict) = feedback {
        match verdict {
            CheckerVerdict::Established {
                verified_lower_bound,
                verified_upper_bound,
                ..
            } => {
                v[1] = 1.0;
                v[4] = exact_q_to_f32(verified_lower_bound)?.asinh();
                v[5] = exact_q_to_f32(verified_upper_bound)?.asinh();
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
                    for p in witness_payout_vector {
                        let pf = exact_q_to_f32(p)?.asinh();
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

fn f32_from_u64_ms(ms: u64) -> f32 {
    u64_to_f32(ms) / 1000.0
}
