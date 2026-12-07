//! Premised omitted-influence credal tail widening (`lean/S1/CorpusClosure.lean`
//! `unreadMassCredalWidening`, `adaptiveTailAdmissionDecisive`,
//! `provenanceEventStrictlyTighterThanUnionBound`; hardened for `reviews/sierra-centre-3a26ad9c.md` §4).
//!
//! Eliminates fixed top-$k$ retrieval cutoffs AND strictly separates heuristic search signals
//! ([`ScoutSignal`]) from formal omitted-influence probability bounds ([`OmittedInfluenceCertificate`]):
//! - A [`ScoutSignal`] prioritizes which unacquired passage to fetch next; it has **ZERO**
//!   constructor into [`OmittedInfluenceCertificate`] and can NEVER tighten or widen a credal bound!
//! - Probabilistic tail widening applies ONLY when an [`OmittedInfluenceCertificate`] names omitted
//!   influence events that provably cover the answer-difference event with probabilities bounded
//!   inside the admitted law family. Otherwise omitted influence stays explicitly open and triggers
//!   acquisition!

use std::collections::BTreeMap;

use dataset::objects::OpenPremise;
use dataset::rat::ExactRat;

use crate::ReadingError;

/// Heuristic retrieval/ranking signal used strictly to order which unacquired passage to fetch next.
/// Deliberately carries NO conversion into [`OmittedInfluenceCertificate`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScoutSignal {
    pub passage_key: String,
    pub priority_score: ExactRat,
}

/// One formal omitted-influence event whose probability is bounded inside an admitted law family.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OmittedInfluenceEvent {
    pub event_id: String,
    /// Must be `true`: certifies this event covers its portion of the answer-difference event.
    pub covers_difference_event: bool,
    /// Upper bound on `P(event)` licensed inside `law_family_ref` (`∈ [0, 1]`).
    pub max_prob_in_admitted_family: ExactRat,
    pub law_family_ref: String,
}

/// Explicit proof witness required whenever claiming a joint omitted-influence bound strictly
/// tighter than the assumption-free Boole union bound (`sierra-centre-c1ddd7d.md` §2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JointTighteningWitness {
    pub bound: ExactRat,
    pub law_family_ref: String,
    pub proof_digest: tape::record::Digest,
    /// Must be `true` ONLY when the proof explicitly establishes structural vacuity (zero joint
    /// difference probability) despite positive individual event upper bounds.
    pub attests_structural_vacuity: bool,
}

/// Licensed omitted-influence certificate over unacquired passages `U`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OmittedInfluenceCertificate {
    events: Vec<OmittedInfluenceEvent>,
    /// Optional tighter joint provenance event bound `Q(M_S) <= sum_j p_j` backed by an explicit
    /// [`JointTighteningWitness`] (`provenanceEventStrictlyTighterThanUnionBound`).
    joint_provenance_witness: Option<JointTighteningWitness>,
}

impl OmittedInfluenceCertificate {
    /// Construct a verified omitted-influence certificate, refusing missing coverage witnesses,
    /// empty law-family references, out-of-range probabilities, or unsupported joint bounds.
    pub fn new(
        events: Vec<OmittedInfluenceEvent>,
        joint_provenance_witness: Option<JointTighteningWitness>,
    ) -> Result<Self, ReadingError> {
        let mut union_sum = ExactRat::ZERO;
        let mut max_marginal = ExactRat::ZERO;
        for ev in &events {
            if !ev.covers_difference_event {
                return Err(ReadingError::UnlicensedOmittedInfluence {
                    detail: format!(
                        "omitted event `{}` does not certify coverage of the answer-difference event",
                        ev.event_id
                    ),
                });
            }
            if ev.law_family_ref.is_empty() {
                return Err(ReadingError::UnlicensedOmittedInfluence {
                    detail: format!(
                        "omitted event `{}` cites no admitted law family",
                        ev.event_id
                    ),
                });
            }
            if ev.max_prob_in_admitted_family < ExactRat::ZERO
                || ev.max_prob_in_admitted_family > ExactRat::ONE
            {
                return Err(ReadingError::InvalidProbability {
                    detail: format!(
                        "omitted event `{}` probability {} outside [0, 1]",
                        ev.event_id, ev.max_prob_in_admitted_family
                    ),
                });
            }
            if ev.max_prob_in_admitted_family > max_marginal {
                max_marginal = ev.max_prob_in_admitted_family;
            }
            union_sum = union_sum.checked_add(ev.max_prob_in_admitted_family)?;
        }
        let capped_union = if union_sum > ExactRat::ONE {
            ExactRat::ONE
        } else {
            union_sum
        };
        if let Some(ref witness) = joint_provenance_witness {
            if witness.law_family_ref.is_empty() {
                return Err(ReadingError::UnlicensedOmittedInfluence {
                    detail: "joint tightening witness must cite an admitted law family".to_owned(),
                });
            }
            if witness.bound < ExactRat::ZERO || witness.bound > capped_union {
                return Err(ReadingError::UnlicensedOmittedInfluence {
                    detail: format!(
                        "joint provenance bound {} outside [0, union_bound={capped_union}]",
                        witness.bound
                    ),
                });
            }
            // Refuse unsupported zero (or sub-marginal) joint bound without explicit vacuity proof!
            if witness.bound == ExactRat::ZERO
                && max_marginal > ExactRat::ZERO
                && !witness.attests_structural_vacuity
            {
                return Err(ReadingError::UnlicensedOmittedInfluence {
                    detail: format!(
                        "joint bound 0 under positive marginal {max_marginal} refused without explicit structural vacuity proof"
                    ),
                });
            }
        }
        Ok(OmittedInfluenceCertificate {
            events,
            joint_provenance_witness,
        })
    }

    /// Boole/Fréchet assumption-free union bound `min(1, sum_{j in U} p_j)`.
    pub fn union_bound(&self) -> Result<ExactRat, ReadingError> {
        let mut sum = ExactRat::ZERO;
        for ev in &self.events {
            sum = sum.checked_add(ev.max_prob_in_admitted_family)?;
        }
        Ok(if sum > ExactRat::ONE {
            ExactRat::ONE
        } else {
            sum
        })
    }

    /// Tightest licensed omitted mass `eps(U)` (either witnessed joint bound or union bound).
    pub fn omitted_mass_bound(&self) -> Result<ExactRat, ReadingError> {
        match &self.joint_provenance_witness {
            Some(w) => Ok(w.bound),
            None => self.union_bound(),
        }
    }
}

/// Exact probability bracket `[lo, hi]` for one discrete outcome on the acquired subset `S`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OutcomeBracket {
    pub lo: ExactRat,
    pub hi: ExactRat,
}

impl OutcomeBracket {
    pub fn new(lo: ExactRat, hi: ExactRat) -> Result<Self, ReadingError> {
        if lo < ExactRat::ZERO || hi > ExactRat::ONE || lo > hi {
            return Err(ReadingError::InvalidProbability {
                detail: format!("invalid outcome bracket [{lo}, {hi}]"),
            });
        }
        Ok(OutcomeBracket { lo, hi })
    }
}

/// Positive MECE stopping verdict for adaptive passage acquisition (`adaptiveTailAdmissionDecisive`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TailDecision {
    /// Strict argmax certified under the supplied brackets and licensed omitted-influence bound:
    /// `2 * eps(U) < lo_winner - max_{o != winner} hi_o`.
    Decisive {
        winner: String,
        /// Exact positive certified margin `(lo_winner - runner_up_hi) - 2 * eps(U) > 0`.
        certified_margin: ExactRat,
        omitted_mass: ExactRat,
        widened_brackets: BTreeMap<String, OutcomeBracket>,
    },
    /// Omitted mass still permits reversal: fetch more passages (ordered by optional scout signals).
    IndecisiveFetchMore {
        omitted_mass: ExactRat,
        widened_brackets: BTreeMap<String, OutcomeBracket>,
        open_premise: OpenPremise,
    },
    /// No licensed omitted-influence certificate exists for unacquired passages: cannot widen or
    /// declare decisiveness; leave influence open and acquire the needed passages!
    UnboundedOmittedInfluence {
        unacquired_count: usize,
        open_premise: OpenPremise,
    },
}

/// Apply assumption-free credal tail widening strictly when a licensed [`OmittedInfluenceCertificate`]
/// is supplied; otherwise leave unbounded omitted influence explicitly open.
pub fn evaluate_tail_decisiveness(
    acquired_brackets: &BTreeMap<String, OutcomeBracket>,
    unacquired_passage_count: usize,
    certificate: Option<&OmittedInfluenceCertificate>,
    acquisition_job: impl Into<String>,
) -> Result<TailDecision, ReadingError> {
    if acquired_brackets.is_empty() {
        return Err(ReadingError::EmptyNonemptyWitness {
            detail: "outcome bracket map cannot be empty".to_owned(),
        });
    }
    let job = acquisition_job.into();

    // If unacquired passages exist WITHOUT a licensed probability certificate, refuse to fabricate bounds!
    let eps = match (unacquired_passage_count, certificate) {
        (0, None) => ExactRat::ZERO,
        (n, None) => {
            return Ok(TailDecision::UnboundedOmittedInfluence {
                unacquired_count: n,
                open_premise: OpenPremise {
                    premise: format!(
                        "{n} unacquired passages lack a licensed omitted-influence probability bound"
                    ),
                    job,
                },
            });
        }
        (_, Some(cert)) => cert.omitted_mass_bound()?,
    };

    let mut widened = BTreeMap::new();
    for (outcome, br) in acquired_brackets {
        let w_lo = if br.lo > eps {
            br.lo.checked_sub(eps)?
        } else {
            ExactRat::ZERO
        };
        let sum_hi = br.hi.checked_add(eps)?;
        let w_hi = if sum_hi > ExactRat::ONE {
            ExactRat::ONE
        } else {
            sum_hi
        };
        widened.insert(outcome.clone(), OutcomeBracket { lo: w_lo, hi: w_hi });
    }

    if acquired_brackets.len() == 1 {
        let (only, br) = acquired_brackets.iter().next().expect("nonempty");
        let two_eps = eps.checked_add(eps)?;
        if br.lo > two_eps {
            return Ok(TailDecision::Decisive {
                winner: only.clone(),
                certified_margin: br.lo.checked_sub(two_eps)?,
                omitted_mass: eps,
                widened_brackets: widened,
            });
        }
        return Ok(TailDecision::IndecisiveFetchMore {
            omitted_mass: eps,
            widened_brackets: widened,
            open_premise: OpenPremise {
                premise: format!("single outcome lower bound {} <= 2*eps {}", br.lo, two_eps),
                job,
            },
        });
    }

    // Check strict argmax inequality: `lo_winner - max_{o != winner} hi_o > 2 * eps`.
    let two_eps = eps.checked_add(eps)?;
    for (cand, cand_br) in acquired_brackets {
        let mut runner_up_hi = ExactRat::ZERO;
        for (other, other_br) in acquired_brackets {
            if other != cand && other_br.hi > runner_up_hi {
                runner_up_hi = other_br.hi;
            }
        }
        if cand_br.lo > runner_up_hi {
            let raw_gap = cand_br.lo.checked_sub(runner_up_hi)?;
            if raw_gap > two_eps {
                let margin = raw_gap.checked_sub(two_eps)?;
                return Ok(TailDecision::Decisive {
                    winner: cand.clone(),
                    certified_margin: margin,
                    omitted_mass: eps,
                    widened_brackets: widened,
                });
            }
        }
    }

    Ok(TailDecision::IndecisiveFetchMore {
        omitted_mass: eps,
        widened_brackets: widened,
        open_premise: OpenPremise {
            premise: format!(
                "omitted-influence mass {eps} does not separate any outcome (2*eps = {two_eps})"
            ),
            job,
        },
    })
}
