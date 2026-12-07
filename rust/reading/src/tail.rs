//! Constructive premised omitted-influence credal tail widening on arbitrary-precision
//! `exact::num::Q` (`lean/S1/CorpusClosure.lean`, `reviews/sierra-centre-a399a10.md` §3).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use dataset::num_util::{q_gt, q_lt, q_to_ratio_string};
use dataset::objects::{Dataset, OpenPremise};
use exact::num::Q;
use tape::record::{Cut, Digest, Seq};

use crate::ReadingError;

#[derive(Clone, PartialEq, Eq)]
pub struct ScoutSignal {
    pub passage_key: String,
    pub priority_score: Q,
}

#[derive(Clone, PartialEq, Eq)]
pub struct ProvenanceAtom {
    atom_id: String,
    max_prob_in_admitted_family: Q,
    law_family_digest: Digest,
    record_seq: Seq,
    authenticated_at_cut: Cut,
}

impl fmt::Debug for ProvenanceAtom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ProvenanceAtom")
            .field("atom_id", &self.atom_id)
            .field(
                "max_prob_in_admitted_family",
                &q_to_ratio_string(&self.max_prob_in_admitted_family),
            )
            .finish()
    }
}

impl ProvenanceAtom {
    pub fn verified_on(dataset: &Dataset, record_seq: Seq, cut: Cut) -> Result<Self, ReadingError> {
        if cut == Cut::empty() || cut.next.0 == 0 {
            return Err(ReadingError::UnlicensedOmittedInfluence {
                detail: "ProvenanceAtom requires a non-empty authenticated cut".to_owned(),
            });
        }
        if record_seq >= cut.next {
            return Err(ReadingError::UnlicensedOmittedInfluence {
                detail: format!(
                    "ProvenanceAtom record_seq {} >= cut {}",
                    record_seq.0, cut.next.0
                ),
            });
        }
        dataset.assert_authenticated_cut(cut).map_err(|err| {
            ReadingError::UnlicensedOmittedInfluence {
                detail: format!("ProvenanceAtom cut not authenticated on dataset: {err}"),
            }
        })?;
        let Some(rec) = dataset.recorded_law_atom(record_seq) else {
            return Err(ReadingError::UnlicensedOmittedInfluence {
                detail: format!(
                    "no constitutive RecordedLawAtomBound exists on dataset at seq {}",
                    record_seq.0
                ),
            });
        };
        if rec.recorded_at_cut().next > cut.next {
            return Err(ReadingError::UnlicensedOmittedInfluence {
                detail: format!(
                    "RecordedLawAtomBound at seq {} became usable at cut {} > cut {}",
                    record_seq.0,
                    rec.recorded_at_cut().next.0,
                    cut.next.0
                ),
            });
        }
        Ok(ProvenanceAtom {
            atom_id: rec.atom_id().to_owned(),
            max_prob_in_admitted_family: rec.max_prob_in_admitted_family().clone(),
            law_family_digest: rec.law_family_digest(),
            record_seq,
            authenticated_at_cut: cut,
        })
    }

    pub fn atom_id(&self) -> &str {
        &self.atom_id
    }

    pub fn max_prob_in_admitted_family(&self) -> &Q {
        &self.max_prob_in_admitted_family
    }

    pub fn law_family_digest(&self) -> Digest {
        self.law_family_digest
    }

    pub fn record_seq(&self) -> Seq {
        self.record_seq
    }

    pub fn authenticated_at_cut(&self) -> Cut {
        self.authenticated_at_cut
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OmittedInfluenceEvent {
    pub event_id: String,
    pub covers_difference_event: bool,
    pub covered_passages: BTreeSet<String>,
    pub covering_atoms: Vec<ProvenanceAtom>,
}

impl OmittedInfluenceEvent {
    pub fn marginal_bound(&self) -> Result<Q, ReadingError> {
        let mut unique: BTreeMap<&str, &Q> = BTreeMap::new();
        for atom in &self.covering_atoms {
            if let Some(&prev) = unique.get(atom.atom_id()) {
                if prev != atom.max_prob_in_admitted_family() {
                    return Err(ReadingError::UnlicensedOmittedInfluence {
                        detail: format!(
                            "event `{}` assigns conflicting probabilities ({} vs {}) to atom `{}`",
                            self.event_id,
                            q_to_ratio_string(prev),
                            q_to_ratio_string(atom.max_prob_in_admitted_family()),
                            atom.atom_id()
                        ),
                    });
                }
            } else {
                unique.insert(atom.atom_id(), atom.max_prob_in_admitted_family());
            }
        }
        let mut sum = Q::zero();
        for (_, p) in unique {
            sum = sum.add(p);
        }
        Ok(sum.min(&Q::one()))
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct OmittedInfluenceCertificate {
    events: Vec<OmittedInfluenceEvent>,
    unique_atoms: BTreeMap<String, (Q, Digest)>,
    covered_passages: BTreeSet<String>,
    constructive_bound: Q,
    boole_union_bound: Q,
}

impl fmt::Debug for OmittedInfluenceCertificate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OmittedInfluenceCertificate")
            .field(
                "constructive_bound",
                &q_to_ratio_string(&self.constructive_bound),
            )
            .field(
                "boole_union_bound",
                &q_to_ratio_string(&self.boole_union_bound),
            )
            .field("unique_atoms", &self.unique_atoms.len())
            .finish()
    }
}

impl OmittedInfluenceCertificate {
    pub fn new(events: Vec<OmittedInfluenceEvent>) -> Result<Self, ReadingError> {
        if events.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "OmittedInfluenceCertificate requires at least one certified event"
                    .to_owned(),
            });
        }
        let mut unique_atoms: BTreeMap<String, (Q, Digest)> = BTreeMap::new();
        let mut covered_passages: BTreeSet<String> = BTreeSet::new();
        let mut boole_sum = Q::zero();

        for ev in &events {
            if ev.event_id.is_empty() {
                return Err(ReadingError::UnlicensedOmittedInfluence {
                    detail: "OmittedInfluenceEvent requires non-empty event_id".to_owned(),
                });
            }
            if !ev.covers_difference_event {
                return Err(ReadingError::UnlicensedOmittedInfluence {
                    detail: format!(
                        "omitted event `{}` does not certify coverage of the answer-difference event",
                        ev.event_id
                    ),
                });
            }
            if ev.covered_passages.is_empty() {
                return Err(ReadingError::UnlicensedOmittedInfluence {
                    detail: format!(
                        "omitted event `{}` must name at least one covered passage key",
                        ev.event_id
                    ),
                });
            }
            if ev.covering_atoms.is_empty() {
                return Err(ReadingError::UnlicensedOmittedInfluence {
                    detail: format!(
                        "omitted event `{}` requires at least one covering ProvenanceAtom",
                        ev.event_id
                    ),
                });
            }
            let marg = ev.marginal_bound()?;
            boole_sum = boole_sum.add(&marg);
            for pk in &ev.covered_passages {
                if pk.is_empty() {
                    return Err(ReadingError::UnlicensedOmittedInfluence {
                        detail: format!(
                            "omitted event `{}` contains empty covered passage key",
                            ev.event_id
                        ),
                    });
                }
                covered_passages.insert(pk.clone());
            }
            for atom in &ev.covering_atoms {
                if let Some((prev_p, prev_fam)) = unique_atoms.get(atom.atom_id()) {
                    if prev_p != atom.max_prob_in_admitted_family()
                        || *prev_fam != atom.law_family_digest()
                    {
                        return Err(ReadingError::UnlicensedOmittedInfluence {
                            detail: format!(
                                "conflicting specification for shared ProvenanceAtom `{}` across events",
                                atom.atom_id()
                            ),
                        });
                    }
                } else {
                    unique_atoms.insert(
                        atom.atom_id().to_owned(),
                        (
                            atom.max_prob_in_admitted_family().clone(),
                            atom.law_family_digest(),
                        ),
                    );
                }
            }
        }

        let q1 = Q::one();
        let boole_union_bound = boole_sum.min(&q1);
        let mut atom_sum = Q::zero();
        for (p, _) in unique_atoms.values() {
            atom_sum = atom_sum.add(p);
        }
        let constructive_bound = atom_sum.min(&q1);

        Ok(OmittedInfluenceCertificate {
            events,
            unique_atoms,
            covered_passages,
            constructive_bound,
            boole_union_bound,
        })
    }

    pub fn events(&self) -> &[OmittedInfluenceEvent] {
        &self.events
    }

    pub fn covered_passages(&self) -> &BTreeSet<String> {
        &self.covered_passages
    }

    pub fn uncovered_passages(&self, unacquired: &BTreeSet<String>) -> Vec<String> {
        unacquired
            .iter()
            .filter(|pk| !self.covered_passages.contains(*pk))
            .cloned()
            .collect()
    }

    pub fn union_bound(&self) -> &Q {
        &self.boole_union_bound
    }

    pub fn omitted_mass_bound(&self) -> &Q {
        &self.constructive_bound
    }

    pub fn unique_atom_count(&self) -> usize {
        self.unique_atoms.len()
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct OutcomeBracket {
    pub lo: Q,
    pub hi: Q,
}

impl fmt::Debug for OutcomeBracket {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OutcomeBracket")
            .field("lo", &q_to_ratio_string(&self.lo))
            .field("hi", &q_to_ratio_string(&self.hi))
            .finish()
    }
}

impl OutcomeBracket {
    pub fn new(lo: Q, hi: Q) -> Result<Self, ReadingError> {
        let q0 = Q::zero();
        let q1 = Q::one();
        if q_lt(&lo, &q0) || q_gt(&hi, &q1) || q_gt(&lo, &hi) {
            return Err(ReadingError::InvalidProbability {
                detail: format!(
                    "invalid outcome bracket [{}, {}]",
                    q_to_ratio_string(&lo),
                    q_to_ratio_string(&hi)
                ),
            });
        }
        Ok(OutcomeBracket { lo, hi })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub enum TailDecision {
    Decisive {
        winner: String,
        certified_margin: Q,
        omitted_mass: Q,
        widened_brackets: BTreeMap<String, OutcomeBracket>,
    },
    IndecisiveFetchMore {
        omitted_mass: Q,
        widened_brackets: BTreeMap<String, OutcomeBracket>,
        open_premise: OpenPremise,
    },
    UnboundedOmittedInfluence {
        uncovered_passages: Vec<String>,
        open_premise: OpenPremise,
    },
}

impl fmt::Debug for TailDecision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TailDecision::Decisive {
                winner,
                certified_margin,
                omitted_mass,
                ..
            } => f
                .debug_struct("Decisive")
                .field("winner", winner)
                .field("certified_margin", &q_to_ratio_string(certified_margin))
                .field("omitted_mass", &q_to_ratio_string(omitted_mass))
                .finish(),
            TailDecision::IndecisiveFetchMore {
                omitted_mass,
                open_premise,
                ..
            } => f
                .debug_struct("IndecisiveFetchMore")
                .field("omitted_mass", &q_to_ratio_string(omitted_mass))
                .field("open_premise", open_premise)
                .finish(),
            TailDecision::UnboundedOmittedInfluence {
                uncovered_passages,
                open_premise,
            } => f
                .debug_struct("UnboundedOmittedInfluence")
                .field("uncovered_passages", uncovered_passages)
                .field("open_premise", open_premise)
                .finish(),
        }
    }
}

pub fn evaluate_tail_decisiveness(
    acquired_brackets: &BTreeMap<String, OutcomeBracket>,
    unacquired_passages: &BTreeSet<String>,
    certificate: Option<&OmittedInfluenceCertificate>,
    acquisition_job: impl Into<String>,
) -> Result<TailDecision, ReadingError> {
    if acquired_brackets.is_empty() {
        return Err(ReadingError::EmptyNonemptyWitness {
            detail: "outcome bracket map cannot be empty".to_owned(),
        });
    }
    let job = acquisition_job.into();

    let eps = if unacquired_passages.is_empty() {
        Q::zero()
    } else {
        match certificate {
            None => {
                let uncovered: Vec<String> = unacquired_passages.iter().cloned().collect();
                return Ok(TailDecision::UnboundedOmittedInfluence {
                    open_premise: OpenPremise {
                        premise: format!(
                            "{} unacquired passages lack a licensed omitted-influence certificate: {:?}",
                            uncovered.len(),
                            uncovered
                        ),
                        job,
                    },
                    uncovered_passages: uncovered,
                });
            }
            Some(cert) => {
                let uncovered = cert.uncovered_passages(unacquired_passages);
                if !uncovered.is_empty() {
                    return Ok(TailDecision::UnboundedOmittedInfluence {
                        open_premise: OpenPremise {
                            premise: format!(
                                "omitted-influence certificate leaves {} unacquired passages uncovered: {:?}",
                                uncovered.len(),
                                uncovered
                            ),
                            job,
                        },
                        uncovered_passages: uncovered,
                    });
                }
                cert.omitted_mass_bound().clone()
            }
        }
    };

    let q0 = Q::zero();
    let q1 = Q::one();
    let mut widened = BTreeMap::new();
    for (outcome, br) in acquired_brackets {
        let w_lo = br.lo.sub(&eps).max(&q0);
        let w_hi = br.hi.add(&eps).min(&q1);
        widened.insert(outcome.clone(), OutcomeBracket { lo: w_lo, hi: w_hi });
    }

    let two_eps = eps.add(&eps);
    if acquired_brackets.len() == 1 {
        let (only, br) = acquired_brackets.iter().next().expect("nonempty");
        if q_gt(&br.lo, &two_eps) {
            return Ok(TailDecision::Decisive {
                winner: only.clone(),
                certified_margin: br.lo.sub(&two_eps),
                omitted_mass: eps,
                widened_brackets: widened,
            });
        }
        return Ok(TailDecision::IndecisiveFetchMore {
            omitted_mass: eps,
            widened_brackets: widened,
            open_premise: OpenPremise {
                premise: format!(
                    "single outcome lower bound {} <= 2*eps {}",
                    q_to_ratio_string(&br.lo),
                    q_to_ratio_string(&two_eps)
                ),
                job,
            },
        });
    }

    for (cand, cand_br) in acquired_brackets {
        let mut runner_up_hi = Q::zero();
        for (other, other_br) in acquired_brackets {
            if other != cand {
                runner_up_hi = runner_up_hi.max(&other_br.hi);
            }
        }
        if q_gt(&cand_br.lo, &runner_up_hi) {
            let raw_gap = cand_br.lo.sub(&runner_up_hi);
            if q_gt(&raw_gap, &two_eps) {
                return Ok(TailDecision::Decisive {
                    winner: cand.clone(),
                    certified_margin: raw_gap.sub(&two_eps),
                    omitted_mass: eps,
                    widened_brackets: widened,
                });
            }
        }
    }

    Ok(TailDecision::IndecisiveFetchMore {
        omitted_mass: eps.clone(),
        widened_brackets: widened,
        open_premise: OpenPremise {
            premise: format!(
                "omitted-influence mass {} does not separate any outcome (2*eps = {})",
                q_to_ratio_string(&eps),
                q_to_ratio_string(&two_eps)
            ),
            job,
        },
    })
}
