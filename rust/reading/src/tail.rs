//! Constructive premised omitted-influence credal tail widening (`lean/S1/CorpusClosure.lean`
//! `unreadMassCredalWidening`, `adaptiveTailAdmissionDecisive`,
//! `provenanceEventStrictlyTighterThanUnionBound`; hardened for `reviews/sierra-centre-a399a10.md` §3).
//!
//! Eliminates fixed top-$k$ retrieval cutoffs, deletes opaque caller-asserted tightening witnesses,
//! and enforces three structural invariants:
//! 1. **Zero scout-to-certificate conversion:** [`ScoutSignal`] prioritizes passage acquisition
//!    only and has ZERO constructor into [`OmittedInfluenceCertificate`].
//! 2. **Constructive shared-provenance tightening ONLY:** Every [`OmittedInfluenceEvent`] names
//!    its covered unacquired passage keys AND its non-empty covering [`ProvenanceAtom`]s; the
//!    certificate computes the sub-Boole bound constructively as `min(1, sum_{a in union(atoms)} mass(a))`
//!    (refusing conflicting masses for the same `atom_id`), so disjoint equal-mass events (`1/2`,
//!    `1/2`) ALWAYS yield `1` while genuinely shared provenance atoms constructively tighten!
//! 3. **Explicit uncovered passage set check:** [`evaluate_tail_decisiveness`] checks the exact set
//!    of unacquired passage keys against `certificate.covered_passages()`, returning
//!    [`TailDecision::UnboundedOmittedInfluence`] naming every uncovered key whenever ANY passage
//!    lacks coverage!

use std::collections::{BTreeMap, BTreeSet};

use dataset::objects::{Dataset, OpenPremise};
use dataset::rat::ExactRat;
use tape::record::{Cut, Digest, Seq};

use crate::ReadingError;

/// Heuristic retrieval/ranking signal used strictly to order which unacquired passage to fetch next.
/// Deliberately carries NO conversion into [`OmittedInfluenceCertificate`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScoutSignal {
    pub passage_key: String,
    pub priority_score: ExactRat,
}

/// **LCF-sealed** atomic provenance event whose probability bound and law-family digest are
/// authenticated strictly against a constitutive [`dataset::objects::RecordedLawAtomBound`]
/// committed on [`Dataset`] (`record_seq < cut.next`).
///
/// Constructible ONLY via [`Self::verified_on`] — zero caller-supplied probability or law string!
/// Constructive tightening across multiple [`OmittedInfluenceEvent`]s comes strictly from sharing
/// identical [`ProvenanceAtom`] identities (`atom_id`), NEVER from an opaque digest claim!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProvenanceAtom {
    atom_id: String,
    /// Upper bound on `P(atom)` licensed inside `law_family_digest` (`∈ [0, 1]`).
    max_prob_in_admitted_family: ExactRat,
    law_family_digest: Digest,
    record_seq: Seq,
    authenticated_at_cut: Cut,
}

impl ProvenanceAtom {
    /// Authenticate a [`ProvenanceAtom`] strictly against a constitutive `RecordedLawAtomBound`
    /// committed on `dataset` before `cut`.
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
            max_prob_in_admitted_family: rec.max_prob_in_admitted_family(),
            law_family_digest: rec.law_family_digest(),
            record_seq,
            authenticated_at_cut: cut,
        })
    }

    pub fn atom_id(&self) -> &str {
        &self.atom_id
    }

    pub fn max_prob_in_admitted_family(&self) -> ExactRat {
        self.max_prob_in_admitted_family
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

/// One formal omitted-influence event covering an explicit set of unacquired passage keys and
/// constructively bounded by a non-empty family of [`ProvenanceAtom`]s (`E_j ⊆ ⋃ a`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OmittedInfluenceEvent {
    pub event_id: String,
    /// Must be `true`: certifies this event covers its portion of the answer-difference event.
    pub covers_difference_event: bool,
    /// Explicit set of unacquired passage keys covered by this omitted-influence event.
    pub covered_passages: BTreeSet<String>,
    /// Non-empty covering provenance atoms (`E_j ⊆ ⋃ covering_atoms`).
    pub covering_atoms: Vec<ProvenanceAtom>,
}

impl OmittedInfluenceEvent {
    /// Constructive marginal upper bound `min(1, sum_{a in unique(covering_atoms)} mass(a))`.
    pub fn marginal_bound(&self) -> Result<ExactRat, ReadingError> {
        let mut unique: BTreeMap<&str, ExactRat> = BTreeMap::new();
        for atom in &self.covering_atoms {
            if let Some(&prev) = unique.get(atom.atom_id()) {
                if prev != atom.max_prob_in_admitted_family() {
                    return Err(ReadingError::UnlicensedOmittedInfluence {
                        detail: format!(
                            "event `{}` assigns conflicting probabilities ({prev} vs {}) to atom `{}`",
                            self.event_id,
                            atom.max_prob_in_admitted_family(),
                            atom.atom_id()
                        ),
                    });
                }
            } else {
                unique.insert(atom.atom_id(), atom.max_prob_in_admitted_family());
            }
        }
        let mut sum = ExactRat::ZERO;
        for (_, p) in unique {
            sum = sum.checked_add(p)?;
        }
        Ok(if sum > ExactRat::ONE {
            ExactRat::ONE
        } else {
            sum
        })
    }
}

/// **Sealed** constructive omitted-influence certificate over unacquired passages `U`
/// (`sierra-centre-a399a10.md` §3: zero opaque tightening witnesses!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OmittedInfluenceCertificate {
    events: Vec<OmittedInfluenceEvent>,
    /// Unique union of covering provenance atoms across all certified events (`atom_id -> (mass, law_family_digest)`).
    unique_atoms: BTreeMap<String, (ExactRat, Digest)>,
    /// Union of all unacquired passage keys covered by this certificate.
    covered_passages: BTreeSet<String>,
    /// Constructive atom-union bound `min(1, sum_{a in unique_atoms} mass(a))`.
    constructive_bound: ExactRat,
    /// Naive Boole sum over per-event marginal bounds `min(1, sum_j marginal_bound(E_j))`.
    boole_union_bound: ExactRat,
}

impl OmittedInfluenceCertificate {
    /// Construct and verify a constructive [`OmittedInfluenceCertificate`], refusing uncertified
    /// difference coverage, empty passage sets, empty atom sets, or conflicting atom weights!
    pub fn new(events: Vec<OmittedInfluenceEvent>) -> Result<Self, ReadingError> {
        if events.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "OmittedInfluenceCertificate requires at least one certified event"
                    .to_owned(),
            });
        }
        let mut unique_atoms: BTreeMap<String, (ExactRat, Digest)> = BTreeMap::new();
        let mut covered_passages: BTreeSet<String> = BTreeSet::new();
        let mut boole_sum = ExactRat::ZERO;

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
            boole_sum = boole_sum.checked_add(marg)?;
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
                    if *prev_p != atom.max_prob_in_admitted_family()
                        || *prev_fam != atom.law_family_digest()
                    {
                        return Err(ReadingError::UnlicensedOmittedInfluence {
                            detail: format!(
                                "conflicting specification for shared ProvenanceAtom `{}` across events: ({prev_p}, {prev_fam}) vs ({}, {})",
                                atom.atom_id(),
                                atom.max_prob_in_admitted_family(),
                                atom.law_family_digest()
                            ),
                        });
                    }
                } else {
                    unique_atoms.insert(
                        atom.atom_id().to_owned(),
                        (atom.max_prob_in_admitted_family(), atom.law_family_digest()),
                    );
                }
            }
        }

        let boole_union_bound = if boole_sum > ExactRat::ONE {
            ExactRat::ONE
        } else {
            boole_sum
        };

        let mut atom_sum = ExactRat::ZERO;
        for (p, _) in unique_atoms.values() {
            atom_sum = atom_sum.checked_add(*p)?;
        }
        let constructive_bound = if atom_sum > ExactRat::ONE {
            ExactRat::ONE
        } else {
            atom_sum
        };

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

    /// Return any passage keys in `unacquired` NOT covered by this certificate.
    pub fn uncovered_passages(&self, unacquired: &BTreeSet<String>) -> Vec<String> {
        unacquired
            .iter()
            .filter(|pk| !self.covered_passages.contains(*pk))
            .cloned()
            .collect()
    }

    /// Naive Boole sum across event marginals `min(1, sum_j marginal_bound(E_j))`.
    pub fn union_bound(&self) -> ExactRat {
        self.boole_union_bound
    }

    /// Constructive atom-union omitted mass bound `min(1, sum_{a in union(atoms)} mass(a))`.
    /// Strictly `<= union_bound()` whenever events share provenance atoms, and strictly equals
    /// `union_bound()` whenever covering atoms are pairwise disjoint!
    pub fn omitted_mass_bound(&self) -> ExactRat {
        self.constructive_bound
    }

    /// Unique count of distinct provenance atoms backing this certificate.
    pub fn unique_atom_count(&self) -> usize {
        self.unique_atoms.len()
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
    /// Strict argmax certified under the supplied brackets and constructive omitted-influence bound:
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
    /// One or more unacquired passages lack coverage by a licensed omitted-influence certificate:
    /// cannot widen or declare decisiveness; leave influence open and acquire the named passages!
    UnboundedOmittedInfluence {
        uncovered_passages: Vec<String>,
        open_premise: OpenPremise,
    },
}

/// Apply assumption-free credal tail widening strictly when every passage key in
/// `unacquired_passages` is covered by a constructive [`OmittedInfluenceCertificate`]; otherwise
/// leave unbounded omitted influence explicitly open naming the exact uncovered passage keys!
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

    // Every unacquired passage MUST be explicitly covered by `certificate`!
    let eps = if unacquired_passages.is_empty() {
        ExactRat::ZERO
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
                cert.omitted_mass_bound()
            }
        }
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
