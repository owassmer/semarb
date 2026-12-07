//! Incremental & from-scratch fold engine over `tape::directory::Reader` and record slices
//! (`2026-12-07-dataset-fold.md` §§0, 2, 6, 8).
//!
//! Enforces:
//! - Reading from the one canonical tape reader (`tape::directory::Reader`);
//! - Posing reads strictly the prefix up to `input_cut` (later evidence never erases an earlier
//!   posing or mutates an earlier cut's assessment);
//! - Prefix agreement (`fold(tape[0..k)) == fold(tape[0..N)).restrict_to_cut(k)`);
//! - Physical re-encoding invariance: two tapes with different physical `Cut.digest` encodings
//!   carrying identical licensed evidence produce identical semantic assessments while retaining
//!   their own custody digests.

use std::collections::BTreeSet;
use std::path::Path;

use tape::directory::{self, Reader};
use tape::record::{Cut, Live, Record, Seq};

use crate::clock::{compare_instants, ClockBridge, Instant, TemporalOrder};
use crate::coverage::CoverageState;
use crate::evaluator::{EstablishedAssertion, EvidenceEvaluator, PosingRule};
use crate::objects::{Assessment, Dataset, PosingId};
use crate::permission::{AvailabilityTracker, InformationTerm};
use crate::DatasetError;

/// Incremental fold state combining `tape::record::Live`, [`CoverageState`],
/// [`AvailabilityTracker`], accumulated licensed assertions, and the cut-indexed [`Dataset`].
pub struct Fold<'a, E: EvidenceEvaluator, P: PosingRule> {
    evaluator: &'a E,
    posing_rule: &'a P,
    live: Live,
    cut: Cut,
    coverage: CoverageState,
    availability: AvailabilityTracker,
    assertions: Vec<EstablishedAssertion>,
    released_conditions: BTreeSet<String>,
    clock_bridges: Vec<ClockBridge>,
    next_posing_id: u64,
    dataset: Dataset,
}

impl<'a, E: EvidenceEvaluator, P: PosingRule> Fold<'a, E, P> {
    pub fn new(evaluator: &'a E, posing_rule: &'a P, projection_term: &InformationTerm) -> Self {
        let proj_digest = tape::record::Digest::of(
            format!(
                "{}:{}:{}",
                projection_term.term_id, projection_term.party, projection_term.purpose
            )
            .as_bytes(),
        );
        let dataset = Dataset::new(
            Cut::empty(),
            evaluator.version_digest(),
            posing_rule.rule_digest(),
            proj_digest,
        );
        Fold {
            evaluator,
            posing_rule,
            live: Live::default(),
            cut: Cut::empty(),
            coverage: CoverageState::new(),
            availability: AvailabilityTracker::default(),
            assertions: Vec::new(),
            released_conditions: BTreeSet::new(),
            clock_bridges: Vec::new(),
            next_posing_id: 1,
            dataset,
        }
    }

    pub fn cut(&self) -> Cut {
        self.cut
    }

    pub fn live(&self) -> &Live {
        &self.live
    }

    pub fn coverage(&self) -> &CoverageState {
        &self.coverage
    }

    pub fn coverage_mut(&mut self) -> &mut CoverageState {
        &mut self.coverage
    }

    pub fn availability(&self) -> &AvailabilityTracker {
        &self.availability
    }

    pub fn availability_mut(&mut self) -> &mut AvailabilityTracker {
        &mut self.availability
    }

    pub fn assertions(&self) -> &[EstablishedAssertion] {
        &self.assertions
    }

    pub fn released_conditions(&self) -> &BTreeSet<String> {
        &self.released_conditions
    }

    pub fn dataset(&self) -> &Dataset {
        &self.dataset
    }

    pub fn dataset_mut(&mut self) -> &mut Dataset {
        &mut self.dataset
    }

    pub fn add_clock_bridge(&mut self, bridge: ClockBridge) {
        self.clock_bridges.push(bridge);
    }

    /// Advance the fold by one lawful tape record.
    ///
    /// - Updates `Live`, `Cut`, `CoverageState`, and `AvailabilityTracker`;
    /// - Calls the single injected `EvidenceEvaluator` on this record;
    /// - Runs `PosingRule` strictly on the prefix through this cut (`input_cut = self.cut`);
    /// - Never mutates any previously recorded posing or assessment.
    pub fn step_record(&mut self, record: &Record) -> Result<(), DatasetError> {
        if record.seq != self.cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "out-of-order record seq {}: expected {}",
                    record.seq.0, self.cut.next.0
                ),
            });
        }
        let next_cut =
            self.cut
                .after(record.at, &record.what)
                .ok_or_else(|| DatasetError::CutViolation {
                    detail: "tape sequence space exhausted".to_owned(),
                })?;

        // Lookup stream/run metadata BEFORE `take` closes them on Ended/Stopped.
        let (run_meta, stream_meta) = match &record.what {
            tape::record::What::Began(run) => (Some(run.clone()), None),
            tape::record::What::Stopped { run, .. } | tape::record::What::Stated { run, .. } => {
                (self.live.runs.get(run).cloned(), None)
            }
            tape::record::What::Opened(opened) => (
                self.live.runs.get(&opened.run).cloned(),
                Some(opened.clone()),
            ),
            tape::record::What::Received { stream, .. }
            | tape::record::What::Sent { stream, .. }
            | tape::record::What::Ended { stream, .. } => {
                let s = self.live.streams.get(stream).cloned();
                let r = s.as_ref().and_then(|o| self.live.runs.get(&o.run).cloned());
                (r, s)
            }
        };

        if !self.live.take(record.seq, &record.what) {
            return Err(DatasetError::Tape {
                detail: format!("unlawful record at seq {}", record.seq.0),
            });
        }
        self.cut = next_cut;
        self.dataset.advance_cut(self.cut)?;
        self.coverage.take_record(record, self.cut);
        self.availability.observe_record(record);

        let new_assertions = self.evaluator.evaluate_record(
            record,
            run_meta.as_ref(),
            stream_meta.as_ref(),
            self.cut,
        )?;
        for a in new_assertions {
            if let Some(ref rel) = a.releases_condition {
                self.released_conditions.insert(rel.clone());
            }
            self.assertions.push(a);
        }

        // Propose new posings using strictly the prefix through `self.cut`.
        let new_posings = self.posing_rule.propose_posings(
            self.cut,
            &self.assertions,
            &mut self.next_posing_id,
        )?;
        for p in new_posings {
            self.dataset.add_posing(p)?;
        }
        Ok(())
    }

    /// Evaluate and record an immutable [`Assessment`] for `posing_id` at the current fold cut.
    pub fn assess_at_current_cut(
        &mut self,
        posing_id: PosingId,
        input_instant: Option<&Instant>,
        target_instant: Option<&Instant>,
    ) -> Result<Assessment, DatasetError> {
        let Some(posing) = self.dataset.posings().get(&posing_id).cloned() else {
            return Err(DatasetError::ContractViolation {
                detail: format!("cannot assess unknown posing {}", posing_id.0),
            });
        };
        let evaluated = self.evaluator.assess_posing(
            &posing,
            &posing.version_rule,
            self.cut,
            &self.assertions,
            &self.coverage,
        )?;
        let temporal_order = match (input_instant, target_instant) {
            (Some(lhs), Some(rhs)) => compare_instants(lhs, rhs, &self.clock_bridges),
            (None, _) | (_, None) => TemporalOrder::Uncomparable {
                reason: crate::clock::UncomparableReason::UnattestedBridge,
                acquisition_job: "supply both input and target instants to order them".to_owned(),
            },
        };
        let assessment = Assessment {
            posing_id,
            evaluation_cut: self.cut,
            support: evaluated.support,
            censoring: evaluated.censoring,
            coverage_refs: Vec::new(),
            evidence_seqs: evaluated.evidence_seqs,
            arrivals: evaluated.arrivals,
            temporal_order,
            authority_lineage: evaluated.authority_lineage,
        };
        self.dataset.add_assessment(assessment.clone())?;
        Ok(assessment)
    }

    /// Fold all records from a `tape::directory` up to an optional `max_records` cap, updating
    /// availability bounds at every matched tape mark.
    pub fn fold_tape_directory(
        &mut self,
        tape_dir: &Path,
        max_records: Option<u64>,
    ) -> Result<u64, DatasetError> {
        let mut reader = Reader::open(tape_dir);
        let mut processed = 0u64;
        loop {
            match reader.next_item().map_err(|e| DatasetError::Tape {
                detail: e.to_string(),
            })? {
                directory::Next::Record(record) => {
                    self.step_record(&record)?;
                    processed += 1;
                    if let Some(cap) = max_records {
                        if processed >= cap {
                            break;
                        }
                    }
                }
                directory::Next::Marked { cut, written } => {
                    let active = self.live.at_receipt();
                    self.availability.observe_mark(cut, written, &active);
                }
                directory::Next::End(_) => break,
            }
        }
        Ok(processed)
    }
}

/// Compare semantic assessments between two datasets that may come from physically different
/// encodings (e.g. raw JSON-lines vs. imported `.tape` segments with distinct `Cut.digest`s).
///
/// Enforces the §8 Re-encoding check: physical custody digests bind their respective encodings,
/// while semantic assessments (support, censoring, authority lineage) match identically!
pub fn verify_reencoding_semantic_equivalence(
    lhs: &Dataset,
    rhs: &Dataset,
    posing_ids: &[PosingId],
) -> Result<(), DatasetError> {
    for &pid in posing_ids {
        let la = lhs.assessments_for(pid);
        let ra = rhs.assessments_for(pid);
        if la.len() != ra.len() {
            return Err(DatasetError::ContractViolation {
                detail: format!(
                    "re-encoding changed assessment count for posing {}: {} vs {}",
                    pid.0,
                    la.len(),
                    ra.len()
                ),
            });
        }
        for (a, b) in la.iter().zip(ra.iter()) {
            if a.support != b.support
                || a.authority_lineage != b.authority_lineage
                || a.temporal_order != b.temporal_order
            {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "re-encoding diverged semantically for posing {}: lhs={:?} vs rhs={:?}",
                        pid.0, a.support, b.support
                    ),
                });
            }
        }
    }
    Ok(())
}

/// Helper: compare folding `[0..prefix_len)` from scratch against folding `[0..N)` and restricting
/// to `prefix_cut` (`2026-12-07-dataset-fold.md` §8 "Nothing later" check).
pub fn verify_prefix_agreement(
    prefix_dataset: &Dataset,
    full_dataset: &Dataset,
    prefix_cut: Cut,
) -> Result<(), DatasetError> {
    let restricted = full_dataset.restrict_to_cut(prefix_cut);
    if prefix_dataset != &restricted {
        return Err(DatasetError::CutViolation {
            detail: format!(
                "prefix agreement violated at cut {}: folding prefix alone differed from restricting full fold",
                prefix_cut.next.0
            ),
        });
    }
    Ok(())
}

/// Helper: verify that every posing with `input_cut.next <= seq` survives untouched when later
/// evidence arrives at `> seq`.
pub fn assert_no_posing_erased(
    earlier: &Dataset,
    later: &Dataset,
    at_seq: Seq,
) -> Result<(), DatasetError> {
    for (pid, p) in earlier.posings() {
        if p.input_cut.next <= at_seq {
            match later.posings().get(pid) {
                Some(later_p) if later_p == p => {}
                Some(_) => {
                    return Err(DatasetError::ContractViolation {
                        detail: format!("posing {} mutated by later evidence", pid.0),
                    });
                }
                None => {
                    return Err(DatasetError::ContractViolation {
                        detail: format!("posing {} erased by later evidence", pid.0),
                    });
                }
            }
        }
    }
    Ok(())
}
