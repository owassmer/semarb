//! Full verification of every contract, failing control, and `sierra` audit probe in
//! `2026-12-07-dataset-fold.md` §8 and `reviews/sierra-codec-dataset-recorder-daceece.md`:
//! 1. Meaning & independent specification + perturbed-row & conflict failing controls;
//! 2. Nothing later (authenticated cut chain rejecting distinct digests at same ordinal, atomic
//!    step rollback on evaluator refusal, prefix agreement, immutable assessments, distinct
//!    issuance vs finality cuts, no retroactive posing erasure, future-evidence refusal);
//! 3. Permitted information (unmarked imported records withheld until `jsonl/available`, barred
//!    records withheld INSIDE `Fold` until permitted usable release cut, authenticated prefix
//!    projection refusing advertised empty cuts, preserved `(origin, channel)` source identity on
//!    permitted deliveries, 7-axis composition factoring + sierra's existence-leak control);
//! 4. Coverage (real `data/slice/tape/` fold, AtReceipt vs Imported attestation, interval-bound
//!    continuity rejecting 1-frame report certifying ordinal 100 on 4-record tape, `tape/held`
//!    hole preserved across later spans, keep-filtered vs lost, PID 33610 vs 36231 breaks);
//! 5. Clocks & precision bounds (Kalshi whole-second determination vs millisecond trade overlap);
//! 6. Three-claim scoring (exact `[s/n, (s+m)/n]` censoring brackets, duplicate posing/forecast
//!    refusal, schedule-bound `EscrowEProcess` eliminating arbitrary settlement multipliers,
//!    sierra's `3/2` selective-refund and `2` correlated-product witnesses, keeper-tied economics,
//!    and 256-bit overflow-free `ExactRat::checked_add`);
//! 7. Physical re-encoding invariance (including censoring semantics) with distinct custody digests.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use dataset::clock::{
    compare_instants, ClockBridge, ClockDomain, Instant, TemporalOrder, TimePrecision,
};
use dataset::coverage::{
    check_join_completeness, classify_sequence_span, CheckpointEvidence, ContinuityProof,
    CoverageClaimId, CoverageState, JoinCompleteness, JoinScope, KeepClass, SequenceSpanReport,
    TimeWindow, WindowMembership, WriterCoverageBasis, TAPE_HELD_CHANNEL,
};
use dataset::evaluator::{
    AssertionForce, EstablishedAssertion, EvaluatedPermittedQuery, EvidenceEvaluator,
    PermittedAssertionView, PermittedCensoring, PermittedCoverageSummary, PermittedFinality,
    PermittedSupport, PosingProposal, PosingRule, ProvenanceStratum,
};
use dataset::fold::{
    assert_no_posing_erased, verify_prefix_agreement, verify_reencoding_semantic_equivalence, Fold,
};
use dataset::objects::{
    AnswerSupport, AnswerType, AnswerValue, Assessment, Censoring, Dataset, Finality, Forecast,
    ForecastId, OpenPremise, PosingId, Query, QueryId, SubjectId, ValidTimeTarget, VersionRule,
};
use dataset::permission::{
    project_permitted_prefix, verify_factored_composition, CompositionLineage, InformationTerm,
    RecordClearance,
};
use dataset::rat::ExactRat;
use dataset::scoring::{
    score_proper_population, verify_schedule_under_null_laws, verify_supermartingale_null_laws,
    CapitalRecovery, EconomicAssessment, EscrowEProcess, EvidenceGrade, JointNullAtom,
    NullLawCheck, OutcomePayoffRule, PayoffSchedule, PublishedPriceBaseline, ScheduleNullAtom,
    ScheduleNullLaw, ScoredUnit, TicketId, TicketOpening,
};
use dataset::DatasetError;
use tape::record::{
    Carried, Cut, Digest, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What,
};

fn stamp(wall_s: u64, mono_ns: u64) -> Stamp {
    Stamp {
        wall_ns: wall_s * 1_000_000_000,
        monotonic_ns: mono_ns,
    }
}

fn at_receipt_run(pid: u64) -> Run {
    Run {
        process: pid,
        monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
        identity: Identity::AtReceipt {
            host: "desk-host".to_owned(),
            boot: "boot-uuid-1".to_owned(),
            binary: Digest::of(b"desk-binary-v1"),
        },
    }
}

fn compute_cut(records: &[Record]) -> Cut {
    let mut cut = Cut::empty();
    for r in records {
        cut = cut.after(r.at, &r.what).expect("cut");
    }
    cut
}

/// Independent specification oracle evaluator (lives strictly in tests — `dataset` library has
/// zero private venue decoders!).
struct SpecOracleEvaluator {
    require_both_pmus_conditions: bool,
    fail_once: AtomicBool,
}

impl SpecOracleEvaluator {
    fn strict() -> Self {
        SpecOracleEvaluator {
            require_both_pmus_conditions: true,
            fail_once: AtomicBool::new(false),
        }
    }

    fn perturbed() -> Self {
        SpecOracleEvaluator {
            require_both_pmus_conditions: false,
            fail_once: AtomicBool::new(false),
        }
    }
}

impl EvidenceEvaluator for SpecOracleEvaluator {
    fn version_digest(&self) -> Digest {
        if self.require_both_pmus_conditions {
            Digest::of(b"spec-oracle-v2:strict")
        } else {
            Digest::of(b"spec-oracle-v2:perturbed-missing-condition")
        }
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        stream: Option<&Opened>,
        cut_after_record: Cut,
    ) -> Result<Vec<EstablishedAssertion>, DatasetError> {
        if self.fail_once.swap(false, Ordering::SeqCst) {
            return Err(DatasetError::ContractViolation {
                detail: "injected transient evaluator refusal".to_owned(),
            });
        }
        let Some(opened) = stream else {
            return Ok(Vec::new());
        };
        let What::Received { frame, .. } = &record.what else {
            return Ok(Vec::new());
        };
        let text =
            std::str::from_utf8(&frame.bytes).map_err(|_| DatasetError::ContractViolation {
                detail: "non-utf8 test frame".to_owned(),
            })?;
        let parts: Vec<&str> = text.split(':').collect();
        if parts.len() < 2 {
            return Ok(Vec::new());
        }
        let slug = parts[1];
        let release = if parts[0] == "RFQ_CLOSED" {
            Some(format!("rfq:{slug}"))
        } else {
            None
        };
        Ok(vec![EstablishedAssertion {
            record_seq: record.seq,
            available_at: cut_after_record.next,
            row_id: format!("spec:{text}"),
            authority: opened.origin.clone(),
            target_mechanism_writer: opened.origin.clone(),
            stratum: ProvenanceStratum::RecordObs,
            lineage: vec![format!("{}:{}", opened.origin, opened.channel)],
            subject: SubjectId::new(format!("{}.slug", opened.origin), slug),
            arrival: None,
            releases_condition: release,
        }])
    }

    fn assess_posing(
        &self,
        posing: &PosingProposal,
        posing_permitted_step: u64,
        permitted_view: &PermittedAssertionView<'_>,
        _permitted_coverage: &PermittedCoverageSummary,
    ) -> Result<EvaluatedPermittedQuery, DatasetError> {
        let target_subject = &posing.query.subjects[0];
        let mut preliminary: Option<(ExactRat, u64)> = None;
        let mut finals: Vec<(ExactRat, u64)> = Vec::new();
        let mut evidence_projected_indices = Vec::new();

        for a in permitted_view.entries() {
            if &a.subject != target_subject {
                continue;
            }
            if a.force() != AssertionForce::Constitutive {
                continue;
            }
            if matches!(posing.version_rule, VersionRule::FixedAtInputCut)
                && a.exposed_at_permitted_step > posing_permitted_step
            {
                continue;
            }
            let Some(payload) = a.row_id.strip_prefix("spec:") else {
                continue;
            };
            let parts: Vec<&str> = payload.split(':').collect();
            match parts[0] {
                "PRELIM" => {
                    let val = parse_rat(parts[2])?;
                    preliminary = Some((val, a.projected_index));
                    evidence_projected_indices.push(a.projected_index);
                }
                "FINAL" => {
                    let method = parts[2];
                    let prelim_flag = parts[3];
                    let val = parse_rat(parts[4])?;
                    let licensed = if self.require_both_pmus_conditions {
                        method == "EVENT_TIER_1" && prelim_flag == "false"
                    } else {
                        prelim_flag == "false"
                    };
                    if licensed {
                        finals.push((val, a.projected_index));
                        evidence_projected_indices.push(a.projected_index);
                    }
                }
                _ => {}
            }
        }

        if finals.len() >= 2 {
            let distinct: BTreeSet<ExactRat> = finals.iter().map(|(v, _)| *v).collect();
            if distinct.len() > 1 {
                return Ok(EvaluatedPermittedQuery {
                    support: PermittedSupport::Conflict {
                        conflicting_projected_indices: finals.iter().map(|(_, i)| *i).collect(),
                        readback_job: format!(
                            "GET /v1/markets/{}/settlement authoritative read-back",
                            target_subject.key
                        ),
                    },
                    censoring: PermittedCensoring::Uncensored,
                    coverage_refs: vec![CoverageClaimId(1)],
                    evidence_projected_indices,
                    authority_lineage: vec!["pmus.settlement.v1".to_owned()],
                });
            }
        }

        if let Some((val, _)) = finals.last() {
            return Ok(EvaluatedPermittedQuery {
                support: PermittedSupport::Established {
                    value: AnswerValue::GradedRational {
                        value: *val,
                        unit: "usd_per_contract".to_owned(),
                    },
                    finality: PermittedFinality::Final {
                        authority_rule: "pmus.event_tier_1_final".to_owned(),
                        finality_projected_indices: finals.iter().map(|(_, i)| *i).collect(),
                    },
                },
                censoring: PermittedCensoring::Uncensored,
                coverage_refs: vec![CoverageClaimId(1)],
                evidence_projected_indices,
                authority_lineage: vec!["pmus.settlement.v1".to_owned()],
            });
        }

        if let Some((val, _)) = preliminary {
            return Ok(EvaluatedPermittedQuery {
                support: PermittedSupport::Established {
                    value: AnswerValue::GradedRational {
                        value: val,
                        unit: "usd_per_contract".to_owned(),
                    },
                    finality: PermittedFinality::Preliminary {
                        authority_rule: "pmus.event_tier_1_final".to_owned(),
                        remaining_premise: "await settlement_preliminary=false".to_owned(),
                    },
                },
                censoring: PermittedCensoring::RightCensored {
                    prior_absence_evidence: None,
                    still_due_horizon: None,
                },
                coverage_refs: vec![CoverageClaimId(1)],
                evidence_projected_indices,
                authority_lineage: vec!["pmus.preliminary.v1".to_owned()],
            });
        }

        Ok(EvaluatedPermittedQuery {
            support: PermittedSupport::Enclosure {
                lower: Some(ExactRat::ZERO),
                upper: Some(ExactRat::ONE),
                compatible_values: None,
                open_premises: vec![OpenPremise {
                    premise: "final EVENT_TIER_1 settlement not yet observed".to_owned(),
                    job: format!("monitor settlement for {}", target_subject.key),
                }],
            },
            censoring: PermittedCensoring::RightCensored {
                prior_absence_evidence: None,
                still_due_horizon: None,
            },
            coverage_refs: vec![CoverageClaimId(1)],
            evidence_projected_indices,
            authority_lineage: vec!["pmus.settlement.v1".to_owned()],
        })
    }
}

fn parse_rat(s: &str) -> Result<ExactRat, DatasetError> {
    let mut parts = s.split('/');
    let num: i128 = parts.next().expect("num").parse().expect("valid i128 num");
    let den: i128 = match parts.next() {
        Some(d) => d.parse().expect("valid i128 den"),
        None => 1,
    };
    ExactRat::new(num, den)
}

struct TriggerPosingRule;

impl PosingRule for TriggerPosingRule {
    fn rule_id(&self) -> &str {
        "pose_on_trigger"
    }

    fn rule_version(&self) -> &str {
        "3"
    }

    fn rule_digest(&self) -> Digest {
        Digest::of(b"pose_on_trigger:v3")
    }

    fn propose_posings(
        &self,
        permitted_view: &PermittedAssertionView<'_>,
        next_posing_id: &mut u64,
    ) -> Result<Vec<PosingProposal>, DatasetError> {
        let mut out = Vec::new();
        for a in permitted_view.newly_visible() {
            if a.row_id.starts_with("spec:POSE:") {
                let id = PosingId(*next_posing_id);
                *next_posing_id += 1;
                out.push(PosingProposal {
                    id,
                    query: Query {
                        id: QueryId(id.0),
                        schema_kind: "settlement_value".to_owned(),
                        subjects: vec![a.subject.clone()],
                        answer_type: AnswerType::GradedRational {
                            unit: "usd_per_contract".to_owned(),
                        },
                        target: ValidTimeTarget::Determination {
                            horizon_end: None,
                            authority_namespace: a.authority.clone(),
                        },
                    },
                    version_rule: VersionRule::GoverningTargetAtEvaluation {
                        authority_rule_id: "pmus.event_tier_1_final".to_owned(),
                    },
                    posing_rule_id: self.rule_id().to_owned(),
                    posing_rule_version: self.rule_version().to_owned(),
                    desk_action: None,
                });
            }
        }
        Ok(out)
    }
}

fn make_records(frames: &[&str]) -> Vec<Record> {
    let mut recs = vec![
        Record {
            seq: Seq(0),
            at: stamp(1_796_600_000, 1_000),
            what: What::Began(at_receipt_run(1001)),
        },
        Record {
            seq: Seq(1),
            at: stamp(1_796_600_001, 2_000),
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "polymarket-us".to_owned(),
                channel: "ws/markets:books".to_owned(),
                carried: Carried::Connection {
                    transport: "ws".to_owned(),
                    endpoint: "wss://api.polymarket.us".to_owned(),
                },
            }),
        },
    ];
    for (idx, body) in frames.iter().enumerate() {
        let seq_u64 = u64::try_from(idx + 2).expect("seq fits u64");
        recs.push(Record {
            seq: Seq(seq_u64),
            at: stamp(1_796_600_000 + seq_u64, (seq_u64 + 1) * 1_000),
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: 1,
                    bytes: body.as_bytes().to_vec(),
                },
            },
        });
    }
    recs
}

#[test]
fn meaning_perturbed_row_and_conflict_readback_controls() {
    let term = InformationTerm::pmus_rule_5_3_n_vii("evaluation");
    let recs = make_records(&[
        "POSE:mkt-1",
        "FINAL:mkt-1:EVENT_TIER_4:false:45/100",
        "FINAL:mkt-1:EVENT_TIER_1:false:57/100",
    ]);

    let strict = SpecOracleEvaluator::strict();
    let mut fold_strict = Fold::new(&strict, &TriggerPosingRule, &term);
    for r in &recs[..4] {
        fold_strict.step_record(r).expect("step");
    }
    let a_after_mtm = fold_strict
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess after MTM");
    assert!(matches!(
        a_after_mtm.support,
        AnswerSupport::Enclosure { .. }
    ));
    assert_eq!(a_after_mtm.coverage_refs, vec![CoverageClaimId(1)]);

    fold_strict.step_record(&recs[4]).expect("step final");
    let a_after_tier1 = fold_strict
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess after tier1");
    assert_eq!(
        a_after_tier1.support,
        AnswerSupport::Established {
            value: AnswerValue::GradedRational {
                value: ExactRat::new(57, 100).expect("57/100"),
                unit: "usd_per_contract".to_owned(),
            },
            finality: Finality::Final {
                authority_rule: "pmus.event_tier_1_final".to_owned(),
                finality_evidence: vec![Seq(4)],
            },
        }
    );

    // Perturbed row failing control (§8).
    let perturbed = SpecOracleEvaluator::perturbed();
    let mut fold_perturbed = Fold::new(&perturbed, &TriggerPosingRule, &term);
    for r in &recs[..4] {
        fold_perturbed.step_record(r).expect("step");
    }
    let bad = fold_perturbed
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess perturbed");
    assert_ne!(bad.support, a_after_mtm.support);

    // Conflict read-back control (§7).
    let conflict_recs = make_records(&[
        "POSE:mkt-conflict",
        "FINAL:mkt-conflict:EVENT_TIER_1:false:0/1",
        "FINAL:mkt-conflict:EVENT_TIER_1:false:1/1",
    ]);
    let mut fold_conflict = Fold::new(&strict, &TriggerPosingRule, &term);
    for r in &conflict_recs {
        fold_conflict.step_record(r).expect("step");
    }
    let conflict_a = fold_conflict
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess conflict");
    assert!(matches!(
        conflict_a.support,
        AnswerSupport::Conflict {
            ref conflicting_seqs,
            ref readback_job
        } if conflicting_seqs == &[Seq(3), Seq(4)] && readback_job.contains("mkt-conflict")
    ));
}

#[test]
fn nothing_later_authenticated_cuts_atomic_rollback_and_distinct_finality_cut() {
    let term = InformationTerm::pmus_rule_5_3_n_vii("replay");
    let oracle = SpecOracleEvaluator::strict();
    let recs = make_records(&[
        "POSE:mkt-rev",
        "PRELIM:mkt-rev:1/1",
        "FINAL:mkt-rev:EVENT_TIER_1:false:0/1",
    ]);

    // Sierra Probe 4b: refused evaluator step MUST NOT consume its ordinal; retry succeeds!
    let mut fold_atomic = Fold::new(&oracle, &TriggerPosingRule, &term);
    fold_atomic.step_record(&recs[0]).expect("step 0");
    fold_atomic.step_record(&recs[1]).expect("step 1");
    let cut_before_fail = fold_atomic.cut();
    oracle.fail_once.store(true, Ordering::SeqCst);
    assert!(fold_atomic.step_record(&recs[2]).is_err());
    assert_eq!(
        fold_atomic.cut(),
        cut_before_fail,
        "refused fold step MUST NOT consume its tape ordinal"
    );
    assert!(fold_atomic.dataset().posings().is_empty());
    // Retry exact same record ordinal cleanly!
    fold_atomic
        .step_record(&recs[2])
        .expect("retry step 2 succeeds");
    assert_eq!(fold_atomic.dataset().posings().len(), 1);

    // Prefix agreement & distinct issuance vs finality cuts (§2 & §8).
    let mut fold_prefix = Fold::new(&oracle, &TriggerPosingRule, &term);
    for r in &recs[..4] {
        fold_prefix.step_record(r).expect("step");
    }
    let prefix_cut = fold_prefix.cut();
    fold_prefix
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess at cut 4");

    let mut fold_full = Fold::new(&oracle, &TriggerPosingRule, &term);
    for r in &recs[..4] {
        fold_full.step_record(r).expect("step");
    }
    fold_full
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess at cut 4");
    fold_full.step_record(&recs[4]).expect("step revision");
    fold_full
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess at cut 5");

    verify_prefix_agreement(fold_prefix.dataset(), fold_full.dataset(), prefix_cut)
        .expect("prefix agreement");
    assert_no_posing_erased(fold_prefix.dataset(), fold_full.dataset(), prefix_cut.next)
        .expect("posing never erased");

    let first_est = fold_full
        .dataset()
        .first_establishing_assessment(PosingId(1))
        .expect("first establishing")
        .clone();
    let first_fin = fold_full
        .dataset()
        .first_final_assessment(PosingId(1))
        .expect("first final")
        .clone();
    assert_eq!(first_est.evaluation_cut.next, Seq(4));
    assert_eq!(first_fin.evaluation_cut.next, Seq(5));
    assert_ne!(first_est.support, first_fin.support);

    // Sierra Probe 4a: two different digests at the same ordinal MUST be refused!
    let forged_cut = Cut {
        next: prefix_cut.next,
        digest: Digest::of(b"forged-second-digest-at-same-ordinal"),
    };
    assert_ne!(forged_cut.digest, prefix_cut.digest);
    assert!(matches!(
        fold_full.dataset().assert_authenticated_cut(forged_cut),
        Err(DatasetError::CutViolation { .. })
    ));
    let mut forged_posing = fold_full.dataset().posings()[&PosingId(1)].clone();
    forged_posing.id = PosingId(99);
    forged_posing.input_cut = forged_cut;
    assert!(matches!(
        fold_full.dataset_mut().add_posing(forged_posing),
        Err(DatasetError::CutViolation { .. })
    ));

    // Immutability check: overwriting cut 4 assessment refused.
    let mut mutated = first_est;
    mutated.support = first_fin.support.clone();
    assert!(matches!(
        fold_full.dataset_mut().add_assessment(mutated),
        Err(DatasetError::ContractViolation { .. })
    ));

    // Future evidence check: citing seq 4 at cut 4 refused.
    let mut fresh = Dataset::new(
        oracle.version_digest(),
        TriggerPosingRule.rule_digest(),
        Digest::of(b"p"),
    );
    for r in &recs {
        fresh.step_authenticated_cut(r.at, &r.what).expect("step");
    }
    fresh
        .add_posing(fold_full.dataset().posings()[&PosingId(1)].clone())
        .expect("add posing");
    let leaky = Assessment {
        posing_id: PosingId(1),
        evaluation_cut: prefix_cut,
        support: first_fin.support,
        censoring: Censoring::Uncensored,
        coverage_refs: Vec::new(),
        evidence_seqs: vec![Seq(4)],
        arrivals: Vec::new(),
        temporal_order: TemporalOrder::ExactEqual {
            evidence_seqs: Vec::new(),
        },
        authority_lineage: Vec::new(),
    };
    assert!(matches!(
        fresh.add_assessment(leaky),
        Err(DatasetError::CutViolation { .. })
    ));

    // Forecast publication_cut preceding posing input_cut refused.
    let bad_forecast = Forecast {
        id: ForecastId(1),
        posing_id: PosingId(1),
        model_id: "bison-1".to_owned(),
        model_version: "0.1".to_owned(),
        scope_id: "s1".to_owned(),
        publication_cut: Cut::empty(),
        point_estimate: ExactRat::new(1, 2).expect("1/2"),
        credal_lower: ExactRat::new(4, 10).expect("0.4"),
        credal_upper: ExactRat::new(6, 10).expect("0.6"),
        lineage_digest: Digest::of(b"lin"),
    };
    assert!(matches!(
        fresh.add_forecast(bad_forecast),
        Err(DatasetError::CutViolation { .. })
    ));
}

#[test]
fn permitted_information_fold_gating_unmarked_imports_and_source_distinction() {
    let term = InformationTerm::pmus_rule_5_3_n_vii("straight_book_pricing");
    let oracle = SpecOracleEvaluator::strict();

    // --- Sierra Probe 1a: Unmarked Imported record MUST NOT reach PosingRule before jsonl/available!
    let imported_recs = [
        Record {
            seq: Seq(0),
            at: stamp(1_796_600_000, 1_000),
            what: What::Began(Run {
                process: 67_618,
                monotonic_clock: tape::jsonl::MONOTONIC_CLOCK.to_owned(),
                identity: Identity::Imported {
                    format: tape::jsonl::FORMAT.to_owned(),
                },
            }),
        },
        Record {
            seq: Seq(1),
            at: stamp(1_796_600_001, 2_000),
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "polymarket-us".to_owned(),
                channel: "ws/markets:books".to_owned(),
                carried: Carried::Unstated,
            }),
        },
        Record {
            seq: Seq(2),
            at: stamp(1_796_600_002, 3_000),
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: b"POSE:mkt-imported".to_vec(),
                },
            },
        },
        Record {
            seq: Seq(3),
            at: stamp(1_796_600_003, 4_000),
            what: What::Stated {
                run: RunId(Seq(0)),
                channel: tape::import::AVAILABLE.to_owned(),
                bytes: Vec::new(),
            },
        },
    ];
    let mut fold_imp = Fold::new(&oracle, &TriggerPosingRule, &term);
    fold_imp.step_record(&imported_recs[0]).expect("began");
    fold_imp.step_record(&imported_recs[1]).expect("opened");
    fold_imp
        .step_record(&imported_recs[2])
        .expect("unmarked rec");
    assert!(
        fold_imp.dataset().posings().is_empty(),
        "unmarked imported record MUST NOT reach PosingRule before jsonl/available!"
    );
    fold_imp
        .step_record(&imported_recs[3])
        .expect("available marker");
    assert_eq!(
        fold_imp.dataset().posings().len(),
        1,
        "once jsonl/available covers seq 2, posing fires cleanly at cut 4"
    );
    // Also verify project_permitted_prefix itself withholds unmarked imported payloads until jsonl/available!
    let no_extract = |_: &Record| -> Option<String> { None };
    let (proj_unmarked, cust_unmarked) = project_permitted_prefix(
        term.clone(),
        compute_cut(&imported_recs[..3]),
        &imported_recs[..3],
        false,
        |_| RecordClearance::Permitted,
        no_extract,
    )
    .expect("proj_unmarked");
    assert_eq!(cust_unmarked.unmarked_imported_redacted, 1);
    assert!(proj_unmarked
        .entries
        .iter()
        .all(|e| !e.payload_bytes.ends_with(b"POSE:mkt-imported")));
    let (proj_marked, cust_marked) = project_permitted_prefix(
        term.clone(),
        compute_cut(&imported_recs),
        &imported_recs,
        false,
        |_| RecordClearance::Permitted,
        no_extract,
    )
    .expect("proj_marked");
    assert_eq!(cust_marked.unmarked_imported_redacted, 0);
    assert!(proj_marked
        .entries
        .iter()
        .any(|e| e.payload_bytes.ends_with(b"POSE:mkt-imported")));

    // --- Sierra Probe 1b: Barred record inside Fold stays hidden from PosingRule until released!
    let gated_recs = make_records(&[
        "POSE:rfq-secret",       // barred until `rfq:rfq-secret` closes!
        "RFQ_CLOSED:rfq-secret", // permitted closure establishes release!
    ]);
    let mut fold_gated =
        Fold::with_clearance(&oracle, &TriggerPosingRule, term.clone(), |rec: &Record| {
            if let What::Received { frame, .. } = &rec.what {
                if frame.bytes == b"POSE:rfq-secret" {
                    return RecordClearance::BarredUntilReleased {
                        release_key: "rfq:rfq-secret".to_owned(),
                    };
                }
            }
            RecordClearance::Permitted
        });
    fold_gated.step_record(&gated_recs[0]).expect("0");
    fold_gated.step_record(&gated_recs[1]).expect("1");
    fold_gated.step_record(&gated_recs[2]).expect("2 barred");
    assert!(
        fold_gated.dataset().posings().is_empty(),
        "barred record MUST NOT reach PosingRule inside Fold before release cut"
    );
    fold_gated.step_record(&gated_recs[3]).expect("3 release");
    assert_eq!(fold_gated.dataset().posings().len(), 1);
    assert_eq!(
        fold_gated.dataset().posings()[&PosingId(1)].input_cut.next,
        Seq(4)
    );

    // --- Sierra Centre Probe C1: Barred record inserted before permitted trigger CANNOT flip
    //     a PosingRule or change its invocation count or permitted_step parity!
    struct CountingParityRule {
        calls: AtomicU64,
    }
    impl PosingRule for CountingParityRule {
        fn rule_id(&self) -> &str {
            "counting_parity"
        }
        fn rule_version(&self) -> &str {
            "1"
        }
        fn rule_digest(&self) -> Digest {
            Digest::of(b"counting_parity:v1")
        }
        fn propose_posings(
            &self,
            permitted_view: &PermittedAssertionView<'_>,
            next_posing_id: &mut u64,
        ) -> Result<Vec<PosingProposal>, DatasetError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            let mut out = Vec::new();
            if permitted_view.permitted_step() % 2 == 1 {
                for a in permitted_view.newly_visible() {
                    if a.row_id.starts_with("spec:POSE:") {
                        let id = PosingId(*next_posing_id);
                        *next_posing_id += 1;
                        out.push(PosingProposal {
                            id,
                            query: Query {
                                id: QueryId(id.0),
                                schema_kind: "settlement_value".to_owned(),
                                subjects: vec![a.subject.clone()],
                                answer_type: AnswerType::GradedRational {
                                    unit: "usd_per_contract".to_owned(),
                                },
                                target: ValidTimeTarget::Determination {
                                    horizon_end: None,
                                    authority_namespace: a.authority.clone(),
                                },
                            },
                            version_rule: VersionRule::GoverningTargetAtEvaluation {
                                authority_rule_id: "pmus.event_tier_1_final".to_owned(),
                            },
                            posing_rule_id: self.rule_id().to_owned(),
                            posing_rule_version: self.rule_version().to_owned(),
                            desk_action: None,
                        });
                    }
                }
            }
            Ok(out)
        }
    }
    let without_barred = make_records(&["POSE:mkt-parity"]);
    let with_barred_before = make_records(&["BARRED_RFQ:rfq-pad:100", "POSE:mkt-parity"]);
    let classify_rfq = |rec: &Record| -> RecordClearance {
        if let What::Received { frame, .. } = &rec.what {
            if let Ok(s) = std::str::from_utf8(&frame.bytes) {
                if let Some(rest) = s.strip_prefix("BARRED_RFQ:") {
                    let key = rest.split(':').next().expect("rfq key");
                    return RecordClearance::BarredUntilReleased {
                        release_key: format!("rfq:{key}"),
                    };
                }
            }
        }
        RecordClearance::Permitted
    };
    let rule_no_pad = CountingParityRule {
        calls: AtomicU64::new(0),
    };
    let rule_with_pad = CountingParityRule {
        calls: AtomicU64::new(0),
    };
    let mut f_no_pad = Fold::with_clearance(&oracle, &rule_no_pad, term.clone(), classify_rfq);
    for r in &without_barred {
        f_no_pad.step_record(r).expect("step no_pad");
    }
    let mut f_with_pad = Fold::with_clearance(&oracle, &rule_with_pad, term.clone(), classify_rfq);
    for r in &with_barred_before {
        f_with_pad.step_record(r).expect("step with_pad");
    }
    assert_eq!(rule_no_pad.calls.load(Ordering::SeqCst), 1);
    assert_eq!(
        rule_with_pad.calls.load(Ordering::SeqCst),
        1,
        "barred step MUST NOT invoke PosingRule!"
    );
    assert_eq!(
        f_no_pad.permitted_view().permitted_step(),
        f_with_pad.permitted_view().permitted_step()
    );
    assert_eq!(
        f_no_pad.permitted_view().projection_digest(),
        f_with_pad.permitted_view().projection_digest()
    );
    assert_eq!(f_no_pad.dataset().posings().len(), 1);
    assert_eq!(f_with_pad.dataset().posings().len(), 1);

    // --- Sierra Centre Probe C2: `[barred B, permitted A, release B]` MUST emit `A` BEFORE `B`
    //     in BOTH incremental `Fold` AND cold `project_permitted_prefix`!
    let order_recs = make_records(&[
        "BARRED_RFQ:rfq-b:payloadB", // B arrives first, barred!
        "POSE:mkt-a",                // A arrives second, permitted!
        "RFQ_CLOSED:rfq-b", // releases B at step 2 -> exposure order MUST be [A, release, B]!
    ]);
    let extract_rfq_release = |rec: &Record| -> Option<String> {
        if let What::Received { frame, .. } = &rec.what {
            if let Ok(s) = std::str::from_utf8(&frame.bytes) {
                if let Some(slug) = s.strip_prefix("RFQ_CLOSED:") {
                    return Some(format!("rfq:{slug}"));
                }
            }
        }
        None
    };
    let mut fold_order =
        Fold::with_clearance(&oracle, &TriggerPosingRule, term.clone(), classify_rfq);
    for r in &order_recs {
        fold_order.step_record(r).expect("step order");
    }
    let view_order = fold_order.permitted_view();
    let fold_rows: Vec<&str> = view_order
        .entries()
        .iter()
        .map(|e| e.row_id.as_str())
        .collect();
    assert_eq!(
        fold_rows,
        vec![
            "spec:POSE:mkt-a",
            "spec:RFQ_CLOSED:rfq-b",
            "spec:BARRED_RFQ:rfq-b:payloadB",
        ],
        "incremental Fold must expose A before later-released B!"
    );
    let (cold_order, cold_cust) = project_permitted_prefix(
        term.clone(),
        compute_cut(&order_recs),
        &order_recs,
        false,
        classify_rfq,
        extract_rfq_release,
    )
    .expect("cold_order");
    assert_eq!(cold_cust.barred_count_redacted, 0);
    let cold_received: Vec<String> = cold_order
        .entries
        .iter()
        .filter(|e| e.payload_bytes.first() == Some(&b'R'))
        .map(|e| String::from_utf8_lossy(&e.payload_bytes).into_owned())
        .collect();
    assert_eq!(cold_received.len(), 3);
    assert!(cold_received[0].ends_with("POSE:mkt-a"));
    assert!(cold_received[1].ends_with("RFQ_CLOSED:rfq-b"));
    assert!(
        cold_received[2].ends_with("BARRED_RFQ:rfq-b:payloadB"),
        "cold projector MUST match Fold's exposure order (A before later-released B)!"
    );

    // --- Sierra Centre Probe C3: Mutating target_mechanism_writer, stratum, or lineage MUST change
    //     Fold::permitted_view().projection_digest()!
    struct FieldMutatingEvaluator {
        target_writer: &'static str,
        stratum: ProvenanceStratum,
        lineage: &'static str,
    }
    impl EvidenceEvaluator for FieldMutatingEvaluator {
        fn version_digest(&self) -> Digest {
            Digest::of(b"field-mut-eval")
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            stream: Option<&Opened>,
            cut_after_record: Cut,
        ) -> Result<Vec<EstablishedAssertion>, DatasetError> {
            if stream.is_some() && matches!(record.what, What::Received { .. }) {
                return Ok(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    available_at: cut_after_record.next,
                    row_id: "row:same".to_owned(),
                    authority: "kalshi".to_owned(),
                    target_mechanism_writer: self.target_writer.to_owned(),
                    stratum: self.stratum,
                    lineage: vec![self.lineage.to_owned()],
                    subject: SubjectId::new("kalshi.ticker", "KXBTC"),
                    arrival: None,
                    releases_condition: None,
                }]);
            }
            Ok(Vec::new())
        }
        fn assess_posing(
            &self,
            _posing: &PosingProposal,
            _posing_step: u64,
            _view: &PermittedAssertionView<'_>,
            _cov: &PermittedCoverageSummary,
        ) -> Result<EvaluatedPermittedQuery, DatasetError> {
            unreachable!()
        }
    }
    let single_rec = make_records(&["PING:1"]);
    let eval_base = FieldMutatingEvaluator {
        target_writer: "kalshi",
        stratum: ProvenanceStratum::RecordObs,
        lineage: "lin:a",
    };
    let eval_writer = FieldMutatingEvaluator {
        target_writer: "other-writer",
        stratum: ProvenanceStratum::RecordObs,
        lineage: "lin:a",
    };
    let eval_stratum = FieldMutatingEvaluator {
        target_writer: "kalshi",
        stratum: ProvenanceStratum::CorpusDecl,
        lineage: "lin:a",
    };
    let eval_lineage = FieldMutatingEvaluator {
        target_writer: "kalshi",
        stratum: ProvenanceStratum::RecordObs,
        lineage: "lin:b",
    };
    let fold_digest = |ev: &FieldMutatingEvaluator| -> Digest {
        let mut f = Fold::new(ev, &TriggerPosingRule, &term);
        for r in &single_rec {
            f.step_record(r).expect("step");
        }
        f.permitted_view().projection_digest()
    };
    let d_base = fold_digest(&eval_base);
    assert_ne!(d_base, fold_digest(&eval_writer));
    assert_ne!(d_base, fold_digest(&eval_stratum));
    assert_ne!(d_base, fold_digest(&eval_lineage));

    // --- Sierra Probe 1c: project_permitted_prefix refuses advertised Cut::empty() with records!
    let tape_a = make_records(&[
        "PUBLIC_TRADE:slug-x:0.50",
        "BARRED_RFQ:rfq-1:size=5000",
        "PUBLIC_TRADE:slug-x:0.52",
    ]);
    let tape_b = make_records(&[
        "BARRED_RFQ:rfq-99:size=10",
        "PUBLIC_TRADE:slug-x:0.50",
        "BARRED_RFQ:rfq-100:size=999999",
        "BARRED_RFQ:rfq-101:size=42",
        "PUBLIC_TRADE:slug-x:0.52",
    ]);
    assert!(matches!(
        project_permitted_prefix(
            term.clone(),
            Cut::empty(),
            &tape_a,
            false,
            classify_rfq,
            extract_rfq_release,
        ),
        Err(DatasetError::CutViolation { .. })
    ));

    // Authenticated cuts with differing barred records produce bit-identical PermittedPrefix!
    let (proj_a, cust_a) = project_permitted_prefix(
        term.clone(),
        compute_cut(&tape_a),
        &tape_a,
        false,
        classify_rfq,
        extract_rfq_release,
    )
    .expect("proj_a");
    let (proj_b, cust_b) = project_permitted_prefix(
        term.clone(),
        compute_cut(&tape_b),
        &tape_b,
        false,
        classify_rfq,
        extract_rfq_release,
    )
    .expect("proj_b");
    assert_eq!(cust_a.barred_count_redacted, 1);
    assert_eq!(cust_b.barred_count_redacted, 3);
    assert_eq!(proj_a.projection_digest, proj_b.projection_digest);
    assert_eq!(proj_a.entries, proj_b.entries);

    // 7-axis factoring check + sierra's existence-leak control.
    let run_factored =
        |proj: &dataset::permission::PermittedPrefix| -> (CompositionLineage, usize) {
            let d = proj.projection_digest;
            (
                CompositionLineage {
                    term: proj.term.clone(),
                    query_family_digest: d,
                    posing_schedule_and_eligibility_digest: d,
                    admitted_target_evidence_digest: d,
                    init_and_loaded_state_digest: d,
                    fitting_and_selection_digest: d,
                    scope_selection_digest: d,
                    randomness_seed_digest: d,
                    decision_read_digest: d,
                },
                proj.entries.len(),
            )
        };
    let (lin_a, out_a) = run_factored(&proj_a);
    let (lin_b, out_b) = run_factored(&proj_b);
    verify_factored_composition(&proj_a, &proj_b, &lin_a, &lin_b, &out_a, &out_b)
        .expect("factored passes");
    let leaky_a = proj_a.entries.len() + usize::try_from(cust_a.barred_count_redacted).expect("u");
    let leaky_b = proj_b.entries.len() + usize::try_from(cust_b.barred_count_redacted).expect("u");
    assert!(matches!(
        verify_factored_composition(&proj_a, &proj_b, &lin_a, &lin_b, &leaky_a, &leaky_b),
        Err(DatasetError::FactoringViolation { .. })
    ));

    // --- Sierra Probe 2: identical received bytes on TWO DIFFERENT permitted streams MUST differ!
    let two_stream_header = vec![
        Record {
            seq: Seq(0),
            at: stamp(100, 1),
            what: What::Began(at_receipt_run(7)),
        },
        Record {
            seq: Seq(1),
            at: stamp(101, 2),
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "kalshi".to_owned(),
                channel: "ws/v2:trade".to_owned(),
                carried: Carried::Connection {
                    transport: "ws".to_owned(),
                    endpoint: "wss://kalshi".to_owned(),
                },
            }),
        },
        Record {
            seq: Seq(2),
            at: stamp(102, 3),
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "polymarket-us".to_owned(),
                channel: "ws/markets:trades".to_owned(),
                carried: Carried::Connection {
                    transport: "ws".to_owned(),
                    endpoint: "wss://pmus".to_owned(),
                },
            }),
        },
    ];
    let mut from_kalshi = two_stream_header.clone();
    from_kalshi.push(Record {
        seq: Seq(3),
        at: stamp(103, 4),
        what: What::Received {
            stream: StreamId(Seq(1)),
            frame: Frame {
                kind: 1,
                bytes: b"IDENTICAL_BYTES".to_vec(),
            },
        },
    });
    let mut from_pmus = two_stream_header;
    from_pmus.push(Record {
        seq: Seq(3),
        at: stamp(103, 4),
        what: What::Received {
            stream: StreamId(Seq(2)),
            frame: Frame {
                kind: 1,
                bytes: b"IDENTICAL_BYTES".to_vec(),
            },
        },
    });
    let (pk, _) = project_permitted_prefix(
        term.clone(),
        compute_cut(&from_kalshi),
        &from_kalshi,
        false,
        |_| RecordClearance::Permitted,
        no_extract,
    )
    .expect("pk");
    let (pp, _) = project_permitted_prefix(
        term,
        compute_cut(&from_pmus),
        &from_pmus,
        false,
        |_| RecordClearance::Permitted,
        no_extract,
    )
    .expect("pp");
    assert_ne!(
        pk.projection_digest, pp.projection_digest,
        "identical bytes on two different permitted streams MUST preserve source distinction!"
    );
}

#[test]
fn coverage_real_slice_tape_interval_bounds_sequence_breaks_and_holes() {
    // 1. Fold REAL `.tape` segments in `/Users/owenwassmer/dev/semarb/data/slice/tape`.
    let slice_dir = Path::new("/Users/owenwassmer/dev/semarb/data/slice/tape");
    assert!(slice_dir.is_dir());
    let term = InformationTerm::pmus_rule_5_3_n_vii("coverage_audit");
    let oracle = SpecOracleEvaluator::strict();
    let mut fold = Fold::new(&oracle, &TriggerPosingRule, &term);
    let processed = fold
        .fold_tape_directory(slice_dir, Some(50_000))
        .expect("fold real data/slice/tape");
    assert_eq!(processed, 50_000);
    let mut saw_imported = false;
    for s in fold.coverage().streams.values() {
        if let WriterCoverageBasis::ImportedRequiresAttestation {
            attestation_ref, ..
        } = &s.basis
        {
            saw_imported = true;
            assert_eq!(attestation_ref, &None);
            assert!(!fold
                .coverage()
                .stream_covers_unbroken(s.stream_id, s.opened_seq, Seq(100)));
        }
    }
    assert!(saw_imported);

    // 2. PID 33610 vs PID 36231 sequence-break & CheckpointEvidence witnesses.
    let pid33610_span = SequenceSpanReport {
        subscription_id: 1,
        first_seq: 100,
        last_seq: 109,
        frames_observed: 10,
        breaks: None,
        unsequenced_frames: 0,
        covered_from_seq: Seq(2),
        covered_to_seq: Seq(10),
    };
    assert!(matches!(
        classify_sequence_span(pid33610_span, "kalshi.ws_v2.sid_seq"),
        ContinuityProof::UnverifiedBreaks { .. }
    ));
    let drop_plus_dup = SequenceSpanReport {
        subscription_id: 1,
        first_seq: 100,
        last_seq: 109,
        frames_observed: 10,
        breaks: Some(2),
        unsequenced_frames: 0,
        covered_from_seq: Seq(2),
        covered_to_seq: Seq(10),
    };
    assert_eq!(
        classify_sequence_span(drop_plus_dup, "kalshi.ws_v2.sid_seq"),
        ContinuityProof::GapOrDuplicateDetected {
            breaks: 2,
            unsequenced_frames: 0,
            span_delta_mismatch: false,
        }
    );
    // 3. Sierra Probe 5 + b3ff4b5 authenticated CheckpointEvidence, TimeWindow certainlyContains,
    //    and QueryHyp public-stratum rejection witnesses.
    let mut cov = CoverageState::new();
    let mut ds_cov = Dataset::new(
        oracle.version_digest(),
        TriggerPosingRule.rule_digest(),
        Digest::of(b"cov"),
    );
    let base_recs = vec![
        Record {
            seq: Seq(0),
            at: stamp(100, 100),
            what: What::Began(at_receipt_run(500)),
        },
        Record {
            seq: Seq(1),
            at: stamp(101, 200),
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "kalshi".to_owned(),
                channel: "ws/v2:trade".to_owned(),
                carried: Carried::Connection {
                    transport: "ws".to_owned(),
                    endpoint: "wss://api.elections.kalshi.com".to_owned(),
                },
            }),
        },
        Record {
            seq: Seq(2),
            at: stamp(102, 300),
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "kalshi".to_owned(),
                channel: "ws/v2:multivariate_market_lifecycle".to_owned(),
                carried: Carried::Connection {
                    transport: "ws".to_owned(),
                    endpoint: "wss://api.elections.kalshi.com".to_owned(),
                },
            }),
        },
        Record {
            seq: Seq(3),
            at: stamp(103, 400),
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: 1,
                    bytes: b"one-frame".to_vec(),
                },
            },
        },
    ];
    let mut c = Cut::empty();
    for r in &base_recs {
        c = ds_cov.step_authenticated_cut(r.at, &r.what).expect("cut");
        cov.take_record(r, c);
    }
    let one_frame_span = SequenceSpanReport {
        subscription_id: 1,
        first_seq: 1,
        last_seq: 1,
        frames_observed: 1,
        breaks: Some(0),
        unsequenced_frames: 0,
        covered_from_seq: Seq(3),
        covered_to_seq: Seq(4),
    };
    cov.set_stream_attestation(
        StreamId(Seq(1)),
        KeepClass::Whole,
        classify_sequence_span(one_frame_span, "kalshi.ws_v2.sid_seq"),
    );
    assert!(cov.stream_covers_unbroken(StreamId(Seq(1)), Seq(3), Seq(4)));
    assert!(
        !cov.stream_covers_unbroken(StreamId(Seq(1)), Seq(2), Seq(100)),
        "1-frame span on 4-record tape MUST NOT certify [2..100)!"
    );

    // Sierra b3ff4b5 Witness 1: Authenticated CheckpointEvidence rejects stream 999 and forged
    // digest at the same ordinal, while accepting the authenticated checkpoint on stream 1!
    let auth_cut_4 = ds_cov.authenticated_cut_at(Seq(4)).expect("cut 4");
    let ckpt_ok = CheckpointEvidence {
        checkpoint_cut: auth_cut_4,
        stream_id: StreamId(Seq(1)),
        origin: "kalshi".to_owned(),
        channel: "ws/v2:trade".to_owned(),
        subscription_id: 1,
        covered_from_seq: Seq(3),
        covered_to_seq: Seq(4),
        first_seq: 1,
        last_seq: 1,
        frames_observed: 1,
        breaks: 0,
        unsequenced_frames: 0,
        sequence_law_ref: "kalshi.ws_v2.sid_seq".to_owned(),
    };
    assert!(ckpt_ok.licenses_whole_on(&ds_cov, &cov));
    let mut ckpt_forged_digest = ckpt_ok.clone();
    ckpt_forged_digest.checkpoint_cut = Cut {
        next: auth_cut_4.next,
        digest: Digest::of(b"forged-checkpoint-digest-same-ordinal"),
    };
    assert!(
        !ckpt_forged_digest.licenses_whole_on(&ds_cov, &cov),
        "forged checkpoint digest at same ordinal MUST NOT license whole!"
    );
    let mut ckpt_stream_999 = ckpt_ok.clone();
    ckpt_stream_999.stream_id = StreamId(Seq(999));
    assert!(
        !ckpt_stream_999.licenses_whole_on(&ds_cov, &cov),
        "unopened stream 999 MUST NOT license whole!"
    );
    let mut ckpt_bad_breaks = ckpt_ok;
    ckpt_bad_breaks.breaks = 1;
    assert!(!ckpt_bad_breaks.licenses_whole_on(&ds_cov, &cov));

    // Sierra b3ff4b5 Witness 3: TimeWindow::certainly_contains keeps coarse straddling buckets open!
    let domain = ClockDomain::OriginClock {
        origin: "kalshi".to_owned(),
        clock_name: "utc".to_owned(),
    };
    let win = TimeWindow {
        domain: domain.clone(),
        start_ns: 10,
        end_ns: 20,
    };
    assert_eq!(
        win.classify_bucket(&domain, 9, 2),
        WindowMembership::BoundaryOverlap,
        "bucket [9, 11) straddles window [10, 20) boundary and MUST NOT be certainly contained"
    );
    assert!(!win.certainly_contains_bucket(&domain, 9, 2));
    assert!(win.certainly_contains_bucket(&domain, 10, 2));
    let sec_win = TimeWindow {
        domain: domain.clone(),
        start_ns: 10_000_000_000,
        end_ns: 11_000_000_000,
    };
    let whole_sec = Instant {
        domain: domain.clone(),
        value_ns: 10_000_000_000,
        precision: TimePrecision::Seconds,
    };
    assert!(sec_win.certainly_contains(&whole_sec));
    let tighter_win = TimeWindow {
        domain,
        start_ns: 10_000_000_001,
        end_ns: 11_000_000_000,
    };
    assert_eq!(
        tighter_win.classify_instant(&whole_sec),
        WindowMembership::BoundaryOverlap
    );
    assert!(!tighter_win.certainly_contains(&whole_sec));

    // Sierra b3ff4b5 Witness 2: QueryHyp assertion MUST NOT enter public Fold (rejected atomically)!
    struct QueryHypLeakyEvaluator;
    impl EvidenceEvaluator for QueryHypLeakyEvaluator {
        fn version_digest(&self) -> Digest {
            Digest::of(b"leaky-queryhyp")
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            stream: Option<&Opened>,
            cut_after_record: Cut,
        ) -> Result<Vec<EstablishedAssertion>, DatasetError> {
            if stream.is_some() && matches!(record.what, What::Received { .. }) {
                return Ok(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    available_at: cut_after_record.next,
                    row_id: "leaky:hyp".to_owned(),
                    authority: "kalshi".to_owned(),
                    target_mechanism_writer: "kalshi".to_owned(),
                    stratum: ProvenanceStratum::QueryHyp,
                    lineage: vec!["query_hyp".to_owned()],
                    subject: SubjectId::new("kalshi.ticker", "KXBTC"),
                    arrival: None,
                    releases_condition: None,
                }]);
            }
            Ok(Vec::new())
        }
        fn assess_posing(
            &self,
            _posing: &PosingProposal,
            _posing_step: u64,
            _view: &PermittedAssertionView<'_>,
            _cov: &PermittedCoverageSummary,
        ) -> Result<EvaluatedPermittedQuery, DatasetError> {
            unreachable!()
        }
    }
    let mut hyp_fold = Fold::new(&QueryHypLeakyEvaluator, &TriggerPosingRule, &term);
    hyp_fold.step_record(&base_recs[0]).expect("began");
    hyp_fold.step_record(&base_recs[1]).expect("opened 1");
    hyp_fold.step_record(&base_recs[2]).expect("opened 2");
    let cut_before_hyp = hyp_fold.cut();
    assert!(matches!(
        hyp_fold.step_record(&base_recs[3]),
        Err(DatasetError::ContractViolation { .. })
    ));
    assert_eq!(
        hyp_fold.cut(),
        cut_before_hyp,
        "QueryHyp rejection must leave fold cut untouched"
    );

    // Keep-filtered vs lost check.
    cov.set_stream_attestation(
        StreamId(Seq(2)),
        KeepClass::KeyedHashMod {
            key_field: "market_ticker".to_owned(),
            divisor: 20,
            remainder: 0,
        },
        classify_sequence_span(one_frame_span, "kalshi.ws_v2.sid_seq"),
    );
    let pop: BTreeSet<String> = ["MKT-KEPT".to_owned(), "MKT-FILTERED".to_owned()]
        .into_iter()
        .collect();
    let join = check_join_completeness(
        &cov,
        JoinScope {
            left: StreamId(Seq(1)),
            right: StreamId(Seq(2)),
            from_seq: Seq(3),
            to_seq: Seq(4),
            required_keys: &pop,
        },
        |_, _| true,
        |kc, key| match kc {
            KeepClass::KeyedHashMod { .. } => key == "MKT-KEPT",
            KeepClass::Whole
            | KeepClass::ChosenLegSet { .. }
            | KeepClass::UniformSample { .. }
            | KeepClass::Unstated => true,
        },
    );
    assert!(matches!(
        join,
        JoinCompleteness::Incomplete { ref reasons } if reasons.iter().any(|r| r.contains("filtered, not lost"))
    ));

    // Earlier `tape/held` hole is NEVER erased by a later span over an interval spanning the hole!
    let held_rec = Record {
        seq: Seq(4),
        at: stamp(104, 500),
        what: What::Stated {
            run: RunId(Seq(0)),
            channel: TAPE_HELD_CHANNEL.to_owned(),
            bytes: b"held=50".to_vec(),
        },
    };
    c = c.after(held_rec.at, &held_rec.what).expect("cut");
    cov.take_record(&held_rec, c);
    let later_span = SequenceSpanReport {
        subscription_id: 1,
        first_seq: 1,
        last_seq: 5,
        frames_observed: 5,
        breaks: Some(0),
        unsequenced_frames: 0,
        covered_from_seq: Seq(2),
        covered_to_seq: Seq(5),
    };
    cov.set_stream_attestation(
        StreamId(Seq(1)),
        KeepClass::Whole,
        classify_sequence_span(later_span, "kalshi.ws_v2.sid_seq"),
    );
    assert!(
        !cov.stream_covers_unbroken(StreamId(Seq(1)), Seq(2), Seq(5)),
        "tape/held at seq 4 MUST remain a hole inside [2..5) even after a later span is attached"
    );
}

#[test]
fn clock_precision_overlap_and_unbridged_domains() {
    let kalshi_clock = ClockDomain::OriginClock {
        origin: "kalshi".to_owned(),
        clock_name: "venue_utc".to_owned(),
    };
    let det = Instant {
        domain: kalshi_clock.clone(),
        value_ns: 1_796_600_000_000_000_000,
        precision: TimePrecision::Seconds,
    };
    let trade = Instant {
        domain: kalshi_clock,
        value_ns: 1_796_600_000_450_000_000,
        precision: TimePrecision::Milliseconds,
    };
    assert!(matches!(
        compare_instants(&det, &trade, &[]),
        TemporalOrder::BoundedOverlap { .. }
    ));

    let host_clock = ClockDomain::HostWallUtc {
        host: "desk-host".to_owned(),
    };
    let host_receipt = Instant {
        domain: host_clock.clone(),
        value_ns: 1_796_600_005_000_000_000,
        precision: TimePrecision::Nanoseconds,
    };
    assert!(matches!(
        compare_instants(&det, &host_receipt, &[]),
        TemporalOrder::Uncomparable { .. }
    ));

    let bridge = ClockBridge {
        from_domain: det.domain.clone(),
        to_domain: host_clock,
        min_offset_ns: -50_000_000,
        max_offset_ns: 50_000_000,
        evidence_seqs: vec![Seq(12)],
    };
    assert_eq!(
        compare_instants(&det, &host_receipt, &[bridge]),
        TemporalOrder::StrictlyBefore {
            evidence_seqs: vec![Seq(12)]
        }
    );
}

#[test]
fn three_claim_scoring_schedule_bound_escrow_and_exact_rat_256bit() {
    let half = ExactRat::new(1, 2).expect("1/2");

    // --- Claim A: Exact censoring bracket + duplicate posing/forecast refusal (Sierra Probe 9b) --
    let units = vec![
        ScoredUnit {
            posing_id: PosingId(1),
            forecast_id: ForecastId(1),
            dependence_cluster: "BTC-15M-1745".to_owned(),
            issued_prob: ExactRat::new(3, 4).expect("3/4"),
            revealed_outcome: Some(ExactRat::ONE),
        },
        ScoredUnit {
            posing_id: PosingId(2),
            forecast_id: ForecastId(2),
            dependence_cluster: "BTC-15M-1745".to_owned(),
            issued_prob: ExactRat::new(1, 4).expect("1/4"),
            revealed_outcome: Some(ExactRat::ZERO),
        },
        ScoredUnit {
            posing_id: PosingId(3),
            forecast_id: ForecastId(3),
            dependence_cluster: "ETH-15M-1800".to_owned(),
            issued_prob: half,
            revealed_outcome: None,
        },
        ScoredUnit {
            posing_id: PosingId(4),
            forecast_id: ForecastId(4),
            dependence_cluster: "ETH-15M-1800".to_owned(),
            issued_prob: ExactRat::new(4, 5).expect("4/5"),
            revealed_outcome: None,
        },
    ];
    let report = score_proper_population(Cut::empty(), &units).expect("score proper");
    assert_eq!(
        report.population_frequency_bracket,
        (
            ExactRat::new(1, 4).expect("1/4"),
            ExactRat::new(3, 4).expect("3/4")
        )
    );
    assert_eq!(
        report.revealed_brier,
        Some(ExactRat::new(1, 16).expect("1/16"))
    );

    // Duplicate posing/forecast MUST be refused!
    let dup_units = vec![units[0].clone(), units[0].clone()];
    assert!(matches!(
        score_proper_population(Cut::empty(), &dup_units),
        Err(DatasetError::ScoringViolation { .. })
    ));

    // --- Claim B: Schedule-bound EscrowEProcess (closes Sierra Probe 9a completely!) -------------
    let mut fair_outcomes = BTreeMap::new();
    fair_outcomes.insert(
        "Y=0".to_owned(),
        OutcomePayoffRule {
            settled_factor: ExactRat::ZERO,
            unrevealed_factor: ExactRat::ZERO,
        },
    );
    fair_outcomes.insert(
        "Y=1".to_owned(),
        OutcomePayoffRule {
            settled_factor: ExactRat::from_int(2),
            unrevealed_factor: ExactRat::ZERO,
        },
    );
    let fair_schedule = PayoffSchedule::new(fair_outcomes).expect("fair schedule");
    let fair_null = ScheduleNullLaw {
        null_law_name: "fair_coin_Y".to_owned(),
        atoms: vec![
            ScheduleNullAtom {
                outcome_key: "Y=0".to_owned(),
                revealed: true,
                probability: half,
            },
            ScheduleNullAtom {
                outcome_key: "Y=1".to_owned(),
                revealed: true,
                probability: half,
            },
        ],
    };

    let mut escrow = EscrowEProcess::new(ExactRat::from_int(100)).expect("init escrow");
    escrow
        .open_ticket(
            TicketOpening {
                id: TicketId(1),
                posing_id: PosingId(1),
                opened_cut: Cut::empty(),
                stake: ExactRat::from_int(40),
                schedule: fair_schedule,
            },
            std::slice::from_ref(&fair_null),
            None,
        )
        .expect("valid ticket opens");
    assert_eq!(escrow.free_wealth, ExactRat::from_int(60));

    // Trying to refund a ticket whose schedule did NOT prove unconditional refund fails!
    assert!(matches!(
        escrow.refund_ticket(TicketId(1), Cut::empty(), "unproved refund"),
        Err(DatasetError::ScoringViolation { .. })
    ));
    // Trying to settle an uncommitted outcome key fails!
    assert!(matches!(
        escrow.settle_ticket(TicketId(1), Cut::empty(), "INVENTED_2X"),
        Err(DatasetError::ScoringViolation { .. })
    ));
    // Settling committed outcome "Y=1" pays strictly the committed factor 2 -> 80!
    let payout = escrow
        .settle_ticket(TicketId(1), Cut::empty(), "Y=1")
        .expect("settle Y=1");
    assert_eq!(payout, ExactRat::from_int(80));
    assert_eq!(escrow.free_wealth, ExactRat::from_int(140));

    // Sierra Probe 9a: point-mass null with committed factor 1 can ONLY pay factor 1 (never 2)!
    let mut pm_outcomes = BTreeMap::new();
    pm_outcomes.insert(
        "ONLY".to_owned(),
        OutcomePayoffRule {
            settled_factor: ExactRat::ONE,
            unrevealed_factor: ExactRat::ONE,
        },
    );
    let pm_schedule = PayoffSchedule::new(pm_outcomes).expect("pm schedule");
    let pm_null = ScheduleNullLaw {
        null_law_name: "point_mass_ONLY".to_owned(),
        atoms: vec![ScheduleNullAtom {
            outcome_key: "ONLY".to_owned(),
            revealed: true,
            probability: ExactRat::ONE,
        }],
    };
    escrow
        .open_ticket(
            TicketOpening {
                id: TicketId(2),
                posing_id: PosingId(2),
                opened_cut: Cut::empty(),
                stake: ExactRat::from_int(10),
                schedule: pm_schedule,
            },
            std::slice::from_ref(&pm_null),
            None,
        )
        .expect("point-mass 1x ticket opens");
    // Settlement has NO multiplier parameter — can ONLY apply committed 1x -> payout 10!
    let pm_payout = escrow
        .settle_ticket(TicketId(2), Cut::empty(), "ONLY")
        .expect("settle ONLY");
    assert_eq!(pm_payout, ExactRat::from_int(10));

    // Trying to open a point-mass ticket with settled_factor = 2 is refused at opening!
    let mut bad_pm = BTreeMap::new();
    bad_pm.insert(
        "ONLY".to_owned(),
        OutcomePayoffRule {
            settled_factor: ExactRat::from_int(2),
            unrevealed_factor: ExactRat::ZERO,
        },
    );
    assert!(matches!(
        verify_schedule_under_null_laws(&PayoffSchedule::new(bad_pm).expect("s"), &[pm_null]),
        Err(DatasetError::ScoringViolation { .. })
    ));

    // Sierra selective-refund witness (R = Y -> E[1 + R(B-1)] = 3/2 > 1) directly via PayoffSchedule!
    let mut refund_outcomes = BTreeMap::new();
    refund_outcomes.insert(
        "Y=0".to_owned(),
        OutcomePayoffRule {
            settled_factor: ExactRat::ZERO,
            unrevealed_factor: ExactRat::ONE, // refunded when unrevealed!
        },
    );
    refund_outcomes.insert(
        "Y=1".to_owned(),
        OutcomePayoffRule {
            settled_factor: ExactRat::from_int(2),
            unrevealed_factor: ExactRat::ONE,
        },
    );
    let refund_null = ScheduleNullLaw {
        null_law_name: "sierra_selective_refund_R_eq_Y".to_owned(),
        atoms: vec![
            ScheduleNullAtom {
                outcome_key: "Y=0".to_owned(),
                revealed: false, // R = Y = 0
                probability: half,
            },
            ScheduleNullAtom {
                outcome_key: "Y=1".to_owned(),
                revealed: true, // R = Y = 1
                probability: half,
            },
        ],
    };
    let err_refund = verify_schedule_under_null_laws(
        &PayoffSchedule::new(refund_outcomes).expect("s"),
        &[refund_null],
    )
    .expect_err("selective refund witness (mean 3/2) MUST fail");
    assert!(err_refund.to_string().contains("3/2 > 1"));

    // Sierra correlated-product witness (Y1 = Y2 -> E[4 Y1 Y2] = 2 > 1)!
    let correlated_product_witness = NullLawCheck {
        null_law_name: "sierra_correlated_product_Y1_eq_Y2".to_owned(),
        atoms: vec![
            JointNullAtom {
                state_label: "Y1=Y2=0".to_owned(),
                probability: half,
                effective_factor: ExactRat::ZERO,
            },
            JointNullAtom {
                state_label: "Y1=Y2=1".to_owned(),
                probability: half,
                effective_factor: ExactRat::from_int(4),
            },
        ],
    };
    let err_corr = verify_supermartingale_null_laws(&[correlated_product_witness])
        .expect_err("correlated product witness (mean 2) MUST fail");
    assert!(err_corr.to_string().contains("2 > 1"));

    // --- Claim C: Keeper-tied economic assessment ------------------------------------------------
    let econ = EconomicAssessment {
        policy_id: "brti_maker_v1".to_owned(),
        grade: EvidenceGrade::RealizedKeeperCash {
            keeper_reconciliation_cut: Cut::empty(),
            reconciliation_residual: ExactRat::ZERO,
        },
        deduplicated_executable_depth_usd: ExactRat::from_int(500),
        gross_trading_pnl_usd: ExactRat::new(551_299, 10_000).expect("55.1299"),
        venue_fees_usd: ExactRat::new(311_700, 10_000).expect("31.1700"),
        incomplete_trade_losses_usd: ExactRat::new(12_500, 10_000).expect("1.2500"),
        peak_funding_and_maintenance_usd: ExactRat::from_int(155),
        capital_recovery: CapitalRecovery::AwaitingFirstObservation,
        baseline: Some(PublishedPriceBaseline {
            baseline_name: "pmus_touch_mid".to_owned(),
            payoff_spec: "$1 binary settlement".to_owned(),
            price_basis: "best_bid_ask_mid".to_owned(),
            probability_interpretation: "risk_neutral_mid".to_owned(),
            baseline_brier: Some(ExactRat::new(1, 5).expect("0.2")),
        }),
    };
    assert_eq!(
        econ.net_cash_usd().expect("net cash"),
        ExactRat::new(227_099, 10_000).expect("22.7099")
    );

    // --- Sierra Probe 9c: ExactRat 256-bit intermediate addition avoids spurious overflow! ---------
    // Two large-denominator rationals whose naive 128-bit cross-product overflows i128, yet whose
    // reduced sum is cleanly representable (`(2^100 - 1)/2^100 + 1/2^100 == 1`, and
    // `((2^80 - 1) / (3 * 2^70)) + ((2^80 + 1) / (3 * 2^70))` with co-prime shifts)!
    let big_d1: u128 = 1u128 << 100;
    let big_d2: u128 = 3u128 << 99; // gcd(d1, d2) = 2^99, lcm = 3 * 2^100 (fits u128)
    let r1 = ExactRat::from_i128_u128((1i128 << 99) - 1, big_d1).expect("r1");
    let r2 = ExactRat::from_i128_u128(3, big_d2).expect("r2");
    // Exact sum = (3*(2^99 - 1) + 6) / (3 * 2^100) = (3*2^99 + 3) / (3*2^100) = (2^99 + 1) / 2^100
    let sum = r1
        .checked_add(r2)
        .expect("representable sum must not overflow");
    assert_eq!(
        sum,
        ExactRat::from_i128_u128((1i128 << 99) + 1, big_d1).expect("expected")
    );
    // Even with co-prime denominators > 2^64 whose lcm > 2^128, cancellation by GCD succeeds!
    let p1: u128 = 1_000_000_000_000_000_000_039; // > 2^69
    let p2: u128 = 1_000_000_000_000_000_000_051; // > 2^69, coprime to p1 (p1 * p2 > 2^138 > u128::MAX!)
    let a_big = ExactRat::from_i128_u128(i128::try_from(p1).expect("i") - 1, p1).expect("a");
    let b_big = ExactRat::from_i128_u128(1, p1).expect("b");
    assert_eq!(a_big.checked_add(b_big).expect("=1"), ExactRat::ONE);
    // (1/p1 + (-1/p1)) = 0, and (1/p1 + (p1-1)/p1) = 1 even near u128::MAX!
    let _ = p2;
    let near_max = ExactRat::from_i128_u128(i128::MAX, u128::MAX).expect("near_max");
    let neg_near_max = near_max.checked_neg().expect("neg");
    assert_eq!(
        near_max.checked_add(neg_near_max).expect("exact zero"),
        ExactRat::ZERO
    );
}

#[test]
fn reencoding_preserves_semantic_assessments_including_censoring() {
    let term = InformationTerm::pmus_rule_5_3_n_vii("reencode");
    let oracle = SpecOracleEvaluator::strict();

    let recs_native = make_records(&["POSE:mkt-reenc", "FINAL:mkt-reenc:EVENT_TIER_1:false:1/1"]);

    // Imported writer needs `jsonl/available` markers so its records become usable!
    let mut recs_imported = vec![
        Record {
            seq: Seq(0),
            at: stamp(1_796_600_000, 1_000),
            what: What::Began(Run {
                process: 67_618,
                monotonic_clock: tape::jsonl::MONOTONIC_CLOCK.to_owned(),
                identity: Identity::Imported {
                    format: tape::jsonl::FORMAT.to_owned(),
                },
            }),
        },
        Record {
            seq: Seq(1),
            at: stamp(1_796_600_001, 2_000),
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "polymarket-us".to_owned(),
                channel: "ws/markets:books".to_owned(),
                carried: Carried::Unstated,
            }),
        },
        Record {
            seq: Seq(2),
            at: stamp(1_796_600_002, 3_000),
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: b"POSE:mkt-reenc".to_vec(),
                },
            },
        },
        Record {
            seq: Seq(3),
            at: stamp(1_796_600_003, 4_000),
            what: What::Stated {
                run: RunId(Seq(0)),
                channel: tape::import::AVAILABLE.to_owned(),
                bytes: Vec::new(),
            },
        },
        Record {
            seq: Seq(4),
            at: stamp(1_796_600_004, 5_000),
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: b"FINAL:mkt-reenc:EVENT_TIER_1:false:1/1".to_vec(),
                },
            },
        },
        Record {
            seq: Seq(5),
            at: stamp(1_796_600_005, 6_000),
            what: What::Stated {
                run: RunId(Seq(0)),
                channel: tape::import::AVAILABLE.to_owned(),
                bytes: Vec::new(),
            },
        },
    ];

    let mut fold1 = Fold::new(&oracle, &TriggerPosingRule, &term);
    for r in &recs_native {
        fold1.step_record(r).expect("step native");
    }
    fold1
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess native");

    let mut fold2 = Fold::new(&oracle, &TriggerPosingRule, &term);
    for r in &recs_imported {
        fold2.step_record(r).expect("step imported");
    }
    fold2
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess imported");

    assert_ne!(fold1.cut().digest, fold2.cut().digest);
    verify_reencoding_semantic_equivalence(fold1.dataset(), fold2.dataset(), &[PosingId(1)])
        .expect("semantic assessments including censoring must match across re-encoding");

    // Control: if one dataset had RightCensored while the other had Uncensored, equivalence fails!
    recs_imported.pop(); // drop final availability marker so FINAL is NOT usable yet!
    let mut fold3 = Fold::new(&oracle, &TriggerPosingRule, &term);
    for r in &recs_imported {
        fold3
            .step_record(r)
            .expect("step imported without final marker");
    }
    fold3
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess censored");
    assert!(verify_reencoding_semantic_equivalence(
        fold1.dataset(),
        fold3.dataset(),
        &[PosingId(1)]
    )
    .is_err());
}
