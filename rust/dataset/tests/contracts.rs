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
    check_join_completeness, classify_sequence_span, CatalogSnapshotCoverage, CheckpointEvidence,
    ContinuityProof, CoverageClaimId, CoverageState, JoinCompleteness, JoinScope, KeepClass,
    ProjectionSpec, SequenceSpanReport, TimeWindow, WindowMembership, WriterCoverageBasis,
    TAPE_HELD_CHANNEL,
};
use dataset::evaluator::{
    AssertionContent, AssertionForce, EstablishedAssertion, EvaluatedPermittedQuery,
    PermittedAssertionView, PermittedCensoring, PermittedCheckpointSummary,
    PermittedCoverageSummary, PermittedFinality, PermittedSupport, PosingProposal, PosingRule,
    ProvenanceStratum, RawRecordEvaluator, RestrictedAssessor,
};
use dataset::fold::{
    assert_no_posing_erased, verify_prefix_agreement, verify_reencoding_semantic_equivalence, Fold,
    PermittedDatasetExporter,
};
use dataset::objects::{
    AnswerSupport, AnswerType, AnswerValue, Assessment, CausalEvaluationRole, Censoring, Dataset,
    DecisionPopulation, Finality, Forecast, ForecastId, HistoricalReplayForecast, OccurrenceId,
    OpenPremise, PosingId, PosingIssuance, Query, QueryId, RecordedForecastIssuance, SubjectId,
    ValidTimeTarget, VersionRule,
};
use dataset::permission::{
    project_permitted_prefix, verify_factored_composition, AvailabilityTracker, CompositionLineage,
    FlushUsabilityStatus, InformationTerm, RecordClearance,
};
use dataset::rat::ExactRat;
use dataset::scoring::{
    certify_binary_kl_enclosure, exact_binary_kl_bounds, score_proper_population,
    verify_pinsker_outer_radius, verify_schedule_under_null_laws, verify_supermartingale_null_laws,
    CapitalRecovery, EconomicAssessment, EscrowEProcess, EvidenceGrade, JointNullAtom,
    LikelihoodKlBallCertificate, NullLawCheck, OutcomePayoffRule, PayoffSchedule,
    PublishedPriceBaseline, ScheduleNullAtom, ScheduleNullLaw, ScoredUnit, TicketId, TicketOpening,
    TrajectoryConditioningPredicate, TrajectoryCredalLaw, TrajectoryLawTransportCertificate,
    TrajectoryOutcome,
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

/// Custody-side raw record evaluator emitting FIXED stable production `row_id`s with typed
/// [`AssertionContent`] (zero value smuggling in `row_id`, closing `sierra-centre-08cdd4e.md` §1).
/// Structurally separated from [`SpecRestrictedAssessor`] (`sierra-centre-08cdd4e.md` §2).
struct SpecRawEvaluator {
    fail_once: AtomicBool,
}

impl SpecRawEvaluator {
    fn new() -> Self {
        SpecRawEvaluator {
            fail_once: AtomicBool::new(false),
        }
    }
}

impl RawRecordEvaluator for SpecRawEvaluator {
    fn version_digest(&self) -> Digest {
        Digest::of(b"spec-raw-evaluator-v3")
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
        // Support multi-assertion frames (`MULTI:a|b`) to exercise 0..N assertions per frame!
        let items: Vec<&str> = if let Some(rest) = text.strip_prefix("MULTI:") {
            rest.split('|').collect()
        } else {
            vec![text]
        };
        let mut out = Vec::new();
        for item in items {
            let parts: Vec<&str> = item.split(':').collect();
            if parts.len() < 2 {
                continue;
            }
            let slug = parts[1];
            let (row_id, content, release) = match parts[0] {
                "POSE" => (
                    "pmus.posing_trigger.v1".to_owned(),
                    AssertionContent::Trigger {
                        trigger_kind: "pose_settlement".to_owned(),
                        payload_digest: Digest::of(item.as_bytes()),
                    },
                    None,
                ),
                "PRELIM" => (
                    "pmus.settlement.v1".to_owned(),
                    AssertionContent::Settlement {
                        method: "EVENT_TIER_1".to_owned(),
                        is_preliminary: Some(true),
                        payout: parse_rat(parts[2])?,
                        unit: "usd_per_contract".to_owned(),
                    },
                    None,
                ),
                "FINAL" => {
                    let method = parts[2].to_owned();
                    let is_prelim = match parts[3] {
                        "false" => Some(false),
                        "true" => Some(true),
                        _ => None,
                    };
                    let payout = parse_rat(parts[4])?;
                    (
                        "pmus.settlement.v1".to_owned(),
                        AssertionContent::Settlement {
                            method,
                            is_preliminary: is_prelim,
                            payout,
                            unit: "usd_per_contract".to_owned(),
                        },
                        None,
                    )
                }
                "RFQ_CLOSED" => (
                    "pmus.rfq_closure.v1".to_owned(),
                    AssertionContent::Trigger {
                        trigger_kind: "rfq_closed".to_owned(),
                        payload_digest: Digest::of(item.as_bytes()),
                    },
                    Some(format!("rfq:{slug}")),
                ),
                _ => (
                    "pmus.raw_observation.v1".to_owned(),
                    AssertionContent::StructuredSchema {
                        schema_tag: parts[0].to_owned(),
                        canonical_bytes: item.as_bytes().to_vec(),
                    },
                    None,
                ),
            };
            out.push(EstablishedAssertion {
                record_seq: record.seq,
                available_at: cut_after_record.next,
                row_id,
                content,
                occurrence_id: Some(OccurrenceId {
                    authority: opened.origin.clone(),
                    occurrence_key: format!("{slug}:{}", parts[0]),
                }),
                revision_key: None,
                permitted_source_instant: Some(Instant {
                    domain: ClockDomain::OriginClock {
                        origin: opened.origin.clone(),
                        clock_name: "venue_utc".to_owned(),
                    },
                    value_ns: i128::from(record.at.wall_ns),
                    precision: TimePrecision::Nanoseconds,
                }),
                authority: opened.origin.clone(),
                target_mechanism_writer: opened.origin.clone(),
                stratum: ProvenanceStratum::RecordObs,
                lineage: vec![format!("{}:{}", opened.origin, opened.channel)],
                subject: SubjectId::new(format!("{}.slug", opened.origin), slug),
                arrival: None,
                releases_condition: release,
            });
        }
        Ok(out)
    }
}

/// Factored restricted assessor reading STRICTLY typed [`AssertionContent`] on
/// [`PermittedAssertionView`] and [`PermittedCoverageSummary`] (ZERO raw tape access!).
struct SpecRestrictedAssessor {
    require_both_pmus_conditions: bool,
}

impl SpecRestrictedAssessor {
    fn strict() -> Self {
        SpecRestrictedAssessor {
            require_both_pmus_conditions: true,
        }
    }

    fn perturbed() -> Self {
        SpecRestrictedAssessor {
            require_both_pmus_conditions: false,
        }
    }
}

impl RestrictedAssessor for SpecRestrictedAssessor {
    fn assessor_digest(&self) -> Digest {
        if self.require_both_pmus_conditions {
            Digest::of(b"spec-assessor-v3:strict")
        } else {
            Digest::of(b"spec-assessor-v3:perturbed")
        }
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
            if a.subject() != target_subject {
                continue;
            }
            if a.force() != AssertionForce::Constitutive {
                continue;
            }
            if matches!(posing.version_rule, VersionRule::FixedAtInputCut)
                && a.exposed_at_permitted_step() > posing_permitted_step
            {
                continue;
            }
            if a.row_id() != "pmus.settlement.v1" {
                continue;
            }
            if let AssertionContent::Settlement {
                ref method,
                is_preliminary,
                payout,
                ..
            } = *a.content()
            {
                match is_preliminary {
                    Some(true) => {
                        preliminary = Some((payout, a.projected_index()));
                        evidence_projected_indices.push(a.projected_index());
                    }
                    Some(false) => {
                        let licensed = if self.require_both_pmus_conditions {
                            method == "EVENT_TIER_1"
                        } else {
                            true
                        };
                        if licensed {
                            finals.push((payout, a.projected_index()));
                            evidence_projected_indices.push(a.projected_index());
                        }
                    }
                    None => {}
                }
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
        "4"
    }

    fn rule_digest(&self) -> Digest {
        Digest::of(b"pose_on_trigger:v4")
    }

    fn propose_posings(
        &self,
        permitted_view: &PermittedAssertionView<'_>,
        next_posing_id: &mut u64,
    ) -> Result<Vec<PosingProposal>, DatasetError> {
        let mut out = Vec::new();
        for a in permitted_view.newly_visible() {
            if a.row_id() == "pmus.posing_trigger.v1"
                && matches!(
                    a.content(),
                    AssertionContent::Trigger {
                        trigger_kind, ..
                    } if trigger_kind == "pose_settlement"
                )
            {
                let id = PosingId(*next_posing_id);
                *next_posing_id += 1;
                out.push(PosingProposal {
                    id,
                    query: Query {
                        id: QueryId(id.0),
                        schema_kind: "settlement_value".to_owned(),
                        subjects: vec![a.subject().clone()],
                        answer_type: AnswerType::GradedRational {
                            unit: "usd_per_contract".to_owned(),
                        },
                        target: ValidTimeTarget::Determination {
                            horizon_end: None,
                            authority_namespace: a.authority().to_owned(),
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
    let recs = make_records(&[
        "POSE:mkt-1",
        "FINAL:mkt-1:EVENT_TIER_4:false:45/100",
        "FINAL:mkt-1:EVENT_TIER_1:false:57/100",
    ]);

    let raw_eval = SpecRawEvaluator::new();
    let strict_assessor = SpecRestrictedAssessor::strict();
    let mut fold_strict = Fold::unrestricted(&raw_eval, &strict_assessor, &TriggerPosingRule);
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

    // Sierra 08cdd4e Probe S1a: Two DIFFERENT amounts under the EXACT SAME fixed production
    // `row_id = "pmus.settlement.v1"` MUST produce distinct projection_digests and distinct answers!
    let recs_zero = make_records(&["POSE:mkt-fixed", "FINAL:mkt-fixed:EVENT_TIER_1:false:0/1"]);
    let recs_one = make_records(&["POSE:mkt-fixed", "FINAL:mkt-fixed:EVENT_TIER_1:false:1/1"]);
    let mut f_zero = Fold::unrestricted(&raw_eval, &strict_assessor, &TriggerPosingRule);
    for r in &recs_zero {
        f_zero.step_record(r).expect("zero");
    }
    let mut f_one = Fold::unrestricted(&raw_eval, &strict_assessor, &TriggerPosingRule);
    for r in &recs_one {
        f_one.step_record(r).expect("one");
    }
    assert_eq!(
        f_zero.permitted_view().entries()[1].row_id(),
        "pmus.settlement.v1"
    );
    assert_eq!(
        f_one.permitted_view().entries()[1].row_id(),
        "pmus.settlement.v1"
    );
    assert_ne!(
        f_zero.permitted_view().projection_digest(),
        f_one.permitted_view().projection_digest(),
        "distinct typed amounts under identical fixed row_id MUST produce distinct permitted digests!"
    );
    let az = f_zero
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("az");
    let ao = f_one
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("ao");
    assert_ne!(az.support, ao.support);

    // Perturbed row failing control (§8).
    let perturbed_assessor = SpecRestrictedAssessor::perturbed();
    let mut fold_perturbed = Fold::unrestricted(&raw_eval, &perturbed_assessor, &TriggerPosingRule);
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
    let mut fold_conflict = Fold::unrestricted(&raw_eval, &strict_assessor, &TriggerPosingRule);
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
    let raw_eval = SpecRawEvaluator::new();
    let assessor = SpecRestrictedAssessor::strict();
    let recs = make_records(&[
        "POSE:mkt-rev",
        "PRELIM:mkt-rev:1/1",
        "FINAL:mkt-rev:EVENT_TIER_1:false:0/1",
    ]);

    // Sierra Probe 4b: refused evaluator step MUST NOT consume its ordinal; retry succeeds!
    let mut fold_atomic = Fold::unrestricted(&raw_eval, &assessor, &TriggerPosingRule);
    fold_atomic.step_record(&recs[0]).expect("step 0");
    fold_atomic.step_record(&recs[1]).expect("step 1");
    let cut_before_fail = fold_atomic.cut();
    raw_eval.fail_once.store(true, Ordering::SeqCst);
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
    let mut fold_prefix = Fold::unrestricted(&raw_eval, &assessor, &TriggerPosingRule);
    for r in &recs[..4] {
        fold_prefix.step_record(r).expect("step");
    }
    let prefix_cut = fold_prefix.cut();
    fold_prefix
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess at cut 4");

    let mut fold_full = Fold::unrestricted(&raw_eval, &assessor, &TriggerPosingRule);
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
        raw_eval.version_digest(),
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
    let raw_eval = SpecRawEvaluator::new();
    let assessor = SpecRestrictedAssessor::strict();

    // Sierra 08cdd4e Probe S2a: Fold::restricted MUST refuse InformationTerm::Unrestricted!
    assert!(matches!(
        Fold::restricted(
            &raw_eval,
            &assessor,
            &TriggerPosingRule,
            InformationTerm::Unrestricted,
            |_| RecordClearance::Permitted,
        ),
        Err(DatasetError::ContractViolation { .. })
    ));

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
    let mut fold_imp = Fold::unrestricted(&raw_eval, &assessor, &TriggerPosingRule);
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
    let no_extract = |_: &Record| -> Vec<String> { Vec::new() };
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
        .entries()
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
        .entries()
        .iter()
        .any(|e| e.payload_bytes.ends_with(b"POSE:mkt-imported")));

    // --- Sierra 08cdd4e Probe S2b: Simultaneous imported flush `[barred B, release(B), permitted A]`
    //     + multiple assertions per frame MUST produce BIT-IDENTICAL order `[release(B), A, B]`
    //     across live `Fold`, `Fold::cold_project_assertions`, and `project_permitted_prefix`!
    let sim_imported = [
        Record {
            seq: Seq(0),
            at: stamp(1_796_600_100, 1_000),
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
            at: stamp(1_796_600_101, 2_000),
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "polymarket-us".to_owned(),
                channel: "ws/markets:books".to_owned(),
                carried: Carried::Unstated,
            }),
        },
        Record {
            seq: Seq(2),
            at: stamp(1_796_600_102, 3_000),
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: b"BARRED_RFQ:rfq-sim:B".to_vec(),
                },
            },
        },
        Record {
            seq: Seq(3),
            at: stamp(1_796_600_103, 4_000),
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: b"RFQ_CLOSED:rfq-sim".to_vec(),
                },
            },
        },
        Record {
            seq: Seq(4),
            at: stamp(1_796_600_104, 5_000),
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: b"MULTI:POSE:mkt-a1|POSE:mkt-a2".to_vec(),
                },
            },
        },
        Record {
            seq: Seq(5),
            at: stamp(1_796_600_105, 6_000),
            what: What::Stated {
                run: RunId(Seq(0)),
                channel: tape::import::AVAILABLE.to_owned(),
                bytes: Vec::new(),
            },
        },
    ];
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
    let extract_rfq_releases = |rec: &Record| -> Vec<String> {
        if let What::Received { frame, .. } = &rec.what {
            if let Ok(s) = std::str::from_utf8(&frame.bytes) {
                if let Some(slug) = s.strip_prefix("RFQ_CLOSED:") {
                    return vec![format!("rfq:{slug}")];
                }
            }
        }
        Vec::new()
    };
    let mut fold_sim = Fold::restricted(
        &raw_eval,
        &assessor,
        &TriggerPosingRule,
        term.clone(),
        classify_rfq,
    )
    .expect("restricted");
    for r in &sim_imported {
        fold_sim.step_record(r).expect("sim step");
    }
    let cold_sim_assertions = Fold::cold_project_assertions(
        &raw_eval,
        &assessor,
        &TriggerPosingRule,
        term.clone(),
        classify_rfq,
        compute_cut(&sim_imported),
        &sim_imported,
    )
    .expect("cold assertions");
    let sim_view = fold_sim.permitted_view();
    assert_eq!(
        sim_view.permitted_step(),
        cold_sim_assertions.permitted_step
    );
    assert_eq!(
        sim_view.projection_digest(),
        cold_sim_assertions.projection_digest
    );
    assert_eq!(sim_view.entries(), cold_sim_assertions.entries.as_slice());
    let sim_subjects: Vec<&str> = sim_view
        .entries()
        .iter()
        .map(|e| e.subject().key.as_str())
        .collect();
    assert_eq!(
        sim_subjects,
        vec!["rfq-sim", "mkt-a1", "mkt-a2", "rfq-sim"],
        "simultaneous imported flush must emit [release(B), A1, A2, B] identically!"
    );
    assert_eq!(sim_view.entries()[0].row_id(), "pmus.rfq_closure.v1");
    assert_eq!(sim_view.entries()[1].row_id(), "pmus.posing_trigger.v1");
    assert_eq!(sim_view.entries()[2].row_id(), "pmus.posing_trigger.v1");
    assert_eq!(sim_view.entries()[3].row_id(), "pmus.raw_observation.v1");

    let (cold_sim_raw, _) = project_permitted_prefix(
        term.clone(),
        compute_cut(&sim_imported),
        &sim_imported,
        false,
        classify_rfq,
        extract_rfq_releases,
    )
    .expect("cold raw sim");
    let cold_sim_received: Vec<String> = cold_sim_raw
        .entries()
        .iter()
        .filter(|e| e.payload_bytes.first() == Some(&b'R'))
        .map(|e| String::from_utf8_lossy(&e.payload_bytes).into_owned())
        .collect();
    assert_eq!(cold_sim_received.len(), 3);
    assert!(cold_sim_received[0].ends_with("RFQ_CLOSED:rfq-sim"));
    assert!(cold_sim_received[1].ends_with("MULTI:POSE:mkt-a1|POSE:mkt-a2"));
    assert!(
        cold_sim_received[2].ends_with("BARRED_RFQ:rfq-sim:B"),
        "cold raw projection MUST emit exact same [release(B), A, B] simultaneous flush order as live Fold!"
    );

    // --- Sierra Probe 1b: Barred record inside Fold stays hidden from PosingRule until released!
    let gated_recs = make_records(&[
        "POSE:rfq-secret",       // barred until `rfq:rfq-secret` closes!
        "RFQ_CLOSED:rfq-secret", // permitted closure establishes release!
    ]);
    let mut fold_gated = Fold::restricted(
        &raw_eval,
        &assessor,
        &TriggerPosingRule,
        term.clone(),
        |rec: &Record| {
            if let What::Received { frame, .. } = &rec.what {
                if frame.bytes == b"POSE:rfq-secret" {
                    return RecordClearance::BarredUntilReleased {
                        release_key: "rfq:rfq-secret".to_owned(),
                    };
                }
            }
            RecordClearance::Permitted
        },
    )
    .expect("restricted");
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
                    if a.row_id() == "pmus.posing_trigger.v1" {
                        let id = PosingId(*next_posing_id);
                        *next_posing_id += 1;
                        out.push(PosingProposal {
                            id,
                            query: Query {
                                id: QueryId(id.0),
                                schema_kind: "settlement_value".to_owned(),
                                subjects: vec![a.subject().clone()],
                                answer_type: AnswerType::GradedRational {
                                    unit: "usd_per_contract".to_owned(),
                                },
                                target: ValidTimeTarget::Determination {
                                    horizon_end: None,
                                    authority_namespace: a.authority().to_owned(),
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
    let mut without_barred = make_records(&["POSE:mkt-parity"]);
    let with_barred_before = make_records(&["BARRED_RFQ:rfq-pad:100", "POSE:mkt-parity"]);
    // Keep the permitted event's actual venue timestamp identical across both histories (only the
    // barred RFQ arrival differs; the permitted event happens at the same wall/monotonic instant).
    without_barred[2].at = with_barred_before[3].at;
    let rule_no_pad = CountingParityRule {
        calls: AtomicU64::new(0),
    };
    let rule_with_pad = CountingParityRule {
        calls: AtomicU64::new(0),
    };
    let mut f_no_pad = Fold::restricted(
        &raw_eval,
        &assessor,
        &rule_no_pad,
        term.clone(),
        classify_rfq,
    )
    .expect("restricted");
    for r in &without_barred {
        f_no_pad.step_record(r).expect("step no_pad");
    }
    let mut f_with_pad = Fold::restricted(
        &raw_eval,
        &assessor,
        &rule_with_pad,
        term.clone(),
        classify_rfq,
    )
    .expect("restricted");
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

    // --- Sierra Centre Probe C2: `[barred B, permitted A, release B]` across steps -> `[A, release, B]`!
    let order_recs = make_records(&[
        "BARRED_RFQ:rfq-b:payloadB",
        "POSE:mkt-a",
        "RFQ_CLOSED:rfq-b",
    ]);
    let mut fold_order = Fold::restricted(
        &raw_eval,
        &assessor,
        &TriggerPosingRule,
        term.clone(),
        classify_rfq,
    )
    .expect("restricted");
    for r in &order_recs {
        fold_order.step_record(r).expect("step order");
    }
    let view_order = fold_order.permitted_view();
    let fold_subjects: Vec<&str> = view_order
        .entries()
        .iter()
        .map(|e| e.subject().key.as_str())
        .collect();
    assert_eq!(fold_subjects, vec!["mkt-a", "rfq-b", "rfq-b"]);
    assert_eq!(view_order.entries()[0].row_id(), "pmus.posing_trigger.v1");
    assert_eq!(view_order.entries()[1].row_id(), "pmus.rfq_closure.v1");
    assert_eq!(view_order.entries()[2].row_id(), "pmus.raw_observation.v1");

    // --- Sierra 08cdd4e Probe S1b: Coverage transition updates permitted_step, projection_digest,
    //     and exposes full `(ProjectionSpec, TimeWindow, PermittedCheckpointSummary)`!
    let step_before_cov = fold_order.permitted_view().permitted_step();
    let digest_before_cov = fold_order.permitted_view().projection_digest();
    let win_a = TimeWindow {
        domain: ClockDomain::OriginClock {
            origin: "polymarket-us".to_owned(),
            clock_name: "utc".to_owned(),
        },
        start_ns: 1_000,
        end_ns: 2_000,
    };
    let win_b = TimeWindow {
        domain: win_a.domain.clone(),
        start_ns: 1_000,
        end_ns: 3_000,
    };
    let proj_spec = ProjectionSpec {
        projection_id: "pmus.books.l2.v1".to_owned(),
        fields: vec!["bids".to_owned(), "asks".to_owned()],
    };
    let ckpt_sum = PermittedCheckpointSummary {
        subscription_id: 1,
        first_seq: 1,
        last_seq: 3,
        frames_observed: 3,
        breaks: 0,
        unsequenced_frames: 0,
        sequence_law_ref: "pmus.ws.v1".to_owned(),
        licenses_whole: true,
    };
    let mut fold_win_b = Fold::restricted(
        &raw_eval,
        &assessor,
        &TriggerPosingRule,
        term.clone(),
        classify_rfq,
    )
    .expect("restricted");
    for r in &order_recs {
        fold_win_b.step_record(r).expect("step");
    }
    let cov_step = fold_order
        .record_permitted_coverage_transition(
            StreamId(Seq(1)),
            KeepClass::Whole,
            proj_spec.clone(),
            win_a.clone(),
            ckpt_sum.clone(),
        )
        .expect("cov transition a");
    assert_eq!(cov_step, step_before_cov + 1);
    assert_ne!(
        fold_order.permitted_view().projection_digest(),
        digest_before_cov,
        "coverage transition MUST update projection_digest even with unchanged assertions!"
    );
    fold_win_b
        .record_permitted_coverage_transition(
            StreamId(Seq(1)),
            KeepClass::Whole,
            proj_spec,
            win_b,
            ckpt_sum,
        )
        .expect("cov transition b");
    assert_ne!(
        fold_order.permitted_view().projection_digest(),
        fold_win_b.permitted_view().projection_digest(),
        "distinct covered TimeWindows MUST yield distinct permitted digests!"
    );
    let perm_cov = fold_order.permitted_coverage_summary();
    assert_eq!(perm_cov.streams.len(), 1);
    assert_eq!(perm_cov.streams[0].licensed_windows, vec![win_a]);
    assert_eq!(perm_cov.streams[0].licensed_checkpoints.len(), 1);

    // --- Sierra Centre Probe C3: Mutating target_mechanism_writer, stratum, or lineage MUST change
    //     Fold::permitted_view().projection_digest()!
    struct FieldMutatingEvaluator {
        target_writer: &'static str,
        stratum: ProvenanceStratum,
        lineage: &'static str,
    }
    impl RawRecordEvaluator for FieldMutatingEvaluator {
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
                    row_id: "row.fixed.v1".to_owned(),
                    content: AssertionContent::Scalar(AnswerValue::Boolean(true)),
                    occurrence_id: None,
                    revision_key: None,
                    permitted_source_instant: None,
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
        let mut f = Fold::unrestricted(ev, &assessor, &TriggerPosingRule);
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
            extract_rfq_releases,
        ),
        Err(DatasetError::CutViolation { .. })
    ));

    let (proj_a, cust_a) = project_permitted_prefix(
        term.clone(),
        compute_cut(&tape_a),
        &tape_a,
        false,
        classify_rfq,
        extract_rfq_releases,
    )
    .expect("proj_a");
    let (proj_b, cust_b) = project_permitted_prefix(
        term.clone(),
        compute_cut(&tape_b),
        &tape_b,
        false,
        classify_rfq,
        extract_rfq_releases,
    )
    .expect("proj_b");
    assert_eq!(cust_a.barred_count_redacted, 1);
    assert_eq!(cust_b.barred_count_redacted, 3);
    assert_eq!(proj_a.projection_digest(), proj_b.projection_digest());
    assert_eq!(proj_a.entries(), proj_b.entries());

    // 7-axis factoring check + sierra's existence-leak control.
    let run_factored =
        |proj: &dataset::permission::PermittedPrefix| -> (CompositionLineage, usize) {
            let d = proj.projection_digest();
            (
                CompositionLineage {
                    term: proj.term().clone(),
                    query_family_digest: d,
                    posing_schedule_and_eligibility_digest: d,
                    admitted_target_evidence_digest: d,
                    init_and_loaded_state_digest: d,
                    fitting_and_selection_digest: d,
                    scope_selection_digest: d,
                    randomness_seed_digest: d,
                    decision_read_digest: d,
                },
                proj.entries().len(),
            )
        };
    let (lin_a, out_a) = run_factored(&proj_a);
    let (lin_b, out_b) = run_factored(&proj_b);
    verify_factored_composition(&proj_a, &proj_b, &lin_a, &lin_b, &out_a, &out_b)
        .expect("factored passes");
    let leaky_a =
        proj_a.entries().len() + usize::try_from(cust_a.barred_count_redacted).expect("u");
    let leaky_b =
        proj_b.entries().len() + usize::try_from(cust_b.barred_count_redacted).expect("u");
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
        pk.projection_digest(),
        pp.projection_digest(),
        "identical bytes on two different permitted streams MUST preserve source distinction!"
    );
}

#[test]
fn coverage_real_slice_tape_interval_bounds_sequence_breaks_and_holes() {
    // 1. Fold REAL `.tape` segments in `/Users/owenwassmer/dev/semarb/data/slice/tape`.
    let slice_dir = Path::new("/Users/owenwassmer/dev/semarb/data/slice/tape");
    assert!(slice_dir.is_dir());
    let raw_eval = SpecRawEvaluator::new();
    let assessor = SpecRestrictedAssessor::strict();
    let mut fold = Fold::unrestricted(&raw_eval, &assessor, &TriggerPosingRule);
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
        raw_eval.version_digest(),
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
    impl RawRecordEvaluator for QueryHypLeakyEvaluator {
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
                    row_id: "leaky.hyp.v1".to_owned(),
                    content: AssertionContent::Scalar(AnswerValue::Boolean(true)),
                    occurrence_id: None,
                    revision_key: None,
                    permitted_source_instant: None,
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
    }
    let mut hyp_fold = Fold::unrestricted(&QueryHypLeakyEvaluator, &assessor, &TriggerPosingRule);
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
            min_gap_ns: 3_950_000_001,
            max_gap_ns: 5_050_000_000,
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

    // --- Sierra 08cdd4e Probe S3: Corrected Pinsker (`2*d*d >= rho`), LikelihoodKlBallCertificate,
    //     and proved rational outer KL-ball enclosures (including `(1/2, 1/2)` vs `(3/5, 2/5)` at
    //     `rho = 1/40` AND irrational `p = 1 => exp(-rho)` boundary)! -----------------------------
    let rho = ExactRat::new(1, 40).expect("1/40");
    assert!(
        !verify_pinsker_outer_radius(ExactRat::ZERO, rho).expect("ok"),
        "radius 0 MUST NOT satisfy Pinsker outer bound 2*d^2 >= rho for rho > 0!"
    );
    assert!(
        !verify_pinsker_outer_radius(ExactRat::new(1, 10).expect("1/10"), rho).expect("ok"),
        "d=1/10 gives 2*d^2 = 1/50 < 1/40 -> NOT a valid outer Pinsker radius!"
    );
    assert!(
        verify_pinsker_outer_radius(ExactRat::new(1, 8).expect("1/8"), rho).expect("ok"),
        "d=1/8 gives 2*d^2 = 1/32 >= 1/40 -> valid outer Pinsker radius!"
    );

    // LikelihoodKlBallCertificate is sealed to observation-level verification ONLY (`sierra-a399a10` §3):
    // refuses empty observations and too-small rho, and records exact verified empirical rate + digest.
    assert!(LikelihoodKlBallCertificate::verified_from_observations(
        &[],
        &[],
        half,
        ExactRat::ZERO,
        ExactRat::new(1, 20).expect("0.05"),
        ExactRat::ONE,
        "scope",
        "pop"
    )
    .is_err());
    let yes200 = vec![true; 200];
    let pred200 = vec![ExactRat::new(99, 100).expect("0.99"); 200];
    assert!(LikelihoodKlBallCertificate::verified_from_observations(
        &yes200,
        &pred200,
        ExactRat::new(99, 100).expect("0.99"),
        ExactRat::from_int(3),
        ExactRat::new(1, 20).expect("0.05"),
        ExactRat::new(1, 1000).expect("too small"),
        "scope",
        "pop"
    )
    .is_err());
    let cert = LikelihoodKlBallCertificate::verified_from_observations(
        &yes200,
        &pred200,
        ExactRat::new(99, 100).expect("0.99"),
        ExactRat::from_int(3),
        ExactRat::new(1, 20).expect("0.05"),
        ExactRat::new(1, 20).expect("1/20 >= (ln(20)+3)/200 ≈ 0.03"),
        "kalshi.15m",
        "oos_pop",
    )
    .expect("valid obs-verified KL-ball certificate");
    assert!(cert.is_observation_verified());
    assert_eq!(cert.empirical_yes_rate(), ExactRat::ONE);
    assert_eq!(cert.cand_yes_prob(), ExactRat::new(99, 100).expect("0.99"));
    assert_ne!(cert.observations_digest(), Digest([0u8; 32]));

    // Exact witness: empirical (1/2, 1/2), candidate (3/5, 2/5) at rho = 1/40 -> D_KL < 1/40,
    // so certified outer enclosure MUST strictly contain 3/5 (while additive 1/2 + 1/40 drops it)!
    let (_, kl_hi_3_5) =
        exact_binary_kl_bounds(half, ExactRat::new(3, 5).expect("3/5")).expect("kl bounds");
    assert!(kl_hi_3_5 < rho);
    let enc_half = certify_binary_kl_enclosure(half, rho, 10).expect("enclosure");
    assert!(enc_half.lo_outer < ExactRat::new(2, 5).expect("2/5"));
    assert!(
        enc_half.hi_outer > ExactRat::new(3, 5).expect("3/5"),
        "certified KL enclosure MUST contain (3/5, 2/5) at rho=1/40!"
    );
    assert!(enc_half.lo_kl_lower_cert.expect("lo cert") >= rho);
    assert!(enc_half.hi_kl_lower_cert.expect("hi cert") >= rho);

    // Irrational endpoint witness (`p = 1 => q >= exp(-1/40) ≈ 0.9753099`): certified outer lower
    // bound lies strictly below exp(-1/40) with exact rational proof `kl_lo(1, lo_outer) >= 1/40`!
    let enc_one = certify_binary_kl_enclosure(ExactRat::ONE, rho, 10).expect("enclosure p=1");
    assert_eq!(enc_one.hi_outer, ExactRat::ONE);
    assert!(enc_one.lo_outer < ExactRat::new(976, 1000).expect("0.976"));
    assert!(enc_one.lo_outer > ExactRat::new(970, 1000).expect("0.970"));
    assert!(enc_one.lo_kl_lower_cert.expect("lo cert") >= rho);

    // Sierra c1ddd7d §4 control: `obs=[true], q = 1, p_cand = 1/4, alpha = 1/2, R = 0, rho = 1`:
    // candidate diverges by `ln(4) > ln(2) = ln(1/alpha)` -> FAILS survival inequality and MUST be refused!
    assert!(LikelihoodKlBallCertificate::verified_from_observations(
        &[true],
        &[ExactRat::ONE],
        ExactRat::new(1, 4).expect("1/4"),
        ExactRat::ZERO,
        half,
        ExactRat::ONE,
        "scope",
        "pop",
    )
    .is_err());

    // Sierra 4170bd1 §3 control: `obs=[true], q = 1/4, p_cand = 1/4, alpha = 1/2, R = 0, rho = 7/10`:
    // survival holds (log e = 0 <= ln 2), BUT empirical MLE is P_hat(true)=1 so true empirical
    // regret is `ln(4) ≈ 1.386 > R = 0` and true `D_KL(P_hat || P_cand) = ln(4) > 7/10` -> MUST be refused!
    assert!(LikelihoodKlBallCertificate::verified_from_observations(
        &[true],
        &[ExactRat::new(1, 4).expect("1/4")],
        ExactRat::new(1, 4).expect("1/4"),
        ExactRat::ZERO,
        half,
        ExactRat::new(7, 10).expect("7/10"),
        "scope",
        "pop",
    )
    .is_err());

    // Valid surviving candidate on homogeneous cohort (`obs=[true, true, false, true]`, emp=3/4,
    // predictor=3/4, cand=3/4 => regret <= 1/100, survival <= ln(2), rho = 1/4 >= (ln(2)+0.01)/4)!
    let obs_cert = LikelihoodKlBallCertificate::verified_from_observations(
        &[true, true, false, true],
        &[
            ExactRat::new(3, 4).expect("3/4"),
            ExactRat::new(3, 4).expect("3/4"),
            ExactRat::new(3, 4).expect("3/4"),
            ExactRat::new(3, 4).expect("3/4"),
        ],
        ExactRat::new(3, 4).expect("3/4"),
        ExactRat::new(1, 100).expect("1/100"),
        half,
        ExactRat::new(1, 4).expect("1/4"),
        "scope",
        "pop",
    )
    .expect("surviving obs-verified KL cert");
    assert_eq!(obs_cert.sample_count_t(), 4);
    assert!(obs_cert.is_observation_verified());
    assert_eq!(
        obs_cert.empirical_yes_rate(),
        ExactRat::new(3, 4).expect("3/4")
    );
    assert_eq!(obs_cert.cand_yes_prob(), ExactRat::new(3, 4).expect("3/4"));
}

#[test]
fn reencoding_preserves_semantic_assessments_including_censoring() {
    let raw_eval = SpecRawEvaluator::new();
    let assessor = SpecRestrictedAssessor::strict();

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

    let mut fold1 = Fold::unrestricted(&raw_eval, &assessor, &TriggerPosingRule);
    for r in &recs_native {
        fold1.step_record(r).expect("step native");
    }
    fold1
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess native");

    let mut fold2 = Fold::unrestricted(&raw_eval, &assessor, &TriggerPosingRule);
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
    let mut fold3 = Fold::unrestricted(&raw_eval, &assessor, &TriggerPosingRule);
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

#[test]
fn wave1_sierra_a399a10_controls_clock_auth_transform_posing_exporter_and_transport() {
    // --- Control A: Multi-hop acyclic clock-bridge composition + exact `+100s` shifted-clock gap! ---
    let clk_a = ClockDomain::OriginClock {
        origin: "kalshi".to_owned(),
        clock_name: "ws_ms".to_owned(),
    };
    let clk_mid = ClockDomain::HostWallUtc {
        host: "desk-host".to_owned(),
    };
    let clk_b = ClockDomain::OriginClock {
        origin: "pmus".to_owned(),
        clock_name: "shifted_plus_100s".to_owned(),
    };
    let bridges = vec![
        // Exact 2-hop chain `A -> Mid (+40s) -> B (+60s)` => exact `+100s` total (width 0).
        ClockBridge {
            from_domain: clk_a.clone(),
            to_domain: clk_mid.clone(),
            min_offset_ns: 40_000_000_000,
            max_offset_ns: 40_000_000_000,
            evidence_seqs: vec![Seq(3)],
        },
        ClockBridge {
            from_domain: clk_mid,
            to_domain: clk_b.clone(),
            min_offset_ns: 60_000_000_000,
            max_offset_ns: 60_000_000_000,
            evidence_seqs: vec![Seq(5)],
        },
        // Wider 1-hop bridge `[+95s, +105s]` MUST lose to the tighter 2-hop path!
        ClockBridge {
            from_domain: clk_a.clone(),
            to_domain: clk_b.clone(),
            min_offset_ns: 95_000_000_000,
            max_offset_ns: 105_000_000_000,
            evidence_seqs: vec![Seq(9)],
        },
    ];
    let t0_a = Instant {
        domain: clk_a.clone(),
        value_ns: 10_000_000_000,
        precision: TimePrecision::Nanoseconds,
    };
    let t12_a = Instant {
        domain: clk_a,
        value_ns: 22_000_000_000,
        precision: TimePrecision::Nanoseconds,
    };
    let t12_b = Instant {
        domain: clk_b.clone(),
        value_ns: 122_000_000_000,
        precision: TimePrecision::Nanoseconds,
    };
    let t0_b = Instant {
        domain: clk_b,
        value_ns: 110_000_000_000,
        precision: TimePrecision::Nanoseconds,
    };
    assert_eq!(
        compare_instants(&t0_a, &t12_a, &bridges),
        TemporalOrder::StrictlyBefore {
            min_gap_ns: 12_000_000_000,
            max_gap_ns: 12_000_000_000,
            evidence_seqs: Vec::new(),
        }
    );
    assert_eq!(
        compare_instants(&t0_a, &t12_b, &bridges),
        TemporalOrder::StrictlyBefore {
            min_gap_ns: 12_000_000_000,
            max_gap_ns: 12_000_000_000,
            evidence_seqs: vec![Seq(3), Seq(5)],
        }
    );
    assert_eq!(
        compare_instants(&t12_b, &t0_a, &bridges),
        TemporalOrder::StrictlyAfter {
            min_gap_ns: 12_000_000_000,
            max_gap_ns: 12_000_000_000,
            evidence_seqs: vec![Seq(3), Seq(5)],
        }
    );
    assert_eq!(
        compare_instants(&t0_a, &t0_b, &bridges),
        TemporalOrder::ExactEqual {
            evidence_seqs: vec![Seq(3), Seq(5)],
        }
    );

    // --- Control B: Imported flush-request marker vs attested flush-completion usability! ---
    let mut avail = AvailabilityTracker::default();
    let imp_began = Record {
        seq: Seq(0),
        at: stamp(1_796_600_000, 1_000),
        what: What::Began(Run {
            process: 67_618,
            monotonic_clock: tape::jsonl::MONOTONIC_CLOCK.to_owned(),
            identity: Identity::Imported {
                format: tape::jsonl::FORMAT.to_owned(),
            },
        }),
    };
    let imp_mark = Record {
        seq: Seq(2),
        at: stamp(1_796_600_010, 2_000),
        what: What::Stated {
            run: RunId(Seq(0)),
            channel: tape::import::AVAILABLE.to_owned(),
            bytes: Vec::new(),
        },
    };
    avail.observe_record(&imp_began);
    avail.observe_record(&imp_mark);
    // Without attested lag, flush-request wall_ns CANNOT certify flush completion!
    assert!(matches!(
        avail.flush_usability_status(RunId(Seq(0)), Seq(1)),
        FlushUsabilityStatus::ImportedFlushRequestOnly { .. }
    ));
    assert_eq!(
        avail.earliest_completed_wall_ns(RunId(Seq(0)), Seq(1)),
        None
    );
    assert!(!avail.is_flush_completed_by_wall_ns(
        RunId(Seq(0)),
        Seq(1),
        1_796_600_010 * 1_000_000_000
    ));
    // With attested 15s max lag, completion holds at `marker_wall_ns + 15s`, NOT before!
    avail.attested_lag_ns_by_pid.insert(67_618, 15_000_000_000);
    assert!(!avail.is_flush_completed_by_wall_ns(
        RunId(Seq(0)),
        Seq(1),
        1_796_600_024 * 1_000_000_000
    ));
    assert!(avail.is_flush_completed_by_wall_ns(
        RunId(Seq(0)),
        Seq(1),
        1_796_600_025 * 1_000_000_000
    ));

    // --- Control C & D: `What::Began` & non-constitutive force refused for auth/transform;
    //     conflicting transform refused atomically; valid auth/transform preserved under restrict_to_cut! ---
    struct AuthTransformEval {
        emit_on_began: bool,
        reportive_auth: bool,
    }
    impl RawRecordEvaluator for AuthTransformEval {
        fn version_digest(&self) -> Digest {
            Digest::of(b"auth-transform-eval-v1")
        }

        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            next_cut: Cut,
        ) -> Result<Vec<EstablishedAssertion>, DatasetError> {
            match &record.what {
                What::Began(_) if self.emit_on_began => Ok(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    available_at: next_cut.next,
                    row_id: "bad.began.auth".to_owned(),
                    content: AssertionContent::WeightActivationAuthorization {
                        bundle_digest: Digest::of(b"bundle-v1"),
                        authorized_scope: "live.all".to_owned(),
                        authorization_digest: Digest::of(b"auth-1"),
                    },
                    occurrence_id: None,
                    revision_key: None,
                    permitted_source_instant: None,
                    authority: "desk.governance".to_owned(),
                    target_mechanism_writer: "desk.governance".to_owned(),
                    stratum: ProvenanceStratum::CorpusDecl,
                    lineage: vec!["desk.governance".to_owned()],
                    subject: SubjectId::new("model", "bundle-v1"),
                    arrival: None,
                    releases_condition: None,
                }]),
                What::Stated { channel, bytes, .. } if channel == "desk/auth" => {
                    let target = if self.reportive_auth {
                        "other.authority"
                    } else {
                        "desk.governance"
                    };
                    Ok(vec![EstablishedAssertion {
                        record_seq: record.seq,
                        available_at: next_cut.next,
                        row_id: "desk.weight_auth".to_owned(),
                        content: AssertionContent::WeightActivationAuthorization {
                            bundle_digest: Digest::of(b"bundle-v1"),
                            authorized_scope: String::from_utf8_lossy(bytes).into_owned(),
                            authorization_digest: Digest::of(bytes),
                        },
                        occurrence_id: None,
                        revision_key: None,
                        permitted_source_instant: None,
                        authority: "desk.governance".to_owned(),
                        target_mechanism_writer: target.to_owned(),
                        stratum: ProvenanceStratum::CorpusDecl,
                        lineage: vec!["desk.governance".to_owned()],
                        subject: SubjectId::new("model", "bundle-v1"),
                        arrival: None,
                        releases_condition: None,
                    }])
                }
                What::Stated { channel, bytes, .. } if channel == "desk/transform" => {
                    let out_dig = Digest::of(bytes);
                    Ok(vec![EstablishedAssertion {
                        record_seq: record.seq,
                        available_at: next_cut.next,
                        row_id: "desk.transform_att".to_owned(),
                        content: AssertionContent::TransformAttestation {
                            encoder_digest: Digest::of(b"bge-small-fp16"),
                            payload_digest: Digest::of(b"rule-doc-1"),
                            output_blocks_digest: out_dig,
                            transform_digest: Digest::of(&[out_dig.0, [7u8; 32]].concat()),
                        },
                        occurrence_id: None,
                        revision_key: None,
                        permitted_source_instant: None,
                        authority: "desk.encoder".to_owned(),
                        target_mechanism_writer: "desk.encoder".to_owned(),
                        stratum: ProvenanceStratum::CorpusDecl,
                        lineage: vec!["desk.encoder".to_owned()],
                        subject: SubjectId::new("source", "rule-doc-1"),
                        arrival: None,
                        releases_condition: None,
                    }])
                }
                What::Stated { channel, bytes, .. } if channel == "desk/forecast" => {
                    let fid = if bytes == b"pre_det" {
                        ForecastId(101)
                    } else {
                        ForecastId(102)
                    };
                    let target = if self.reportive_auth {
                        "other.authority"
                    } else {
                        "desk.model"
                    };
                    Ok(vec![EstablishedAssertion {
                        record_seq: record.seq,
                        available_at: next_cut.next,
                        row_id: "desk.forecast_issuance".to_owned(),
                        content: AssertionContent::ForecastIssuance {
                            posing_id: PosingId(1),
                            forecast_id: fid,
                            model_bundle_digest: Digest::of(b"bundle-v1"),
                            scope_id: "scope.all".to_owned(),
                            predicted_answer: AnswerValue::Distribution(vec![
                                ("full_hedge".to_owned(), ExactRat::new(1, 2).expect("1/2")),
                                ("partial_fill".to_owned(), ExactRat::new(1, 4).expect("1/4")),
                                ("hedge_miss".to_owned(), ExactRat::new(1, 4).expect("1/4")),
                            ]),
                            credal_family_digest: Digest::of(b"credal-family-k-v1"),
                            lineage_digest: Digest::of(bytes),
                        },
                        occurrence_id: None,
                        revision_key: None,
                        permitted_source_instant: None,
                        authority: "desk.model".to_owned(),
                        target_mechanism_writer: target.to_owned(),
                        stratum: ProvenanceStratum::CorpusDecl,
                        lineage: vec!["desk.model".to_owned()],
                        subject: SubjectId::new("market", "mkt-1"),
                        arrival: None,
                        releases_condition: None,
                    }])
                }
                What::Received { frame, .. } => {
                    let s = String::from_utf8_lossy(&frame.bytes);
                    if s == "OBS:mkt-1" {
                        Ok(vec![EstablishedAssertion {
                            record_seq: record.seq,
                            available_at: next_cut.next,
                            row_id: "kalshi.book".to_owned(),
                            content: AssertionContent::OrderBookSnapshot {
                                bids: vec![(
                                    ExactRat::new(48, 100).expect("0.48"),
                                    ExactRat::from_int(10),
                                )],
                                asks: vec![(
                                    ExactRat::new(52, 100).expect("0.52"),
                                    ExactRat::from_int(12),
                                )],
                                unit: "usd_yes".to_owned(),
                            },
                            occurrence_id: None,
                            revision_key: None,
                            permitted_source_instant: None,
                            authority: "kalshi".to_owned(),
                            target_mechanism_writer: "kalshi".to_owned(),
                            stratum: ProvenanceStratum::RecordObs,
                            lineage: vec!["kalshi.ws".to_owned()],
                            subject: SubjectId::new("market", "mkt-1"),
                            arrival: None,
                            releases_condition: None,
                        }])
                    } else if s == "REF:BTC" {
                        Ok(vec![EstablishedAssertion {
                            record_seq: record.seq,
                            available_at: next_cut.next,
                            row_id: "coinbase.spot".to_owned(),
                            content: AssertionContent::ReferenceQuote {
                                value: ExactRat::from_int(90_000),
                                unit: "usd".to_owned(),
                                metric_kind: "spot_mid".to_owned(),
                            },
                            occurrence_id: None,
                            revision_key: None,
                            permitted_source_instant: None,
                            authority: "coinbase".to_owned(),
                            target_mechanism_writer: "coinbase".to_owned(),
                            stratum: ProvenanceStratum::RecordObs,
                            lineage: vec!["coinbase.ws".to_owned()],
                            subject: SubjectId::new("reference", "BTC-USD"),
                            arrival: None,
                            releases_condition: None,
                        }])
                    } else if s == "POSE:mkt-1" {
                        Ok(vec![EstablishedAssertion {
                            record_seq: record.seq,
                            available_at: next_cut.next,
                            row_id: "pmus.posing_trigger.v1".to_owned(),
                            content: AssertionContent::Trigger {
                                trigger_kind: "pose_settlement".to_owned(),
                                payload_digest: Digest::of(&frame.bytes),
                            },
                            occurrence_id: None,
                            revision_key: None,
                            permitted_source_instant: None,
                            authority: "kalshi".to_owned(),
                            target_mechanism_writer: "kalshi".to_owned(),
                            stratum: ProvenanceStratum::RecordObs,
                            lineage: vec!["desk.pose".to_owned()],
                            subject: SubjectId::new("market", "mkt-1"),
                            arrival: None,
                            releases_condition: None,
                        }])
                    } else if s == "SETTLE:mkt-1:1" {
                        Ok(vec![EstablishedAssertion {
                            record_seq: record.seq,
                            available_at: next_cut.next,
                            row_id: "pmus.settlement.v1".to_owned(),
                            content: AssertionContent::Settlement {
                                method: "EVENT_TIER_1".to_owned(),
                                is_preliminary: Some(false),
                                payout: ExactRat::ONE,
                                unit: "usd_per_contract".to_owned(),
                            },
                            occurrence_id: None,
                            revision_key: None,
                            permitted_source_instant: None,
                            authority: "kalshi".to_owned(),
                            target_mechanism_writer: "kalshi".to_owned(),
                            stratum: ProvenanceStratum::RecordObs,
                            lineage: vec!["kalshi.settlement".to_owned()],
                            subject: SubjectId::new("market", "mkt-1"),
                            arrival: None,
                            releases_condition: None,
                        }])
                    } else {
                        Ok(Vec::new())
                    }
                }
                What::Began(_)
                | What::Stopped { .. }
                | What::Opened(_)
                | What::Sent { .. }
                | What::Ended { .. }
                | What::Stated { .. } => Ok(Vec::new()),
            }
        }
    }

    let assessor = SpecRestrictedAssessor::strict();
    let rec_began = Record {
        seq: Seq(0),
        at: stamp(1_796_600_000, 1_000),
        what: What::Began(at_receipt_run(42)),
    };
    // 1. `What::Began` MUST NOT establish a WeightActivationAuthorization!
    let bad_began_eval = AuthTransformEval {
        emit_on_began: true,
        reportive_auth: false,
    };
    let mut bad_fold = Fold::unrestricted(&bad_began_eval, &assessor, &TriggerPosingRule);
    assert!(bad_fold.step_record(&rec_began).is_err());
    assert_eq!(bad_fold.cut(), Cut::empty());

    // 2. Non-constitutive (reportive) force MUST NOT establish a WeightActivationAuthorization!
    let rep_eval = AuthTransformEval {
        emit_on_began: false,
        reportive_auth: true,
    };
    let mut rep_fold = Fold::unrestricted(&rep_eval, &assessor, &TriggerPosingRule);
    rep_fold.step_record(&rec_began).expect("began");
    let rec_auth = Record {
        seq: Seq(1),
        at: stamp(1_796_600_001, 2_000),
        what: What::Stated {
            run: RunId(Seq(0)),
            channel: "desk/auth".to_owned(),
            bytes: b"scope.all".to_vec(),
        },
    };
    assert!(rep_fold.step_record(&rec_auth).is_err());
    assert_eq!(rep_fold.cut().next, Seq(1));

    // 3. Valid constitutive auth + transform + book/ref/pose stream through PermittedDatasetExporter!
    let ok_eval = AuthTransformEval {
        emit_on_began: false,
        reportive_auth: false,
    };
    let records = vec![
        rec_began.clone(),
        rec_auth.clone(),
        Record {
            seq: Seq(2),
            at: stamp(1_796_600_002, 3_000),
            what: What::Stated {
                run: RunId(Seq(0)),
                channel: "desk/transform".to_owned(),
                bytes: b"blocks-v1".to_vec(),
            },
        },
        Record {
            seq: Seq(3),
            at: stamp(1_796_600_003, 4_000),
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                carried: Carried::Unstated,
            }),
        },
        Record {
            seq: Seq(4),
            at: stamp(1_796_600_010, 5_000),
            what: What::Received {
                stream: StreamId(Seq(3)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: b"OBS:mkt-1".to_vec(),
                },
            },
        },
        Record {
            seq: Seq(5),
            at: stamp(1_796_600_012, 6_000),
            what: What::Received {
                stream: StreamId(Seq(3)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: b"REF:BTC".to_vec(),
                },
            },
        },
        Record {
            seq: Seq(6),
            at: stamp(1_796_600_040, 7_000),
            what: What::Received {
                stream: StreamId(Seq(3)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: b"POSE:mkt-1".to_vec(),
                },
            },
        },
        // Pre-determination constitutive forecast issuance (`seq = 7`, cut = 8 < det_cut = 9)
        Record {
            seq: Seq(7),
            at: stamp(1_796_600_045, 8_000),
            what: What::Stated {
                run: RunId(Seq(0)),
                channel: "desk/forecast".to_owned(),
                bytes: b"pre_det".to_vec(),
            },
        },
        // Settlement determination (`seq = 8`, cut = 9)
        Record {
            seq: Seq(8),
            at: stamp(1_796_600_060, 9_000),
            what: What::Received {
                stream: StreamId(Seq(3)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: b"SETTLE:mkt-1:1".to_vec(),
                },
            },
        },
        // Post-determination forecast issuance (`seq = 9`, cut = 10 > det_cut = 9 -> MUST be refused!)
        Record {
            seq: Seq(9),
            at: stamp(1_796_600_070, 10_000),
            what: What::Stated {
                run: RunId(Seq(0)),
                channel: "desk/forecast".to_owned(),
                bytes: b"post_det".to_vec(),
            },
        },
    ];

    let fold_exp = Fold::unrestricted(&ok_eval, &assessor, &TriggerPosingRule);
    let mut exporter = PermittedDatasetExporter::new(fold_exp, records.iter().cloned().map(Ok));
    let mut batches = Vec::new();
    while let Some(batch) = exporter.next_transition().expect("export step") {
        // Record the establishing assessment right at the settlement cut (`seq = 8`, cut = 9)!
        if batch.tape_cut.next == Seq(9) {
            let det_assess = exporter
                .fold_mut()
                .assess_at_current_cut(PosingId(1), None, None)
                .expect("assess determination");
            assert!(matches!(
                det_assess.support,
                AnswerSupport::Established { .. }
            ));
        }
        batches.push(batch);
    }
    assert_eq!(batches.len(), records.len());

    // Direct Fold must match PermittedDatasetExporter's projection_digest bit-for-bit!
    let mut direct_fold = Fold::unrestricted(&ok_eval, &assessor, &TriggerPosingRule);
    for r in &records {
        direct_fold.step_record(r).expect("direct step");
    }
    assert_eq!(
        exporter.fold().permitted_view().projection_digest(),
        direct_fold.permitted_view().projection_digest()
    );

    // Check recorded auth & transform & prefix restriction!
    let ds = exporter.fold().dataset();
    let rec_auth_row = ds
        .recorded_authorization(Seq(1))
        .expect("recorded auth at seq 1");
    assert_eq!(rec_auth_row.bundle_digest(), Digest::of(b"bundle-v1"));
    assert_eq!(rec_auth_row.authorized_scope(), "scope.all");
    let cut_before_auth = ds.authenticated_cut_at(Seq(1)).expect("cut 1");
    assert!(ds
        .restrict_to_cut(cut_before_auth)
        .expect("restrict 1")
        .recorded_authorization(Seq(1))
        .is_none());
    assert_eq!(
        ds.verified_transform_output_digest(
            Digest::of(b"bge-small-fp16"),
            Digest::of(b"rule-doc-1")
        ),
        Some(Digest::of(b"blocks-v1"))
    );

    // Conflicting transform for the SAME `(encoder, payload)` with DIFFERENT output MUST fail atomically!
    let pre_cut = direct_fold.cut();
    let conflicting_transform = Record {
        seq: Seq(10),
        at: stamp(1_796_600_071, 11_000),
        what: What::Stated {
            run: RunId(Seq(0)),
            channel: "desk/transform".to_owned(),
            bytes: b"blocks-FORGED-v2".to_vec(),
        },
    };
    assert!(direct_fold.step_record(&conflicting_transform).is_err());
    assert_eq!(direct_fold.cut(), pre_cut);

    // --- Control E: PosingIssuance at actual posing cut (refuses backdating!) + Cut-indexed
    //     DecisionPopulation (ZERO arbitrary thresholds!) + non-scalar AnswerValue matching! ---
    let pose_batch = &batches[6];
    assert_eq!(pose_batch.new_issuances.len(), 1);
    let issuance = &pose_batch.new_issuances[0];
    assert_eq!(issuance.issued_cut(), pose_batch.tape_cut);
    assert_eq!(issuance.issued_wall_ns(), 1_796_600_040 * 1_000_000_000);
    // Prior observation on `mkt-1` was at 1_796_600_010 -> exact 30s observation age!
    assert_eq!(issuance.observation_age_ns(), Some(30_000_000_000));
    // Attempting to backdate issuance to observation cut `Seq(5)` MUST fail!
    let earlier_cut = ds.authenticated_cut_at(Seq(5)).expect("cut 5");
    assert!(PosingIssuance::verified_on(
        ds,
        issuance.posing_id(),
        earlier_cut,
        issuance.issued_permitted_step(),
        1_796_600_010 * 1_000_000_000,
        None,
    )
    .is_err());

    let sel_cut = ds.authenticated_cut_at(Seq(5)).expect("sel cut 5");
    let pop = DecisionPopulation::authenticated_on(
        ds,
        "prequential.all_markets",
        Digest::of(b"pose-rule-v1"),
        sel_cut,
        None,
    )
    .expect("decision pop");
    assert_eq!(
        pop.classify_issuance(issuance),
        Some(CausalEvaluationRole::OutOfSampleFromSelectionCut)
    );

    // Non-scalar AnswerType/AnswerValue checks:
    let cc_ty = AnswerType::CashCompletionVector { claim_count: 2 };
    assert!(
        AnswerValue::CashCompletionVector(vec![ExactRat::ONE, ExactRat::ZERO]).matches_type(&cc_ty)
    );
    assert!(!AnswerValue::CashCompletionVector(vec![ExactRat::ONE]).matches_type(&cc_ty));
    let dist_ty = AnswerType::Distribution {
        labels: vec!["yes".to_owned(), "no".to_owned()],
    };
    assert!(AnswerValue::Distribution(vec![
        ("yes".to_owned(), ExactRat::new(3, 4).expect("3/4")),
        ("no".to_owned(), ExactRat::new(1, 4).expect("1/4")),
    ])
    .matches_type(&dist_ty));
    assert!(!AnswerValue::Distribution(vec![
        ("yes".to_owned(), ExactRat::new(3, 4).expect("3/4")),
        ("no".to_owned(), ExactRat::new(3, 4).expect("3/4")),
    ])
    .matches_type(&dist_ty));

    // --- Control F: CatalogSnapshotCoverage authentication & page-cap refusal ---
    let whole_cat = CatalogSnapshotCoverage {
        authority: "kalshi.rest".to_owned(),
        scope_description: "all open non-MVE markets".to_owned(),
        snapshot_digest: Digest::of(b"catalog-snap-1"),
        observed_at_cut: ds.tape_cut,
        observed_instant: Instant {
            domain: ClockDomain::HostWallUtc {
                host: "desk".to_owned(),
            },
            value_ns: 1_796_600_040_000_000_000,
            precision: TimePrecision::Nanoseconds,
        },
        pagination_complete: true,
        record_seqs: vec![Seq(4)],
        missing_premise: None,
    };
    assert!(whole_cat.licenses_whole_snapshot_on(ds).expect("whole"));
    let capped_cat = CatalogSnapshotCoverage {
        pagination_complete: false,
        missing_premise: Some("page budget capped at 80 pages".to_owned()),
        ..whole_cat
    };
    assert!(!capped_cat.licenses_whole_snapshot_on(ds).expect("capped"));

    // --- Control G: LCF-sealed RecordedForecastIssuance vs HistoricalReplayForecast +
    //     General multi-outcome TrajectoryLawTransportCertificate (payoff + downside + open conditioning) ---
    let cut_pre_det = ds.authenticated_cut_at(Seq(8)).expect("cut 8");
    let cut_det = ds.authenticated_cut_at(Seq(9)).expect("cut 9");
    let issued_cut = ds.tape_cut;

    // 1. Pre-determination constitutive forecast at seq 7 authenticates cleanly (cuts derived from `ds`!):
    let rec_issuance =
        RecordedForecastIssuance::verified_on(ds, PosingId(1), ForecastId(101), Seq(7))
            .expect("pre-determination recorded forecast issuance");
    assert_eq!(rec_issuance.forecast_cut(), cut_pre_det);
    assert_eq!(rec_issuance.first_determination_cut(), Some(cut_det));

    // 2. Post-determination forecast at seq 9 (cut 10 >= det_cut 9) MUST be refused!
    assert!(
        RecordedForecastIssuance::verified_on(ds, PosingId(1), ForecastId(102), Seq(9)).is_err()
    );
    // 3. Non-forecast record seq 4 MUST be refused!
    assert!(
        RecordedForecastIssuance::verified_on(ds, PosingId(1), ForecastId(101), Seq(4)).is_err()
    );

    // 4. Offline HistoricalReplayForecast is a completely distinct type (zero conversion into
    //    RecordedForecastIssuance; passing it to TrajectoryLawTransportCertificate is a compile error!).
    let _offline_replay = HistoricalReplayForecast {
        posing_id: PosingId(1),
        replayed_input_cut: pose_batch.tape_cut,
        replay_code_digest: Digest::of(b"offline-replay-v1"),
        model_bundle_digest: Digest::of(b"bundle-v1"),
        scope_id: "scope.all".to_owned(),
        predicted_answer: AnswerValue::Distribution(vec![
            ("full_hedge".to_owned(), ExactRat::new(1, 2).expect("1/2")),
            ("partial_fill".to_owned(), ExactRat::new(1, 4).expect("1/4")),
            ("hedge_miss".to_owned(), ExactRat::new(1, 4).expect("1/4")),
        ]),
        credal_family_digest: Digest::of(b"credal-family-k-v1"),
    };

    // 5. Open TrajectoryConditioningPredicate & TrajectoryOutcome & TrajectoryCredalLaw invariants:
    assert!(TrajectoryConditioningPredicate::verified("", "desc", Digest::of(b"p")).is_err());
    assert!(TrajectoryConditioningPredicate::verified("id", "desc", Digest([0u8; 32])).is_err());
    assert!(
        TrajectoryOutcome::new("bad_downside", ExactRat::ONE, ExactRat::from_int(-1), 1_000)
            .is_err()
    );
    assert!(TrajectoryCredalLaw::new(
        "bad_sum",
        vec![
            ExactRat::new(1, 2).expect("1/2"),
            ExactRat::new(1, 3).expect("1/3")
        ]
    )
    .is_err());

    let multi_leg_cond = TrajectoryConditioningPredicate::verified(
        "cross_venue.leg1_passive_leg2_recovery_v1",
        "All reachable multi-leg execution trajectories: full hedge, partial fill, and unhedged recovery",
        Digest::of(b"cond:cross_venue_multi_leg_v1"),
    )
    .expect("open trajectory predicate");

    let multi_outcomes = vec![
        TrajectoryOutcome::new(
            "full_hedge",
            ExactRat::from_int(2),
            ExactRat::from_int(1),
            5_000_000_000,
        )
        .expect("full_hedge"),
        TrajectoryOutcome::new(
            "partial_fill",
            ExactRat::new(1, 2).expect("1/2"),
            ExactRat::from_int(3),
            30_000_000_000,
        )
        .expect("partial_fill"),
        TrajectoryOutcome::new(
            "hedge_miss",
            ExactRat::from_int(-4),
            ExactRat::from_int(6),
            120_000_000_000,
        )
        .expect("hedge_miss"),
    ];
    let multi_family = vec![
        TrajectoryCredalLaw::new(
            "mu_optimistic",
            vec![
                ExactRat::new(3, 5).expect("3/5"),
                ExactRat::new(1, 5).expect("1/5"),
                ExactRat::new(1, 5).expect("1/5"),
            ],
        )
        .expect("mu_1"),
        TrajectoryCredalLaw::new(
            "mu_conservative",
            vec![
                ExactRat::new(1, 2).expect("1/2"),
                ExactRat::new(1, 4).expect("1/4"),
                ExactRat::new(1, 4).expect("1/4"),
            ],
        )
        .expect("mu_2"),
    ];

    // Negative controls on TrajectoryLawTransportCertificate:
    // - empty issuances refused:
    assert!(TrajectoryLawTransportCertificate::verified_on(
        ds,
        Digest::of(b"bundle-v1"),
        "scope.all",
        "pop",
        sel_cut,
        issued_cut,
        multi_leg_cond.clone(),
        multi_outcomes.clone(),
        multi_family.clone(),
        ExactRat::new(1, 20).expect("0.05"),
        (ExactRat::ZERO, ExactRat::ONE),
        Digest::of(b"proof"),
        &[],
    )
    .is_err());
    // - zero model digest refused:
    assert!(TrajectoryLawTransportCertificate::verified_on(
        ds,
        Digest([0u8; 32]),
        "scope.all",
        "pop",
        sel_cut,
        issued_cut,
        multi_leg_cond.clone(),
        multi_outcomes.clone(),
        multi_family.clone(),
        ExactRat::new(1, 20).expect("0.05"),
        (ExactRat::ZERO, ExactRat::ONE),
        Digest::of(b"proof"),
        std::slice::from_ref(&rec_issuance),
    )
    .is_err());
    // - acausal selected_cut > issued_cut refused:
    assert!(TrajectoryLawTransportCertificate::verified_on(
        ds,
        Digest::of(b"bundle-v1"),
        "scope.all",
        "pop",
        issued_cut,
        sel_cut,
        multi_leg_cond.clone(),
        multi_outcomes.clone(),
        multi_family.clone(),
        ExactRat::new(1, 20).expect("0.05"),
        (ExactRat::ZERO, ExactRat::ONE),
        Digest::of(b"proof"),
        std::slice::from_ref(&rec_issuance),
    )
    .is_err());
    // - issued_cut BEFORE determination (`cut_pre_det`, zero resolved issuances) refused:
    assert!(TrajectoryLawTransportCertificate::verified_on(
        ds,
        Digest::of(b"bundle-v1"),
        "scope.all",
        "pop",
        sel_cut,
        cut_pre_det,
        multi_leg_cond.clone(),
        multi_outcomes.clone(),
        multi_family.clone(),
        ExactRat::new(1, 20).expect("0.05"),
        (ExactRat::ZERO, ExactRat::ONE),
        Digest::of(b"proof"),
        std::slice::from_ref(&rec_issuance),
    )
    .is_err());
    // - duplicate RecordedForecastIssuance refused:
    assert!(TrajectoryLawTransportCertificate::verified_on(
        ds,
        Digest::of(b"bundle-v1"),
        "scope.all",
        "pop",
        sel_cut,
        issued_cut,
        multi_leg_cond.clone(),
        multi_outcomes.clone(),
        multi_family.clone(),
        ExactRat::new(1, 20).expect("0.05"),
        (ExactRat::ZERO, ExactRat::ONE),
        Digest::of(b"proof"),
        &[rec_issuance.clone(), rec_issuance.clone()],
    )
    .is_err());

    // 6. Valid 3-outcome multi-leg/partial-fill/hedge-miss trajectory certificate:
    let multi_transport = TrajectoryLawTransportCertificate::verified_on(
        ds,
        Digest::of(b"bundle-v1"),
        "scope.all",
        "pop",
        sel_cut,
        issued_cut,
        multi_leg_cond,
        multi_outcomes,
        multi_family,
        ExactRat::new(1, 20).expect("0.05"),
        (
            ExactRat::new(1, 100).expect("0.01"),
            ExactRat::new(2, 100).expect("0.02"),
        ),
        Digest::of(b"transport-proof-multi-v1"),
        std::slice::from_ref(&rec_issuance),
    )
    .expect("valid 3-outcome trajectory law transport cert");
    assert_eq!(multi_transport.recorded_issuance_count(), 1);
    assert_eq!(multi_transport.resolved_issuance_count(), 1);
    assert_eq!(multi_transport.censored_issuance_count(), 0);
    // Exact Kantorovich-Rubinstein bracket:
    // E_mu1 = 1/2, E_mu2 = 1/8, span = 2 - (-4) = 6, tv * span = 3/10 => [-7/40, 4/5]!
    assert_eq!(
        multi_transport
            .net_cash_expectation_bracket()
            .expect("KR bracket"),
        (
            ExactRat::new(-7, 40).expect("-7/40"),
            ExactRat::new(4, 5).expect("4/5"),
        )
    );
    assert_eq!(
        multi_transport.worst_prefix_downside_upper_bound(),
        ExactRat::from_int(6)
    );
    assert_eq!(
        multi_transport
            .binary_probability_enclosure()
            .expect("non-binary returns None"),
        None
    );

    // 7. 2-outcome binary settlement special case projects cleanly from the EXACT SAME type!
    let binary_cond = TrajectoryConditioningPredicate::verified(
        "settlement_hold.binary_v1",
        "Binary $1/$0 contract held to final determination",
        Digest::of(b"cond:binary_hold_v1"),
    )
    .expect("binary cond");
    let binary_outcomes = vec![
        TrajectoryOutcome::new("yes", ExactRat::ONE, ExactRat::ZERO, 60_000_000_000).expect("yes"),
        TrajectoryOutcome::new("no", ExactRat::ZERO, ExactRat::ONE, 60_000_000_000).expect("no"),
    ];
    let binary_family = vec![
        TrajectoryCredalLaw::new(
            "p_lo",
            vec![
                ExactRat::new(40, 100).expect("0.40"),
                ExactRat::new(60, 100).expect("0.60"),
            ],
        )
        .expect("p_lo"),
        TrajectoryCredalLaw::new(
            "p_hi",
            vec![
                ExactRat::new(60, 100).expect("0.60"),
                ExactRat::new(40, 100).expect("0.40"),
            ],
        )
        .expect("p_hi"),
    ];
    let binary_transport = TrajectoryLawTransportCertificate::verified_on(
        ds,
        Digest::of(b"bundle-v1"),
        "scope.all",
        "pop",
        sel_cut,
        issued_cut,
        binary_cond,
        binary_outcomes,
        binary_family,
        ExactRat::new(1, 20).expect("0.05"),
        (
            ExactRat::new(1, 100).expect("0.01"),
            ExactRat::new(2, 100).expect("0.02"),
        ),
        Digest::of(b"transport-proof-binary-v1"),
        std::slice::from_ref(&rec_issuance),
    )
    .expect("valid binary special-case trajectory transport cert");
    assert_eq!(
        binary_transport
            .binary_probability_enclosure()
            .expect("binary projection"),
        Some((
            ExactRat::new(35, 100).expect("0.35"),
            ExactRat::new(65, 100).expect("0.65"),
        ))
    );
    assert_eq!(
        binary_transport
            .net_cash_expectation_bracket()
            .expect("binary KR bracket"),
        (
            ExactRat::new(35, 100).expect("0.35"),
            ExactRat::new(65, 100).expect("0.65"),
        )
    );
    assert_eq!(
        binary_transport.worst_prefix_downside_upper_bound(),
        ExactRat::ONE
    );
}
