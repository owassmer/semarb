//! Full verification of every contract and failing control in `2026-12-07-dataset-fold.md` §8:
//! 1. Meaning & independent specification + perturbed-row & conflict failing controls;
//! 2. Nothing later (prefix agreement, immutable past assessments, distinct issuance vs finality
//!    cuts, no retroactive posing erasure, future-evidence refusal);
//! 3. Permitted information (Rule 5.3(n)(vii) release-at-evidenced-cut + 7-axis composition
//!    factoring + sierra's barred-record existence-leak failing control);
//! 4. Coverage (real `data/slice/tape/` fold, AtReceipt vs Imported attestation, `tape/held` hole
//!    vs still-due, keep-filtered vs lost, and sierra's PID 33610 vs 36231 sequence-break witness);
//! 5. Clocks & precision bounds (Kalshi whole-second determination vs millisecond trade overlap);
//! 6. Three-claim scoring (exact `[s/n, (s+m)/n]` censoring brackets, escrow Ville e-process
//!    rejecting sierra's `3/2` selective-refund and `2` correlated-product witnesses, keeper-tied
//!    economic assessment);
//! 7. Physical re-encoding invariance with distinct custody digests.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use dataset::clock::{
    compare_instants, ClockBridge, ClockDomain, Instant, TemporalOrder, TimePrecision,
};
use dataset::coverage::{
    check_join_completeness, classify_sequence_span, ContinuityProof, CoverageState,
    JoinCompleteness, JoinScope, KeepClass, SequenceSpanReport, WriterCoverageBasis,
    TAPE_HELD_CHANNEL,
};
use dataset::evaluator::{EstablishedAssertion, EvaluatedQuery, EvidenceEvaluator, PosingRule};
use dataset::fold::{
    assert_no_posing_erased, verify_prefix_agreement, verify_reencoding_semantic_equivalence, Fold,
};
use dataset::objects::{
    AnswerSupport, AnswerType, AnswerValue, Assessment, Censoring, Dataset, Finality, Forecast,
    ForecastId, OpenPremise, Posing, PosingId, Query, QueryId, SubjectId, ValidTimeTarget,
    VersionRule,
};
use dataset::permission::{
    project_permitted_prefix, verify_factored_composition, CompositionLineage, InformationTerm,
    RecordClearance,
};
use dataset::rat::ExactRat;
use dataset::scoring::{
    score_proper_population, verify_supermartingale_null_laws, CapitalRecovery, EconomicAssessment,
    EscrowEProcess, EvidenceGrade, JointNullAtom, NullLawCheck, PublishedPriceBaseline, ScoredUnit,
    TicketId,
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

/// Independent minimal specification evaluator for testing fold laws cleanly (NOT a venue row
/// implementation inside the `dataset` library — lives strictly in tests to verify the contract!).
struct SpecOracleEvaluator {
    /// Whether to require BOTH PMUS settlement conditions (`EVENT_TIER_1` + `preliminary=false`).
    /// Setting this `false` creates the §8 perturbed-row failing control!
    require_both_pmus_conditions: bool,
}

impl EvidenceEvaluator for SpecOracleEvaluator {
    fn version_digest(&self) -> Digest {
        if self.require_both_pmus_conditions {
            Digest::of(b"spec-oracle-v1:strict")
        } else {
            Digest::of(b"spec-oracle-v1:perturbed-missing-condition")
        }
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        stream: Option<&Opened>,
        _cut_after_record: Cut,
    ) -> Result<Vec<EstablishedAssertion>, DatasetError> {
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
        // Simple test wire tags: "POSE:<slug>", "PRELIM:<slug>:<num>/<den>",
        // "FINAL:<slug>:<method>:<prelim_bool>:<num>/<den>", "CONFLICT:<slug>:<val>"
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
            row_id: format!("spec:{}", text),
            authority: opened.origin.clone(),
            subject: SubjectId::new(format!("{}.slug", opened.origin), slug),
            arrival: None,
            releases_condition: release,
        }])
    }

    fn assess_posing(
        &self,
        posing: &Posing,
        version_rule: &VersionRule,
        evaluation_cut: Cut,
        assertions_through_cut: &[EstablishedAssertion],
        _coverage_through_cut: &CoverageState,
    ) -> Result<EvaluatedQuery, DatasetError> {
        let target_subject = &posing.query.subjects[0];
        let mut preliminary: Option<(ExactRat, Seq)> = None;
        let mut finals: Vec<(ExactRat, Seq)> = Vec::new();
        let mut evidence_seqs = Vec::new();

        for a in assertions_through_cut {
            if a.record_seq >= evaluation_cut.next || &a.subject != target_subject {
                continue;
            }
            if matches!(version_rule, VersionRule::FixedAtInputCut)
                && a.record_seq >= posing.input_cut.next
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
                    preliminary = Some((val, a.record_seq));
                    evidence_seqs.push(a.record_seq);
                }
                "FINAL" => {
                    let method = parts[2];
                    let prelim_flag = parts[3];
                    let val = parse_rat(parts[4])?;
                    let licensed = if self.require_both_pmus_conditions {
                        method == "EVENT_TIER_1" && prelim_flag == "false"
                    } else {
                        // Perturbed row: drops the `method == EVENT_TIER_1` guard!
                        prelim_flag == "false"
                    };
                    if licensed {
                        finals.push((val, a.record_seq));
                        evidence_seqs.push(a.record_seq);
                    }
                }
                _ => {}
            }
        }

        // §7 conflict check: conflicting source-licensed assertions for the same subject retain
        // every conflicting record and request authoritative read-back rather than picking one!
        if finals.len() >= 2 {
            let distinct: BTreeSet<ExactRat> = finals.iter().map(|(v, _)| *v).collect();
            if distinct.len() > 1 {
                return Ok(EvaluatedQuery {
                    support: AnswerSupport::Conflict {
                        conflicting_seqs: finals.iter().map(|(_, s)| *s).collect(),
                        readback_job: format!(
                            "GET /v1/markets/{}/settlement authoritative read-back",
                            target_subject.key
                        ),
                    },
                    censoring: Censoring::Uncensored,
                    evidence_seqs,
                    arrivals: Vec::new(),
                    authority_lineage: vec!["pmus.settlement.v1".to_owned()],
                });
            }
        }

        if let Some((val, _)) = finals.last() {
            return Ok(EvaluatedQuery {
                support: AnswerSupport::Established {
                    value: AnswerValue::GradedRational {
                        value: *val,
                        unit: "usd_per_contract".to_owned(),
                    },
                    finality: Finality::Final {
                        authority_rule: "pmus.event_tier_1_final".to_owned(),
                        finality_evidence: finals.iter().map(|(_, s)| *s).collect(),
                    },
                },
                censoring: Censoring::Uncensored,
                evidence_seqs,
                arrivals: Vec::new(),
                authority_lineage: vec!["pmus.settlement.v1".to_owned()],
            });
        }

        if let Some((val, _)) = preliminary {
            return Ok(EvaluatedQuery {
                support: AnswerSupport::Established {
                    value: AnswerValue::GradedRational {
                        value: val,
                        unit: "usd_per_contract".to_owned(),
                    },
                    finality: Finality::Preliminary {
                        authority_rule: "pmus.event_tier_1_final".to_owned(),
                        remaining_premise: "await settlement_preliminary=false".to_owned(),
                    },
                },
                censoring: Censoring::RightCensored {
                    endpoint_cut: evaluation_cut,
                    prior_absence_evidence: None,
                    still_due_horizon: None,
                },
                evidence_seqs,
                arrivals: Vec::new(),
                authority_lineage: vec!["pmus.preliminary.v1".to_owned()],
            });
        }

        Ok(EvaluatedQuery {
            support: AnswerSupport::Enclosure {
                lower: Some(ExactRat::ZERO),
                upper: Some(ExactRat::ONE),
                compatible_values: None,
                open_premises: vec![OpenPremise {
                    premise: "final EVENT_TIER_1 settlement not yet observed".to_owned(),
                    job: format!("monitor settlement for {}", target_subject.key),
                }],
            },
            censoring: Censoring::RightCensored {
                endpoint_cut: evaluation_cut,
                prior_absence_evidence: None,
                still_due_horizon: None,
            },
            evidence_seqs,
            arrivals: Vec::new(),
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
        "1"
    }

    fn rule_digest(&self) -> Digest {
        Digest::of(b"pose_on_trigger:v1")
    }

    fn propose_posings(
        &self,
        input_cut: Cut,
        permitted_assertions: &[EstablishedAssertion],
        next_posing_id: &mut u64,
    ) -> Result<Vec<Posing>, DatasetError> {
        let mut out = Vec::new();
        // Only trigger on an assertion that arrived at the exact record closing `input_cut`.
        for a in permitted_assertions {
            if a.record_seq.0 + 1 == input_cut.next.0 && a.row_id.starts_with("spec:POSE:") {
                let id = PosingId(*next_posing_id);
                *next_posing_id += 1;
                out.push(Posing {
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
                    input_cut,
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
        // Daily mark (`EVENT_TIER_4`, NOT event resolution) with preliminary=false.
        "FINAL:mkt-1:EVENT_TIER_4:false:45/100",
        // True event resolution (`EVENT_TIER_1`, fractional 57/100, preliminary=false).
        "FINAL:mkt-1:EVENT_TIER_1:false:57/100",
    ]);

    // 1. Strict specification ignores EVENT_TIER_4 mark and establishes 57/100 only at record 4.
    let strict = SpecOracleEvaluator {
        require_both_pmus_conditions: true,
    };
    let mut fold_strict = Fold::new(&strict, &TriggerPosingRule, &term);
    for r in &recs[..4] {
        fold_strict.step_record(r).expect("step");
    }
    let a_after_mtm = fold_strict
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess after MTM");
    assert!(
        matches!(a_after_mtm.support, AnswerSupport::Enclosure { .. }),
        "EVENT_TIER_4 mark must NOT establish final settlement"
    );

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

    // 2. Failing control (§8): removing one of the two PMUS conditions erroneously establishes
    //    45/100 from the EVENT_TIER_4 daily mark — diverging from the independent specification!
    let perturbed = SpecOracleEvaluator {
        require_both_pmus_conditions: false,
    };
    let mut fold_perturbed = Fold::new(&perturbed, &TriggerPosingRule, &term);
    for r in &recs[..4] {
        fold_perturbed.step_record(r).expect("step");
    }
    let bad = fold_perturbed
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess perturbed");
    assert_ne!(
        bad.support, a_after_mtm.support,
        "perturbed row must fail equivalence against independent spec"
    );

    // 3. §7 Conflict control: conflicting licensed final assertions trigger Conflict + readback job.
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
    assert!(
        matches!(
            conflict_a.support,
            AnswerSupport::Conflict {
                ref conflicting_seqs,
                ref readback_job
            } if conflicting_seqs == &[Seq(3), Seq(4)] && readback_job.contains("mkt-conflict")
        ),
        "conflicting assertions must be retained with authoritative readback job, got {:?}",
        conflict_a.support
    );
}

#[test]
fn nothing_later_prefix_agreement_immutability_and_distinct_finality_cut() {
    let term = InformationTerm::pmus_rule_5_3_n_vii("replay");
    let oracle = SpecOracleEvaluator {
        require_both_pmus_conditions: true,
    };
    let recs = make_records(&[
        "POSE:mkt-rev",
        "PRELIM:mkt-rev:1/1", // seq 3 -> cut 4: preliminary ruling
        "FINAL:mkt-rev:EVENT_TIER_1:false:0/1", // seq 4 -> cut 5: final revision!
    ]);

    // Fold prefix through seq 3 (cut 4).
    let mut fold_prefix = Fold::new(&oracle, &TriggerPosingRule, &term);
    for r in &recs[..4] {
        fold_prefix.step_record(r).expect("step");
    }
    let prefix_cut = fold_prefix.cut();
    fold_prefix
        .assess_at_current_cut(PosingId(1), None, None)
        .expect("assess at cut 4");

    // Fold full tape through seq 4 (cut 5), assessing BOTH at cut 4 AND at cut 5.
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

    // Prefix agreement (§8): folding [0..4) equals restricting [0..5) to cut 4!
    verify_prefix_agreement(fold_prefix.dataset(), fold_full.dataset(), prefix_cut)
        .expect("prefix agreement");
    assert_no_posing_erased(fold_prefix.dataset(), fold_full.dataset(), prefix_cut.next)
        .expect("posing never erased");

    // Distinct ruling-as-issued cut (4) vs finality cut (5) (§2)!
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

    // Failing control 1: attempting to overwrite earlier assessment at cut 4 is refused!
    let mut mutated = first_est.clone();
    mutated.support = first_fin.support.clone();
    let err = fold_full
        .dataset_mut()
        .add_assessment(mutated)
        .expect_err("must refuse mutating past assessment");
    assert!(matches!(err, DatasetError::ContractViolation { .. }));

    // Failing control 2: citing future evidence (seq 4 at evaluation cut 4) is refused!
    let mut leaky = Assessment {
        posing_id: PosingId(1),
        evaluation_cut: prefix_cut,
        support: first_fin.support.clone(),
        censoring: Censoring::Uncensored,
        coverage_refs: Vec::new(),
        evidence_seqs: vec![Seq(4)], // seq 4 is NOT < cut 4!
        arrivals: Vec::new(),
        temporal_order: TemporalOrder::ExactEqual {
            evidence_seqs: Vec::new(),
        },
        authority_lineage: Vec::new(),
    };
    // Build fresh dataset at cut 5 to isolate the future-evidence guard.
    let mut fresh = Dataset::new(
        fold_full.cut(),
        oracle.version_digest(),
        TriggerPosingRule.rule_digest(),
        Digest::of(b"p"),
    );
    fresh
        .add_posing(fold_full.dataset().posings()[&PosingId(1)].clone())
        .expect("add posing");
    leaky.evaluation_cut = prefix_cut;
    let leak_err = fresh
        .add_assessment(leaky)
        .expect_err("must refuse future evidence seq >= evaluation_cut");
    assert!(matches!(leak_err, DatasetError::CutViolation { .. }));

    // Failing control 3: Forecast publication_cut preceding posing input_cut is refused!
    let bad_forecast = Forecast {
        id: ForecastId(1),
        posing_id: PosingId(1),
        model_id: "bison-1".to_owned(),
        model_version: "0.1".to_owned(),
        scope_id: "s1".to_owned(),
        publication_cut: Cut::empty(), // precedes input_cut = 3!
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
fn permitted_information_rule_5_3_n_vii_and_sierra_existence_leak_control() {
    let term = InformationTerm::pmus_rule_5_3_n_vii("straight_book_pricing");
    // Tape A has 1 live (unclosed) barred RFQ; Tape B has 3 live barred RFQs at different times
    // with completely different payloads, and BOTH have identical permitted public trades!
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

    let classify = |rec: &Record| -> RecordClearance {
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

    // Unreleased cut (no RFQ closure/trade established yet): even though raw tapes differ in
    // length, barred existence, payloads, and timestamps, PermittedPrefix MUST be bit-identical!
    let no_releases = BTreeSet::new();
    let (proj_a, cust_a) = project_permitted_prefix(
        term.clone(),
        Cut {
            next: Seq(u64::try_from(tape_a.len()).expect("len")),
            digest: Digest::of(b"raw-tape-a"),
        },
        &tape_a,
        &no_releases,
        false,
        classify,
    );
    let (proj_b, cust_b) = project_permitted_prefix(
        term.clone(),
        Cut {
            next: Seq(u64::try_from(tape_b.len()).expect("len")),
            digest: Digest::of(b"raw-tape-b"),
        },
        &tape_b,
        &no_releases,
        false,
        classify,
    );
    assert_eq!(cust_a.barred_count_redacted, 1);
    assert_eq!(cust_b.barred_count_redacted, 3);
    assert_eq!(proj_a.projection_digest, proj_b.projection_digest);
    assert_eq!(proj_a.entries, proj_b.entries);

    // Properly factored 7-axis pipeline reading ONLY `PermittedPrefix` passes!
    let run_factored =
        |proj: &dataset::permission::PermittedPrefix| -> (CompositionLineage, usize) {
            let d = proj.projection_digest;
            let lin = CompositionLineage {
                term: proj.term.clone(),
                query_family_digest: d,
                posing_schedule_and_eligibility_digest: d,
                admitted_target_evidence_digest: d,
                init_and_loaded_state_digest: d,
                fitting_and_selection_digest: d,
                scope_selection_digest: d,
                randomness_seed_digest: d,
                decision_read_digest: d,
            };
            (lin, proj.entries.len())
        };
    let (lin_a, out_a) = run_factored(&proj_a);
    let (lin_b, out_b) = run_factored(&proj_b);
    verify_factored_composition(&proj_a, &proj_b, &lin_a, &lin_b, &out_a, &out_b)
        .expect("factored composition must pass");

    // Failing control (`sierra`'s §3/§8 existence-leak witness): a posing rule whose eligibility
    // fires on the existence of a barred record shifts the training count (1 vs 3)!
    let leaky_out_a =
        proj_a.entries.len() + usize::try_from(cust_a.barred_count_redacted).expect("u");
    let leaky_out_b =
        proj_b.entries.len() + usize::try_from(cust_b.barred_count_redacted).expect("u");
    let err =
        verify_factored_composition(&proj_a, &proj_b, &lin_a, &lin_b, &leaky_out_a, &leaky_out_b)
            .expect_err("existence leak must fail factoring check");
    assert!(matches!(err, DatasetError::FactoringViolation { .. }));

    // Release at evidenced cut: once `rfq:rfq-1` closure is established, rfq-1 enters cleanly!
    let mut released = BTreeSet::new();
    released.insert("rfq:rfq-1".to_owned());
    let (proj_a_rel, cust_a_rel) = project_permitted_prefix(
        term,
        Cut {
            next: Seq(u64::try_from(tape_a.len()).expect("len")),
            digest: Digest::of(b"raw-tape-a-rel"),
        },
        &tape_a,
        &released,
        false,
        classify,
    );
    assert_eq!(cust_a_rel.barred_count_redacted, 0);
    assert_eq!(proj_a_rel.entries.len(), proj_a.entries.len() + 1);
}

#[test]
fn coverage_real_slice_tape_sequence_breaks_and_holes() {
    // 1. Fold REAL committed `.tape` segments in `/Users/owenwassmer/dev/semarb/data/slice/tape`!
    let slice_dir = Path::new("/Users/owenwassmer/dev/semarb/data/slice/tape");
    assert!(
        slice_dir.is_dir(),
        "expected real tape slice at {}",
        slice_dir.display()
    );
    let term = InformationTerm::pmus_rule_5_3_n_vii("coverage_audit");
    let oracle = SpecOracleEvaluator {
        require_both_pmus_conditions: true,
    };
    let mut fold = Fold::new(&oracle, &TriggerPosingRule, &term);
    let processed = fold
        .fold_tape_directory(slice_dir, Some(50_000))
        .expect("fold real data/slice/tape");
    assert_eq!(processed, 50_000);
    assert!(!fold.coverage().runs.is_empty());
    assert!(!fold.coverage().streams.is_empty());

    // Every imported stream in `data/slice/tape` MUST have `ImportedRequiresAttestation` with
    // `attestation_ref: None` until explicitly attached (papa's correction in chunk_20!).
    let mut saw_imported = false;
    for s in fold.coverage().streams.values() {
        if let WriterCoverageBasis::ImportedRequiresAttestation {
            attestation_ref, ..
        } = &s.basis
        {
            saw_imported = true;
            assert_eq!(attestation_ref, &None);
            assert!(
                !fold
                    .coverage()
                    .stream_covers_unbroken(s.stream_id, s.opened_seq, Seq(100)),
                "unattested imported stream must never claim unbroken coverage"
            );
        }
    }
    assert!(saw_imported, "expected imported writers in data/slice/tape");

    // 2. Sierra's PID 33610 vs PID 36231 sequence-break witness (§4):
    //    PID 33610 (no `breaks` field) cannot distinguish contiguous from drop+duplicate!
    let pid33610_span = SequenceSpanReport {
        subscription_id: 1,
        first_seq: 100,
        last_seq: 109,
        frames_observed: 10,
        breaks: None,
        unsequenced_frames: 0,
    };
    assert!(matches!(
        classify_sequence_span(pid33610_span, "kalshi.ws_v2.sid_seq"),
        ContinuityProof::UnverifiedBreaks { .. }
    ));

    //    PID 36231 with `breaks == Some(0)` establishes ContiguousSequence!
    let pid36231_clean = SequenceSpanReport {
        subscription_id: 1,
        first_seq: 6_416_714,
        last_seq: 6_422_329,
        frames_observed: 5_616,
        breaks: Some(0),
        unsequenced_frames: 0,
    };
    assert!(matches!(
        classify_sequence_span(pid36231_clean, "kalshi.ws_v2.sid_seq"),
        ContinuityProof::ContiguousSequence { .. }
    ));

    //    PID 36231 with 1 dropped frame + 1 duplicate frame has `last - first + 1 == frames`
    //    YET `breaks == Some(2)` -> MUST be classified as GapOrDuplicateDetected!
    let drop_plus_dup = SequenceSpanReport {
        subscription_id: 1,
        first_seq: 100,
        last_seq: 109,
        frames_observed: 10,
        breaks: Some(2),
        unsequenced_frames: 0,
    };
    assert_eq!(
        classify_sequence_span(drop_plus_dup, "kalshi.ws_v2.sid_seq"),
        ContinuityProof::GapOrDuplicateDetected {
            breaks: 2,
            unsequenced_frames: 0,
            span_delta_mismatch: false,
        }
    );

    // 3. Failing controls (§8): `tape/held` capture hole vs keep-filtered key!
    let mut cov = CoverageState::new();
    let r0 = Record {
        seq: Seq(0),
        at: stamp(100, 100),
        what: What::Began(at_receipt_run(500)),
    };
    let r1 = Record {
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
    };
    let r2 = Record {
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
    };
    let mut c = Cut::empty();
    for r in [&r0, &r1, &r2] {
        c = c.after(r.at, &r.what).expect("cut");
        cov.take_record(r, c);
    }
    cov.set_stream_attestation(
        StreamId(Seq(1)),
        KeepClass::Whole,
        classify_sequence_span(pid36231_clean, "kalshi.ws_v2.sid_seq"),
    );
    cov.set_stream_attestation(
        StreamId(Seq(2)),
        KeepClass::KeyedHashMod {
            key_field: "market_ticker".to_owned(),
            divisor: 20,
            remainder: 0,
        },
        classify_sequence_span(pid36231_clean, "kalshi.ws_v2.sid_seq"),
    );

    // A key outside the 1-in-20 keep class makes the join Incomplete ("filtered, not lost"),
    // NOT a continuity gap!
    let pop: BTreeSet<String> = ["MKT-KEPT".to_owned(), "MKT-FILTERED".to_owned()]
        .into_iter()
        .collect();
    let join = check_join_completeness(
        &cov,
        JoinScope {
            left: StreamId(Seq(1)),
            right: StreamId(Seq(2)),
            from_seq: Seq(2),
            to_seq: Seq(10),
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
    assert!(
        matches!(join, JoinCompleteness::Incomplete { ref reasons } if reasons.iter().any(|r| r.contains("filtered, not lost"))),
        "keep-filtered key must be reported as filtered, not lost: {join:?}"
    );

    // Now emit `tape/held`: unbroken coverage MUST drop to false (capture hole never read as clean!).
    let r3 = Record {
        seq: Seq(3),
        at: stamp(103, 400),
        what: What::Stated {
            run: RunId(Seq(0)),
            channel: TAPE_HELD_CHANNEL.to_owned(),
            bytes: b"held=50".to_vec(),
        },
    };
    c = c.after(r3.at, &r3.what).expect("cut");
    cov.take_record(&r3, c);
    assert!(!cov.stream_covers_unbroken(StreamId(Seq(1)), Seq(2), Seq(10)));
}

#[test]
fn clock_precision_overlap_and_unbridged_domains() {
    let kalshi_clock = ClockDomain::OriginClock {
        origin: "kalshi".to_owned(),
        clock_name: "venue_utc".to_owned(),
    };
    // Kalshi determination in whole seconds: 1796600000s spans [1796600000.000s, 1796600000.999999999s]
    let det = Instant {
        domain: kalshi_clock.clone(),
        value_ns: 1_796_600_000_000_000_000,
        precision: TimePrecision::Seconds,
    };
    // Kalshi trade at 1796600000.450s (millisecond precision) lies INSIDE the determination second!
    let trade = Instant {
        domain: kalshi_clock,
        value_ns: 1_796_600_000_450_000_000,
        precision: TimePrecision::Milliseconds,
    };
    assert!(
        matches!(
            compare_instants(&det, &trade, &[]),
            TemporalOrder::BoundedOverlap { .. }
        ),
        "whole-second determination and intra-second ms trade MUST report BoundedOverlap"
    );

    // Different unbridged clock domains MUST return Uncomparable naming the acquisition job.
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

    // Adding an attested bridge (±50 ms) proves `det < host_receipt` strictly!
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
fn three_claim_scoring_and_sierra_ville_failing_witnesses() {
    let half = ExactRat::new(1, 2).expect("1/2");

    // --- Claim A: Exact censoring bracket [s/n, (s+m)/n] & Brier bracket -------------------------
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
            revealed_outcome: None, // censored!
        },
        ScoredUnit {
            posing_id: PosingId(4),
            forecast_id: ForecastId(4),
            dependence_cluster: "ETH-15M-1800".to_owned(),
            issued_prob: ExactRat::new(4, 5).expect("4/5"),
            revealed_outcome: None, // censored!
        },
    ];
    let report = score_proper_population(Cut::empty(), &units).expect("score proper");
    assert_eq!(report.eligible_n, 4);
    assert_eq!(report.revealed_n, 2);
    assert_eq!(report.missing_n, 2);
    // s = 1, m = 2, n = 4 => [1/4, 3/4] EXACT!
    assert_eq!(
        report.population_frequency_bracket,
        (
            ExactRat::new(1, 4).expect("1/4"),
            ExactRat::new(3, 4).expect("3/4")
        )
    );
    // Revealed Brier: ((3/4 - 1)^2 + (1/4 - 0)^2) / 2 = (1/16 + 1/16) / 2 = 1/16 EXACT!
    assert_eq!(
        report.revealed_brier,
        Some(ExactRat::new(1, 16).expect("1/16"))
    );
    assert_eq!(report.cluster_counts["BTC-15M-1745"], (2, 2));
    assert_eq!(report.cluster_counts["ETH-15M-1800"], (2, 0));

    // --- Claim B: Escrow e-process + sierra's two failing witnesses (§5 & §8) --------------------
    let fair_coin_null = NullLawCheck {
        null_law_name: "fair_coin_Y".to_owned(),
        atoms: vec![
            JointNullAtom {
                state_label: "Y=0".to_owned(),
                probability: half,
                effective_factor: ExactRat::ZERO,
            },
            JointNullAtom {
                state_label: "Y=1".to_owned(),
                probability: half,
                effective_factor: ExactRat::from_int(2),
            },
        ],
    };
    let mut escrow = EscrowEProcess::new(ExactRat::from_int(100)).expect("init escrow");
    escrow
        .open_ticket(
            TicketId(1),
            PosingId(1),
            Cut::empty(),
            ExactRat::from_int(40),
            std::slice::from_ref(&fair_coin_null),
        )
        .expect("valid ticket opens");
    assert_eq!(escrow.free_wealth, ExactRat::from_int(60));
    assert_eq!(
        escrow.total_wealth().expect("total"),
        ExactRat::from_int(100)
    );

    // Nonnegative capital guard: trying to stake 70 > 60 free wealth MUST fail!
    assert!(matches!(
        escrow.open_ticket(
            TicketId(2),
            PosingId(2),
            Cut::empty(),
            ExactRat::from_int(70),
            &[fair_coin_null],
        ),
        Err(DatasetError::ScoringViolation { .. })
    ));

    // Settle ticket 1 with factor 2 -> payout 80, free wealth becomes 140!
    let payout = escrow
        .settle_ticket(TicketId(1), Cut::empty(), ExactRat::from_int(2))
        .expect("settle");
    assert_eq!(payout, ExactRat::from_int(80));
    assert_eq!(escrow.free_wealth, ExactRat::from_int(140));

    // FAILING WITNESS 1 (sierra, §5): selective refund when unrevealed with R = Y!
    // Y = 0 (prob 1/2): R = 0 -> refunded (factor 1);
    // Y = 1 (prob 1/2): R = 1 -> paid B = 2Y = 2 (factor 2);
    // Mean factor = 1/2 * 1 + 1/2 * 2 = 3/2 > 1 -> MUST FAIL!
    let selective_refund_witness = NullLawCheck {
        null_law_name: "sierra_selective_refund_R_eq_Y".to_owned(),
        atoms: vec![
            JointNullAtom {
                state_label: "Y=0,R=0(refunded)".to_owned(),
                probability: half,
                effective_factor: ExactRat::ONE,
            },
            JointNullAtom {
                state_label: "Y=1,R=1(paid 2Y)".to_owned(),
                probability: half,
                effective_factor: ExactRat::from_int(2),
            },
        ],
    };
    let err_refund = verify_supermartingale_null_laws(&[selective_refund_witness])
        .expect_err("selective refund witness (mean 3/2) MUST fail");
    assert!(
        err_refund.to_string().contains("3/2 > 1"),
        "expected exact 3/2 bound failure, got: {err_refund}"
    );

    // FAILING WITNESS 2 (sierra, §5): correlated product of two deterministically equal tickets!
    // Y1 = Y2 ~ Bern(1/2); independent factors 2*Y1 and 2*Y2 -> product = 4*Y1*Y2:
    // Y = 0 (prob 1/2): factor 0;
    // Y = 1 (prob 1/2): factor 4;
    // Mean factor = 1/2 * 0 + 1/2 * 4 = 2 > 1 -> MUST FAIL!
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
    assert!(
        err_corr.to_string().contains("2 > 1"),
        "expected exact 2 bound failure, got: {err_corr}"
    );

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
}

#[test]
fn reencoding_preserves_semantic_assessments_while_binding_distinct_custody_digests() {
    let term = InformationTerm::pmus_rule_5_3_n_vii("reencode");
    let oracle = SpecOracleEvaluator {
        require_both_pmus_conditions: true,
    };

    // Encoding 1: AtReceipt native writer (PID 1001).
    let recs_native = make_records(&["POSE:mkt-reenc", "FINAL:mkt-reenc:EVENT_TIER_1:false:1/1"]);

    // Encoding 2: Imported JSON-lines writer (PID 67618, Carried::Unstated) with the exact same
    // licensed wire payloads!
    let mut recs_imported = recs_native.clone();
    recs_imported[0].what = What::Began(Run {
        process: 67_618,
        monotonic_clock: "nanoseconds of this host's monotonic clock, time.monotonic_ns".to_owned(),
        identity: Identity::Imported {
            format: tape::jsonl::FORMAT.to_owned(),
        },
    });
    recs_imported[1].what = What::Opened(Opened {
        run: RunId(Seq(0)),
        origin: "polymarket-us".to_owned(),
        channel: "ws/markets:books".to_owned(),
        carried: Carried::Unstated,
    });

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

    // Physical custody digests MUST differ (distinct encodings!), while semantic assessments MUST
    // match identically!
    assert_ne!(fold1.cut().digest, fold2.cut().digest);
    verify_reencoding_semantic_equivalence(fold1.dataset(), fold2.dataset(), &[PosingId(1)])
        .expect("semantic assessments must be invariant to physical re-encoding");

    // Verify `ExactRat` handles large cross-multiplied comparisons without overflow!
    let a = ExactRat::new(i128::MAX / 4, i128::MAX / 2).expect("a");
    let b = ExactRat::new(1, 2).expect("1/2");
    assert!(a < b);
    let mut map = BTreeMap::new();
    map.insert(a, "less");
    map.insert(b, "half");
    assert_eq!(map.len(), 2);
}
