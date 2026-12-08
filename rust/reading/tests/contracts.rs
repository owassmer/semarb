//! Kernel-native contract & failing-control suite for `rust/reading` (System One feed on
//! arbitrary-precision `exact::num::Q`, opaque `EntityKey`, `S1RPLY02`, and `Dataset`-sealed
//! `ProvenanceAtom`).
//!
//! Exercises:
//! 1. Lossless byte-span unitizer + `PayloadStore` + real 148 Kalshi buy-basket rule variants +
//!    order-independent canonical digest + tamper/withdrawal failing controls;
//! 2. Belnap `N4` bilattice (`ev_merge`, `norm_merge`, `override_with`);
//! 3. Cyclic bidirectional DBSP corpus closure (`bi_closure`, `pull_only_closure` failing control,
//!    `viterbi_reachability`, `DbspClosureIndex::apply_edge_delta`);
//! 4. Fréchet / Kleene / closure-verified `CashCompletionCorrespondence` + non-convex credal choice;
//! 5. `Dataset`-sealed `ProvenanceAtom::verified_on` & constructive `OmittedInfluenceCertificate` +
//!    decisive / uncovered-tail failing controls;
//! 6. 100% I/O-free `WellPosedQuestion`, `FramingConservativity::verify_from_ontology_schema`,
//!    `S1RPLY02` `RecordedModelReply::from_system_one_assertion` + digest-tamper control, and
//!    prefix-authenticated `JudgmentPublication::authenticated` + backdated-cut control.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use dataset::clock::{precision_ms, ClockId, ClockInstant};
use dataset::coverage::CoverageClaimId;
use dataset::evaluator::{
    AssertionForce, AssertionPayload, DeskReaderRecord, EntryOrigin, EstablishedAssertion,
    EvaluatedPermittedQuery, PermittedAssertionView, PermittedCensoring, PermittedCoverageSummary,
    PermittedSupport, PosingProposal, PosingRule, ProvenanceStratum, RawRecordEvaluator,
    RecordEvaluation, RestrictedAssessor, ViewAttribution,
};
use dataset::fold::Fold;
use dataset::num_util::{int_from_i64, q_ratio_i128, q_to_ratio_string};
use dataset::objects::{EntityKey, EntityKind, OpenPremise};
use dataset::DatasetError;
use exact::num::Q;
use reading::bilattice::{ev_merge, norm_merge, override_with, EpistemicValue};
use reading::client::{
    leaf_judgment_from_taped_reply, FramingConservativity, JudgmentPublication, RecordedModelReply,
    WellPosedQuestion,
};
use reading::closure::{
    bi_closure, pull_only_closure, viterbi_reachability, DbspClosureIndex, DependencyGraph,
    IncomingPushCoverage,
};
use reading::compose::{
    evaluate_credal_choices, frechet_and, frechet_or, kleene_and, kleene_not, kleene_or,
    CashCompletionCorrespondence, CashCompletionWorld, FiniteCredalFamily, Kleene3,
    TableBracketGrade, TextDisposition,
};
use reading::passage::{
    extract_block_spans, unitize_lossless, PayloadStore, SourceBindingMap, SourceStatus,
    SourceVersionBinding, WriterScopedSourceId,
};
use reading::tail::{
    evaluate_tail_decisiveness, OmittedInfluenceCertificate, OmittedInfluenceEvent, OutcomeBracket,
    ProvenanceAtom, TailDecision,
};
use tape::record::{
    Carried, Cut, Digest, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What,
};

fn q(n: i128, d: u128) -> Q {
    q_ratio_i128(n, d).expect("valid Q")
}

fn assert_q_eq(actual: &Q, expected: &Q) {
    assert!(
        actual == expected,
        "Q mismatch: actual={} expected={}",
        q_to_ratio_string(actual),
        q_to_ratio_string(expected)
    );
}

fn repo_doc_path(rel: &str) -> std::path::PathBuf {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let local = manifest_dir
        .parent()
        .expect("rust/")
        .parent()
        .expect("repo root")
        .join(rel);
    if local.exists() {
        return local;
    }
    manifest_dir
        .parent()
        .expect("rust/")
        .parent()
        .expect("repo root")
        .parent()
        .expect("dev/")
        .join("semarb")
        .join(rel)
}

#[test]
fn payload_store_lossless_unitizer_and_148_real_kalshi_rule_variants() {
    let rules_path =
        repo_doc_path("docs/local/audits/code-review/scripts/148_baskets_verbatim_rules.txt");
    let raw_text = fs::read_to_string(&rules_path).expect("read 148_baskets_verbatim_rules.txt");

    let mut variants: Vec<(String, String)> = Vec::new();
    let mut current_key: Option<String> = None;
    let mut current_body = String::new();
    // A line of the file is cut at its whitespace: a basket's heading is `=== [...]`, and one of
    // its rule's variants begins `-- Variant`.
    for line in raw_text.lines() {
        let mut words = line.split_whitespace();
        let (first, second) = (words.next(), words.next());
        let is_heading = first == Some("===");
        let is_variant = first == Some("--") && second == Some("Variant");
        if is_heading || is_variant {
            if let Some(k) = current_key.take() {
                if !current_body.trim().is_empty() {
                    variants.push((k, std::mem::take(&mut current_body)));
                }
            }
            if is_variant {
                current_key = Some(line.trim().to_owned());
            }
        } else if current_key.is_some() {
            current_body.push_str(line);
            current_body.push('\n');
        }
    }
    if let Some(k) = current_key.take() {
        if !current_body.trim().is_empty() {
            variants.push((k, current_body));
        }
    }
    assert!(variants.len() >= 100);

    let mut payloads = PayloadStore::new();
    let mut bindings_fwd = SourceBindingMap::new();
    let mut binding_list = Vec::with_capacity(variants.len());
    for (idx, (key, body)) in variants.iter().enumerate() {
        let digest = payloads.admit(body.as_bytes().to_vec()).expect("admit");
        let b = SourceVersionBinding {
            id: WriterScopedSourceId::new("kalshi", format!("variant:{idx}:{key}"), "v1"),
            payload_digest: digest,
            valid_from: None,
            valid_until: None,
            precedence: 1,
            status: SourceStatus::Active,
            extraction_ref: None,
            licensed_dependencies: Vec::new(),
        };
        let passages = unitize_lossless(&payloads, &b).expect("unitize");
        let mut rebuilt = String::new();
        for p in &passages {
            rebuilt.push_str(p.text(&payloads).expect("slice"));
        }
        assert_eq!(rebuilt.as_bytes(), body.as_bytes());
        let spans = extract_block_spans(&payloads, &b, 256).expect("spans");
        let mut span_rebuilt = String::new();
        for sp in &spans {
            span_rebuilt.push_str(sp.text(&payloads).expect("span slice"));
        }
        assert_eq!(span_rebuilt.as_bytes(), body.as_bytes());
        bindings_fwd.upsert(b.clone(), &payloads).expect("upsert");
        binding_list.push(b);
    }

    // Order-independence control!
    let mut bindings_rev = SourceBindingMap::new();
    for b in binding_list.iter().rev() {
        bindings_rev
            .upsert(b.clone(), &payloads)
            .expect("upsert rev");
    }
    assert_eq!(bindings_fwd.state_digest(), bindings_rev.state_digest());

    // Failing control: withdrawn source passage MUST fail `verify_active_on`!
    let first_p = unitize_lossless(&payloads, &binding_list[0]).expect("u")[0].clone();
    first_p
        .verify_active_on(&payloads, &bindings_fwd)
        .expect("active ok");
    let mut withdrawn = binding_list[0].clone();
    withdrawn.status = SourceStatus::Withdrawn {
        withdrawn_at_permitted_step: 99,
        reason: "superseded".to_owned(),
    };
    bindings_fwd.upsert(withdrawn, &payloads).expect("withdraw");
    assert!(
        first_p.verify_active_on(&payloads, &bindings_fwd).is_err(),
        "withdrawn source MUST NOT verify active!"
    );
}

#[test]
fn bilattice_n4_cyclic_dbsp_closure_and_credal_composition() {
    // Catala default-bilattice invariants (`evVsNormAlgebraicObstruction`, `kFactVsKRuleOverrideSeparation`)!
    assert_eq!(
        ev_merge(
            EpistemicValue::UnassertedRecord,
            EpistemicValue::Value(true)
        ),
        EpistemicValue::Value(true)
    );
    // `ev_merge` is idempotent on equal facts, `KFact` on disagreement:
    assert_eq!(
        ev_merge(EpistemicValue::Value(true), EpistemicValue::Value(true)),
        EpistemicValue::Value(true)
    );
    let kfact = ev_merge(EpistemicValue::Value(true), EpistemicValue::Value(false));
    assert!(matches!(kfact, EpistemicValue::KFact { .. }));
    // `norm_merge` is NON-idempotent even on equal values (two firing exceptions -> KRule!):
    let krule = norm_merge(
        (EpistemicValue::Value(true), "rule_a"),
        (EpistemicValue::Value(true), "rule_b"),
    );
    assert!(matches!(krule, EpistemicValue::KRule { .. }));
    // `override_with`: higher rule cleanly resolves `KRule`, NEVER overrides `KFact`!
    assert_eq!(
        override_with(EpistemicValue::Value(false), krule),
        EpistemicValue::Value(false)
    );
    assert!(matches!(
        override_with(EpistemicValue::Value(false), kfact),
        EpistemicValue::KFact { .. }
    ));

    // Cyclic push/pull DBSP closure + pull-only failing control!
    let a = WriterScopedSourceId::new("kalshi", "base", "v1");
    let b = WriterScopedSourceId::new("kalshi", "amend", "v1");
    let c = WriterScopedSourceId::new("kalshi", "unrelated", "v1");
    let mut graph = DependencyGraph::new();
    graph.add_node(a.clone());
    graph.add_node(b.clone());
    graph.add_node(c.clone());
    // External amendment `b` pushes onto `a` (without `a` pulling `b`!) -> pull-only misses `b`!
    graph.add_push(b.clone(), a.clone());
    graph.add_pull(b.clone(), a.clone());

    let cov = IncomingPushCoverage::Covered {
        governing_authorities: BTreeSet::from(["kalshi".to_owned()]),
        coverage_claim_ids: vec![CoverageClaimId(1)],
        permitted_step: 1,
    };
    let pull_only = pull_only_closure(&graph, std::slice::from_ref(&a));
    assert!(
        !pull_only.contains(&b),
        "pull-only control MUST miss external push amendment b!"
    );
    let bi = bi_closure(&graph, std::slice::from_ref(&a), cov.clone());
    assert!(bi.licenses_full_corpus_closure());
    assert!(bi.closed_nodes.contains(&a) && bi.closed_nodes.contains(&b));
    assert!(!bi.closed_nodes.contains(&c));

    let vmap = viterbi_reachability(
        &graph,
        std::slice::from_ref(&a),
        &BTreeMap::from([((b.clone(), a.clone()), q(9, 10))]),
    )
    .expect("viterbi");
    assert_q_eq(vmap.get(&b).expect("viterbi b"), &q(9, 10));

    let mut dbsp = DbspClosureIndex::new();
    dbsp.insert_question("qA", vec![a.clone()], &graph, cov.clone(), |_| {
        Digest::of(b"qa")
    });
    dbsp.insert_question("qC", vec![c.clone()], &graph, cov.clone(), |_| {
        Digest::of(b"qc")
    });
    let mod_nodes = BTreeSet::from([b.clone()]);
    let rep = dbsp.apply_edge_delta(&mod_nodes, &[], &[], &[], &[], &graph, &cov, false, |_| {
        Digest::of(b"qa2")
    });
    assert!(rep.recomputed_questions.contains(&"qA".to_owned()));
    assert!(rep.preserved_zero_work_questions.contains(&"qC".to_owned()));

    // Fréchet / Kleene / closure-verified CashCompletionCorrespondence on arbitrary-precision Q!
    assert_eq!(kleene_not(Kleene3::Unknown), Kleene3::Unknown);
    assert_eq!(kleene_and(Kleene3::False, Kleene3::Unknown), Kleene3::False);
    assert_eq!(kleene_or(Kleene3::True, Kleene3::Unknown), Kleene3::True);
    let f_and = frechet_and(&[q(7, 10), q(6, 10)], "and_scope").expect("frechet and");
    assert_q_eq(&f_and.lo, &q(3, 10));
    assert_q_eq(&f_and.hi, &q(6, 10));
    let f_or = frechet_or(&[q(2, 10), q(3, 10)], "or_scope").expect("frechet or");
    assert_q_eq(&f_or.lo, &q(3, 10));
    assert_q_eq(&f_or.hi, &q(5, 10));

    let mut payloads = PayloadStore::new();
    let mut bindings = SourceBindingMap::new();
    let dig_a = payloads
        .admit(b"Base rule: pay $1 on YES.".to_vec())
        .expect("admit a");
    let dig_b = payloads
        .admit(b"Amendment: pay $0 on VOID.".to_vec())
        .expect("admit b");
    let bind_a = SourceVersionBinding {
        id: a.clone(),
        payload_digest: dig_a,
        valid_from: None,
        valid_until: None,
        precedence: 1,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let bind_b = SourceVersionBinding {
        id: b.clone(),
        payload_digest: dig_b,
        valid_from: None,
        valid_until: None,
        precedence: 2,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    bindings.upsert(bind_a.clone(), &payloads).expect("up a");
    bindings.upsert(bind_b.clone(), &payloads).expect("up b");
    let pa = unitize_lossless(&payloads, &bind_a).expect("pa");
    let pb = unitize_lossless(&payloads, &bind_b).expect("pb");

    let corr = CashCompletionCorrespondence::new(
        vec!["leg1".to_owned(), "leg2".to_owned()],
        vec![
            CashCompletionWorld {
                world_id: "w_yes".to_owned(),
                payout_vector: vec![q(1, 1), Q::zero()],
                citing_passages: pa,
            },
            CashCompletionWorld {
                world_id: "w_void".to_owned(),
                payout_vector: vec![Q::zero(), Q::zero()],
                citing_passages: pb,
            },
        ],
    )
    .expect("corr");
    let br = corr
        .evaluate_checked_provenance_bracket(
            &[q(1, 1), q(1, 1)],
            &q(1, 2),
            &payloads,
            &bindings,
            &bi,
        )
        .expect("checked bracket");
    assert_eq!(br.grade, TableBracketGrade::ClosureVerifiedTableOnly);
    assert_q_eq(&br.min_gross_payout, &Q::zero());
    assert_q_eq(&br.max_gross_payout, &Q::one());
    assert_eq!(br.adversarial_witness_world_id, "w_void");

    // Failing control: uncovered incoming push MUST refuse `evaluate_checked_provenance_bracket`!
    let uncovered_bi = bi_closure(
        &graph,
        std::slice::from_ref(&a),
        IncomingPushCoverage::Uncovered {
            missing_authorities: vec!["kalshi".to_owned()],
            acquisition_job: "fetch_amendments".to_owned(),
        },
    );
    assert!(corr
        .evaluate_checked_provenance_bracket(
            &[q(1, 1), q(1, 1)],
            &q(1, 2),
            &payloads,
            &bindings,
            &uncovered_bi,
        )
        .is_err());

    // Non-convex credal choice: action 2 (middle hedge) is maximal & interval-undominated but NOT E-admissible!
    let credal = FiniteCredalFamily::new(vec![vec![q(9, 10), q(1, 10)], vec![q(1, 10), q(9, 10)]])
        .expect("credal");
    let choices = evaluate_credal_choices(
        &credal,
        &[
            vec![q(10, 1), Q::zero()], // opt under law 0
            vec![Q::zero(), q(10, 1)], // opt under law 1
            vec![q(4, 1), q(4, 1)],    // maximal but never unique optimal!
        ],
    )
    .expect("choices");
    assert_eq!(choices.e_admissible, vec![0, 1]);
    assert_eq!(choices.maximal, vec![0, 1, 2]);
}

struct ReadingTestEval {
    schema_bytes: Vec<u8>,
    question_digest: Digest,
    request_digest: Digest,
    reply_payload: Vec<u8>,
    schema_force: AssertionForce,
}

impl RawRecordEvaluator for ReadingTestEval {
    fn version_digest(&self) -> Digest {
        Digest::of(b"reading-test-eval-v5")
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        stream: Option<&Opened>,
        cut_after: Cut,
    ) -> Result<RecordEvaluation, DatasetError> {
        let Some(_opened) = stream else {
            return Ok(RecordEvaluation::What(Vec::new()));
        };
        let What::Received { frame, .. } = &record.what else {
            return Ok(RecordEvaluation::What(Vec::new()));
        };
        let tag = std::str::from_utf8(&frame.bytes).expect("utf8");
        let ent = EntityKey::opaque(EntityKind::VenueListing, b"kalshi", b"MKT-READ");
        match tag {
            "schema" => Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                record_seq: record.seq,
                origin: EntryOrigin {
                    valid_time: None,
                    row_id: "ont.schema".to_owned(),
                    row_version: "v5".to_owned(),
                    stratum: ProvenanceStratum::CorpusDecl,
                    lineage: vec!["ontology".to_owned()],
                    party: None,
                },
                view: ViewAttribution {
                    force: self.schema_force,
                    usable_from_cut: cut_after.next,
                    releases_condition: None,
                },
                entity: ent,
                payload: AssertionPayload::DeskReader(DeskReaderRecord::OntologySchema {
                    schema_tag: "semarb-ontology-v5".to_owned(),
                    canonical_bytes: self.schema_bytes.clone(),
                }),
                occurrence_id: None,
                revises: None,
                arrival: None,
            }])),
            "s1_reply" => Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                record_seq: record.seq,
                origin: EntryOrigin {
                    valid_time: None,
                    row_id: "s1.reply".to_owned(),
                    row_version: "v5".to_owned(),
                    stratum: ProvenanceStratum::NormConseq,
                    lineage: vec!["bison-1".to_owned()],
                    party: None,
                },
                view: ViewAttribution {
                    force: AssertionForce::Reportive,
                    usable_from_cut: cut_after.next,
                    releases_condition: None,
                },
                entity: ent,
                payload: AssertionPayload::DeskReader(DeskReaderRecord::SystemOneReply {
                    question_digest: self.question_digest,
                    request_digest: self.request_digest,
                    reply_digest: Digest::of(&self.reply_payload),
                    deployment_id: "bison-prod".to_owned(),
                    model_version: "bison-1".to_owned(),
                    payload_bytes: self.reply_payload.clone(),
                }),
                occurrence_id: None,
                revises: None,
                arrival: None,
            }])),
            "law_atom" => Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                record_seq: record.seq,
                origin: EntryOrigin {
                    valid_time: None,
                    row_id: "law.atom".to_owned(),
                    row_version: "v5".to_owned(),
                    stratum: ProvenanceStratum::NormConseq,
                    lineage: vec!["law".to_owned()],
                    party: None,
                },
                view: ViewAttribution {
                    force: AssertionForce::Constitutive,
                    usable_from_cut: cut_after.next,
                    releases_condition: None,
                },
                entity: ent,
                payload: AssertionPayload::DeskReader(DeskReaderRecord::LawFamilyAtomBound {
                    atom_id: "amendment_override".to_owned(),
                    law_family_digest: Digest::of(b"law-v5"),
                    max_prob_in_admitted_family: q(3, 100),
                }),
                occurrence_id: None,
                revises: None,
                arrival: None,
            }])),
            _ => Ok(RecordEvaluation::What(Vec::new())),
        }
    }
}

struct NoopRule;
impl PosingRule for NoopRule {
    fn rule_id(&self) -> &str {
        "noop"
    }
    fn rule_version(&self) -> &str {
        "v5"
    }
    fn rule_digest(&self) -> Digest {
        Digest::of(b"noop-rule")
    }
    fn propose_posings(
        &self,
        _: &PermittedAssertionView<'_>,
        _: &mut u64,
    ) -> Result<Vec<PosingProposal>, DatasetError> {
        Ok(Vec::new())
    }
}

struct NoopAssessor;
impl RestrictedAssessor for NoopAssessor {
    fn assessor_digest(&self) -> Digest {
        Digest::of(b"noop-assessor")
    }
    fn assess_posing(
        &self,
        _: &PosingProposal,
        _: u64,
        _: &PermittedAssertionView<'_>,
        _: &PermittedCoverageSummary,
    ) -> Result<EvaluatedPermittedQuery, DatasetError> {
        Ok(EvaluatedPermittedQuery {
            support: PermittedSupport::Enclosure {
                lower: None,
                upper: None,
                compatible_values: None,
                open_premises: vec![OpenPremise {
                    premise: "noop".to_owned(),
                    job: "noop".to_owned(),
                }],
            },
            censoring: PermittedCensoring::RightCensored {
                prior_absence_evidence: None,
                still_due_horizon: None,
            },
            coverage_refs: Vec::new(),
            evidence_projected_indices: Vec::new(),
            authority_lineage: Vec::new(),
        })
    }
}

#[test]
fn lcf_sealed_s1rply02_framing_conservativity_and_dataset_sealed_tail_bounds() {
    let mut payloads = PayloadStore::new();
    let mut bindings = SourceBindingMap::new();
    let text = "Rule 1. Payout is $1.00 if the index closes above 90,000.\nRule 2. Void on halt.\n";
    let pdig = payloads.admit(text.as_bytes().to_vec()).expect("admit");
    let sid = WriterScopedSourceId::new("kalshi", "btc-rule", "v1");
    let bind_sid = SourceVersionBinding {
        id: sid.clone(),
        payload_digest: pdig,
        valid_from: None,
        valid_until: None,
        precedence: 1,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    bindings
        .upsert(bind_sid.clone(), &payloads)
        .expect("upsert");
    let passages = unitize_lossless(&payloads, &bind_sid).expect("unitize");

    let run = Run {
        process: 1,
        monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
        identity: Identity::AtReceipt {
            host: "desk".to_owned(),
            boot: "b1".to_owned(),
            binary: Digest::of(b"bin"),
        },
    };
    let r0 = Record {
        seq: Seq(0),
        at: Stamp {
            wall_ns: 1_000,
            monotonic_ns: 10,
        },
        what: What::Began(run),
    };
    let r1 = Record {
        seq: Seq(1),
        at: Stamp {
            wall_ns: 2_000,
            monotonic_ns: 20,
        },
        what: What::Opened(Opened {
            run: RunId(Seq(0)),
            origin: "s1".to_owned(),
            channel: "reader".to_owned(),
            carried: Carried::Unstated,
        }),
    };
    let r2 = Record {
        seq: Seq(2),
        at: Stamp {
            wall_ns: 3_000,
            monotonic_ns: 30,
        },
        what: What::Received {
            stream: StreamId(Seq(1)),
            frame: Frame {
                kind: 1,
                bytes: b"schema".to_vec(),
            },
        },
    };

    // Failing control: reportive OntologySchema MUST be rejected by FramingConservativity!
    let dummy_reply =
        RecordedModelReply::encode_canonical_payload(&[q(75, 100), q(20, 100)], &q(5, 100));
    let bad_eval = ReadingTestEval {
        schema_bytes: b"canonical-ontology-v5".to_vec(),
        question_digest: Digest::of(b"placeholder"),
        request_digest: Digest::of(b"placeholder"),
        reply_payload: dummy_reply.clone(),
        schema_force: AssertionForce::Reportive,
    };
    let mut bad_fold = Fold::unrestricted(&bad_eval, &NoopAssessor, &NoopRule);
    bad_fold.step_record(&r0).expect("r0");
    bad_fold.step_record(&r1).expect("r1");
    let bad_b = bad_fold.step_record_transition(&r2).expect("r2");
    assert!(FramingConservativity::verify_from_ontology_schema(
        "semarb-ontology-v5",
        &bad_b.newly_visible[0],
        &passages,
        &payloads,
        &bindings,
    )
    .is_err());

    // Positive: constitutive OntologySchema licenses FramingConservativity!
    let schema_eval = ReadingTestEval {
        schema_force: AssertionForce::Constitutive,
        ..bad_eval
    };
    let mut fold = Fold::unrestricted(&schema_eval, &NoopAssessor, &NoopRule);
    fold.step_record(&r0).expect("r0");
    fold.step_record(&r1).expect("r1");
    let b_schema = fold.step_record_transition(&r2).expect("r2");
    let framing = FramingConservativity::verify_from_ontology_schema(
        "semarb-ontology-v5",
        &b_schema.newly_visible[0],
        &passages,
        &payloads,
        &bindings,
    )
    .expect("verified framing");

    let valid_t = ClockInstant::new(
        ClockId::ExactClock {
            registry: b"kalshi".to_vec(),
            code: b"utc".to_vec(),
        },
        int_from_i64(10_000_000_000),
        precision_ms(),
    );
    let q_obj = WellPosedQuestion::<String>::new(
        "q-btc-rule-1",
        vec![EntityKey::opaque(
            EntityKind::VenueListing,
            b"kalshi",
            b"MKT-READ",
        )],
        passages,
        "semarb-ontology-v5",
        "Does BTC-rule pay $1.00?",
        framing,
        Some(valid_t),
        1,
        vec!["at_cut".to_owned()],
    )
    .expect("well posed");
    let req = q_obj
        .build_request(
            Digest::of(b"auth-req-v5"),
            "bison-1",
            vec!["YES".to_owned(), "NO".to_owned()],
        )
        .expect("req");
    let req_dig = req.canonical_digest();

    // Replay full tape with matching question_digest, request_digest, and constitutive law_atom!
    let full_eval = ReadingTestEval {
        schema_bytes: b"canonical-ontology-v5".to_vec(),
        question_digest: q_obj.question_digest(),
        request_digest: req_dig,
        reply_payload: dummy_reply,
        schema_force: AssertionForce::Constitutive,
    };
    let mut full_fold = Fold::unrestricted(&full_eval, &NoopAssessor, &NoopRule);
    let r3 = Record {
        seq: Seq(3),
        at: Stamp {
            wall_ns: 4_000,
            monotonic_ns: 40,
        },
        what: What::Received {
            stream: StreamId(Seq(1)),
            frame: Frame {
                kind: 1,
                bytes: b"s1_reply".to_vec(),
            },
        },
    };
    let r4 = Record {
        seq: Seq(4),
        at: Stamp {
            wall_ns: 5_000,
            monotonic_ns: 50,
        },
        what: What::Received {
            stream: StreamId(Seq(1)),
            frame: Frame {
                kind: 1,
                bytes: b"law_atom".to_vec(),
            },
        },
    };
    full_fold.step_record(&r0).expect("r0");
    full_fold.step_record(&r1).expect("r1");
    full_fold.step_record(&r2).expect("r2");
    let cut_before_reply = full_fold.cut();
    let b_reply = full_fold.step_record_transition(&r3).expect("r3");
    let b_atom = full_fold.step_record_transition(&r4).expect("r4");
    let cut_final = b_atom.tape_cut;

    // Decode taped `S1RPLY02` reply & authenticate `JudgmentPublication`!
    let (q_dig, reply) =
        RecordedModelReply::from_system_one_assertion(&b_reply.newly_visible[0]).expect("reply");
    assert_eq!(q_dig, q_obj.question_digest());
    assert_eq!(reply.probability_grid().len(), 2);
    assert_q_eq(&reply.probability_grid()[0], &q(75, 100));
    assert_q_eq(&reply.probability_grid()[1], &q(20, 100));
    assert_q_eq(reply.abstention_mass(), &q(5, 100));

    let leaf = leaf_judgment_from_taped_reply(
        &q_obj,
        &req,
        &b_reply.newly_visible[0],
        vec!["kalshi_rule".to_owned()],
    )
    .expect("leaf");
    assert_eq!(leaf.outcomes.len(), 3);
    assert!(matches!(leaf.outcomes[0].0, TextDisposition::Settled(ref s) if s == "YES"));
    assert!(matches!(
        leaf.outcomes[2].0,
        TextDisposition::NotSettledByText { .. }
    ));

    let pub_ok = JudgmentPublication::authenticated(
        full_fold.dataset(),
        "pub-1",
        q_obj.question_digest(),
        Digest::of(b"ans"),
        vec![pdig],
        cut_before_reply,
        cut_final,
        vec!["kalshi:rule".to_owned()],
    )
    .expect("auth pub");
    assert_eq!(pub_ok.availability_cut(), cut_final);

    // Failing control: backdated availability_cut < input_cut MUST be rejected!
    assert!(JudgmentPublication::authenticated(
        full_fold.dataset(),
        "pub-bad",
        q_obj.question_digest(),
        Digest::of(b"ans"),
        vec![pdig],
        cut_final,
        cut_before_reply,
        vec!["kalshi:rule".to_owned()],
    )
    .is_err());

    // `Dataset`-sealed `ProvenanceAtom::verified_on` positive + unrecorded seq failing control!
    let atom = ProvenanceAtom::verified_on(full_fold.dataset(), Seq(4), cut_final).expect("atom");
    assert!(ProvenanceAtom::verified_on(full_fold.dataset(), Seq(2), cut_final).is_err());

    let cert = OmittedInfluenceCertificate::new(vec![OmittedInfluenceEvent {
        event_id: "omitted-1".to_owned(),
        covers_difference_event: true,
        covered_passages: BTreeSet::from(["clause:9".to_owned()]),
        covering_atoms: vec![atom],
    }])
    .expect("cert");
    assert_q_eq(cert.omitted_mass_bound(), &q(3, 100));

    let brackets = BTreeMap::from([
        (
            "YES".to_owned(),
            OutcomeBracket::new(q(70, 100), q(80, 100)).expect("b_yes"),
        ),
        (
            "NO".to_owned(),
            OutcomeBracket::new(q(20, 100), q(30, 100)).expect("b_no"),
        ),
    ]);
    let unacquired = BTreeSet::from(["clause:9".to_owned()]);
    let dec = evaluate_tail_decisiveness(&brackets, &unacquired, Some(&cert), "fetch_clause_9")
        .expect("dec");
    assert!(matches!(dec, TailDecision::Decisive { ref winner, .. } if winner == "YES"));

    // Failing control: uncovered passage returns `UnboundedOmittedInfluence` (never decisive!).
    let unacquired_uncovered = BTreeSet::from(["clause:99".to_owned()]);
    let dec_uncov = evaluate_tail_decisiveness(
        &brackets,
        &unacquired_uncovered,
        Some(&cert),
        "fetch_clause_99",
    )
    .expect("dec uncov");
    assert!(matches!(
        dec_uncov,
        TailDecision::UnboundedOmittedInfluence { .. }
    ));
}
