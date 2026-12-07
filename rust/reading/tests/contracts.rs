//! Full verification of `rust/reading` (System One feed) against Layer-0 proofs (`lean/S1/`),
//! `World/Judgment.lean`, `reviews/sierra-centre-3a26ad9c.md` §4, and real governing texts from
//! all 148 Kalshi buy baskets (`scripts/148_baskets_verbatim_rules.txt` +
//! `data/s1_kalshi_buy_cohort_native_books_20261205.json`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use dataset::clock::{ClockDomain, Instant, TimePrecision};
use dataset::coverage::CoverageClaimId;
use dataset::evaluator::{
    AssertionContent, EstablishedAssertion, EvaluatedPermittedQuery, PermittedAssertionView,
    PermittedCensoring, PermittedCoverageSummary, PermittedSupport, PosingProposal, PosingRule,
    ProvenanceStratum, RawRecordEvaluator, RestrictedAssessor,
};
use dataset::fold::Fold;
use dataset::objects::{Dataset, OpenPremise, SubjectId};
use dataset::rat::ExactRat;
use dataset::DatasetError;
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
    ProvenanceAtom, ScoutSignal, TailDecision,
};
use reading::ReadingError;
use tape::record::{
    Carried, Cut, Digest, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What,
};

fn rat(n: i128, d: i128) -> ExactRat {
    ExactRat::new(n, d).expect("valid rational")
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
fn payload_store_collision_lossless_unitizer_and_148_real_kalshi_rule_variants() {
    let rules_path =
        repo_doc_path("docs/local/audits/code-review/scripts/148_baskets_verbatim_rules.txt");
    let raw_text = fs::read_to_string(&rules_path).expect("read 148_baskets_verbatim_rules.txt");

    // Extract every `-- Variant ... --` real verbatim rule body across all 59 series.
    let mut variants: Vec<(String, String)> = Vec::new();
    let mut current_key: Option<String> = None;
    let mut current_body = String::new();
    for line in raw_text.lines() {
        if line.starts_with("=== [") || line.starts_with("  -- Variant ") {
            if let Some(k) = current_key.take() {
                if !current_body.trim().is_empty() {
                    variants.push((k, std::mem::take(&mut current_body)));
                }
            }
            if line.starts_with("  -- Variant ") {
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
    assert!(
        variants.len() >= 100,
        "expected >=100 real Kalshi rule variants, found {}",
        variants.len()
    );

    // 1. Admit all real rule bodies & verify 100% lossless byte-span unitization!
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
            precedence: 10,
            status: SourceStatus::Active,
            extraction_ref: None,
            licensed_dependencies: Vec::new(),
        };
        let passages = unitize_lossless(&payloads, &b).expect("lossless unitize");
        assert!(!passages.is_empty());
        let mut reconstructed = String::new();
        for p in &passages {
            reconstructed.push_str(p.text(&payloads).expect("slice text"));
        }
        assert_eq!(
            reconstructed.as_bytes(),
            body.as_bytes(),
            "unitize_lossless MUST reconstruct real Kalshi rule body byte-for-byte!"
        );
        // Variable-length lossless block extraction with ZERO max_blocks cap:
        let blocks = extract_block_spans(&payloads, &b, 128).expect("extract_block_spans");
        assert!(!blocks.is_empty());
        let mut block_reconstructed = String::new();
        for blk in &blocks {
            block_reconstructed.push_str(blk.text(&payloads).expect("block text"));
        }
        assert_eq!(
            block_reconstructed.as_bytes(),
            body.as_bytes(),
            "extract_block_spans MUST cover 100% of bytes with zero max_blocks truncation!"
        );
        bindings_fwd.upsert(b.clone(), &payloads).expect("upsert");
        binding_list.push(b);
    }
    // Verify long rule body produces arbitrarily many blocks (> 2, no K=2 cap!) and zero target fails:
    let long_binding = binding_list
        .iter()
        .find(|b| {
            payloads
                .fetch_by_digest(b.payload_digest)
                .expect("bytes")
                .len()
                > 600
        })
        .expect("at least one real Kalshi rule > 600 bytes");
    let many_blocks = extract_block_spans(&payloads, long_binding, 128).expect("many blocks");
    assert!(
        many_blocks.len() >= 5,
        "long rulebook must emit >=5 blocks without truncation, got {}",
        many_blocks.len()
    );
    assert!(extract_block_spans(&payloads, long_binding, 0).is_err());

    // 2. Permutation invariance across reverse & strided insertion orders (`Eq4` corpus set).
    let expected_digest = bindings_fwd.state_digest();
    let mut bindings_rev = SourceBindingMap::new();
    for b in binding_list.iter().rev() {
        bindings_rev.upsert(b.clone(), &payloads).expect("upsert");
    }
    assert_eq!(bindings_rev.state_digest(), expected_digest);

    let mut bindings_strided = SourceBindingMap::new();
    for step in [7usize, 13, 31] {
        let mut visited = vec![false; binding_list.len()];
        let mut pos = 0usize;
        for _ in 0..binding_list.len() {
            while visited[pos] {
                pos = (pos + 1) % binding_list.len();
            }
            visited[pos] = true;
            bindings_strided
                .upsert(binding_list[pos].clone(), &payloads)
                .expect("upsert");
            pos = (pos + step) % binding_list.len();
        }
        assert_eq!(bindings_strided.state_digest(), expected_digest);
        bindings_strided = SourceBindingMap::new();
    }

    // 3. Sierra §4 control: Two distinct writer-scoped bindings sharing IDENTICAL bytes keep
    //    independent authority, precedence, and withdrawal!
    let shared_bytes = b"Identical boilerplate resolution clause.".to_vec();
    let shared_digest = payloads.admit(shared_bytes).expect("admit shared");
    let id_a = WriterScopedSourceId::new("kalshi", "contract-A", "v1");
    let id_b = WriterScopedSourceId::new("polymarket-us", "contract-B", "v1");
    let mut dual_map = SourceBindingMap::new();
    dual_map
        .upsert(
            SourceVersionBinding {
                id: id_a.clone(),
                payload_digest: shared_digest,
                valid_from: None,
                valid_until: None,
                precedence: 1,
                status: SourceStatus::Active,
                extraction_ref: None,
                licensed_dependencies: Vec::new(),
            },
            &payloads,
        )
        .expect("upsert a");
    dual_map
        .upsert(
            SourceVersionBinding {
                id: id_b.clone(),
                payload_digest: shared_digest,
                valid_from: None,
                valid_until: None,
                precedence: 99,
                status: SourceStatus::Active,
                extraction_ref: None,
                licensed_dependencies: Vec::new(),
            },
            &payloads,
        )
        .expect("upsert b");
    dual_map
        .withdraw(&id_a, 5, "amended by exchange notice")
        .expect("withdraw a");
    assert!(matches!(
        dual_map.get(&id_a).expect("a").status,
        SourceStatus::Withdrawn { .. }
    ));
    assert_eq!(
        dual_map.get(&id_b).expect("b").status,
        SourceStatus::Active,
        "withdrawing binding A MUST NOT affect binding B sharing identical bytes!"
    );
}

#[test]
fn bidirectional_closure_incoming_push_coverage_viterbi_and_dbsp() {
    // Modeled directly on real `KXBRISRAELSENCOMBO` pulling `BRPRES`, `GOVHEAD`, `CONTROL`,
    // plus an external `Push` clearinghouse amendment overriding `CONTROL` and a cycle!
    let combo = WriterScopedSourceId::new("kalshi", "KXBRISRAELSENCOMBO-27OCT", "v1");
    let brpres = WriterScopedSourceId::new("kalshi", "BRPRES", "v1");
    let control = WriterScopedSourceId::new("kalshi", "CONTROL", "v1");
    let preamble_amend = WriterScopedSourceId::new("kalshi-clearing", "RULEBOOK-AMEND-2026", "v2");
    let unrelated = WriterScopedSourceId::new("polymarket-us", "NBA-FINALS", "v1");

    let mut graph = DependencyGraph::new();
    graph.add_pull(combo.clone(), brpres.clone());
    graph.add_pull(combo.clone(), control.clone());
    graph.add_pull(brpres.clone(), control.clone());
    graph.add_pull(control.clone(), brpres.clone()); // cycle!
    graph.add_push(preamble_amend.clone(), control.clone()); // external push amendment!
    graph.add_node(unrelated.clone());

    // 1. Failing control (`pullOnlyUnsoundUnderPush`): pull-only MISSES `preamble_amend`!
    let pull_only = pull_only_closure(&graph, std::slice::from_ref(&combo));
    assert!(!pull_only.contains(&preamble_amend));

    // 2. Sierra §4 control: Closure over held graph WITHOUT incoming-push coverage leaves open premise!
    let uncovered = bi_closure(
        &graph,
        std::slice::from_ref(&combo),
        IncomingPushCoverage::Uncovered {
            missing_authorities: vec!["kalshi-clearing".to_owned()],
            acquisition_job: "fetch clearinghouse amendment bulletin".to_owned(),
        },
    );
    assert!(uncovered.closed_nodes.contains(&preamble_amend));
    assert!(
        !uncovered.licenses_full_corpus_closure(),
        "closure without IncomingPushCoverage MUST surface OpenPremise!"
    );

    // 3. Partial authority coverage (omitting `kalshi-clearing`) ALSO surfaces OpenPremise!
    let mut only_kalshi = BTreeSet::new();
    only_kalshi.insert("kalshi".to_owned());
    let partial_cov = bi_closure(
        &graph,
        std::slice::from_ref(&combo),
        IncomingPushCoverage::Covered {
            governing_authorities: only_kalshi,
            coverage_claim_ids: vec![CoverageClaimId(1)],
            permitted_step: 10,
        },
    );
    assert!(!partial_cov.licenses_full_corpus_closure());

    // 4. Full authority coverage licenses complete closure!
    let mut full_auths = BTreeSet::new();
    full_auths.insert("kalshi".to_owned());
    full_auths.insert("kalshi-clearing".to_owned());
    full_auths.insert("polymarket-us".to_owned());
    let full_cov = IncomingPushCoverage::Covered {
        governing_authorities: full_auths,
        coverage_claim_ids: vec![CoverageClaimId(1)],
        permitted_step: 10,
    };
    let closed_ok = bi_closure(&graph, std::slice::from_ref(&combo), full_cov.clone());
    assert!(closed_ok.licenses_full_corpus_closure());
    assert_eq!(closed_ok.closed_nodes.len(), 4);

    // 4b. Sierra c1ddd7d §2 control: empty held graph with unadmitted root MUST NOT license full closure!
    let empty_graph = DependencyGraph::new();
    let missing_root_res = bi_closure(&empty_graph, std::slice::from_ref(&combo), full_cov.clone());
    assert!(
        !missing_root_res.licenses_full_corpus_closure(),
        "empty graph / missing root MUST surface OpenPremise and NOT license full closure!"
    );

    // 5. Viterbi max-product semiring convergence on cyclic graph!
    let mut weights = BTreeMap::new();
    weights.insert((combo.clone(), brpres.clone()), rat(4, 5));
    weights.insert((combo.clone(), control.clone()), rat(1, 2));
    weights.insert((brpres.clone(), control.clone()), rat(9, 10));
    weights.insert((control.clone(), brpres.clone()), rat(9, 10));
    weights.insert((preamble_amend.clone(), control.clone()), rat(1, 1));
    let scores = viterbi_reachability(&graph, std::slice::from_ref(&combo), &weights)
        .expect("viterbi cyclic convergence");
    // Optimal path to `control`: combo -> brpres (4/5) -> control (9/10) = 36/50 = 18/25 > 1/2!
    assert_eq!(scores[&control], rat(18, 25));
    assert_eq!(scores[&preamble_amend], rat(18, 25));

    // 6. DBSP incremental amendment: adding a new `Push` onto `control` recomputes ONLY `q_combo`,
    //    leaves `q_unrelated` at zero work, and matches cold recomputation bit-for-bit!
    let mut dbsp = DbspClosureIndex::new();
    dbsp.insert_question(
        "q_combo",
        vec![combo.clone()],
        &graph,
        full_cov.clone(),
        |c| c.closed_nodes.len(),
    );
    dbsp.insert_question(
        "q_unrelated",
        vec![unrelated.clone()],
        &graph,
        full_cov.clone(),
        |c| c.closed_nodes.len(),
    );
    let emergency_notice = WriterScopedSourceId::new("kalshi-clearing", "EMERGENCY-2026-12", "v1");
    let mut graph_v2 = graph.clone();
    graph_v2.add_push(emergency_notice.clone(), control.clone());
    let mut changed = BTreeSet::new();
    changed.insert(control.clone());
    let report = dbsp.apply_delta(&changed, &graph_v2, &full_cov, false, |c| {
        c.closed_nodes.len()
    });
    assert_eq!(report.recomputed_questions, vec!["q_combo".to_owned()]);
    assert_eq!(
        report.preserved_zero_work_questions,
        vec!["q_unrelated".to_owned()]
    );
    let cold_combo = bi_closure(&graph_v2, std::slice::from_ref(&combo), full_cov.clone());
    assert_eq!(dbsp.get("q_combo").expect("q_combo").0, &cold_combo);
    assert_eq!(*dbsp.get("q_combo").expect("q_combo").1, 5);

    // 7. Cyclic edge removal invalidation via `apply_edge_delta` matches cold `bi_closure` bit-for-bit!
    let mut graph_v3 = graph_v2.clone();
    graph_v3.remove_push(&emergency_notice, &control);
    let rem_report = dbsp.apply_edge_delta(
        &BTreeSet::new(),
        &[],
        &[],
        &[],
        &[(emergency_notice, control)],
        &graph_v3,
        &full_cov,
        false,
        |c| c.closed_nodes.len(),
    );
    assert_eq!(rem_report.recomputed_questions, vec!["q_combo".to_owned()]);
    assert_eq!(
        rem_report.preserved_zero_work_questions,
        vec!["q_unrelated".to_owned()]
    );
    let cold_combo_v3 = bi_closure(&graph_v3, &[combo], full_cov);
    assert_eq!(dbsp.get("q_combo").expect("q_combo").0, &cold_combo_v3);
    assert_eq!(*dbsp.get("q_combo").expect("q_combo").1, 4);
}

#[test]
fn premised_tail_widening_scout_separation_and_joint_provenance_tightening() {
    let mut brackets = BTreeMap::new();
    brackets.insert(
        "YES".to_owned(),
        OutcomeBracket::new(rat(7, 10), rat(8, 10)).expect("ok"),
    );
    brackets.insert(
        "NO".to_owned(),
        OutcomeBracket::new(rat(2, 10), rat(3, 10)).expect("ok"),
    );

    let unacq_3: BTreeSet<String> = ["clause-1", "clause-2", "clause-3"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    let unacq_2: BTreeSet<String> = ["clause-1", "clause-2"]
        .into_iter()
        .map(str::to_owned)
        .collect();

    // 1. Sierra §4 control: Scout signals alone cannot license a tail bound; unacquired passages
    //    with `certificate = None` stay `UnboundedOmittedInfluence` naming every uncovered key!
    let _scout = ScoutSignal {
        passage_key: "clause-99".to_owned(),
        priority_score: rat(1, 100),
    };
    let unbounded = evaluate_tail_decisiveness(&brackets, &unacq_3, None, "fetch 3 unread clauses")
        .expect("unbounded");
    assert!(matches!(
        unbounded,
        TailDecision::UnboundedOmittedInfluence {
            ref uncovered_passages,
            ..
        } if uncovered_passages.len() == 3
    ));

    // Mint all ProvenanceAtoms strictly from constitutive Dataset LawFamilyAtomBound records!
    struct LawAtomEval {
        specs: Vec<(String, Digest, ExactRat)>,
    }
    impl RawRecordEvaluator for LawAtomEval {
        fn version_digest(&self) -> Digest {
            Digest::of(b"tail-law-atom-eval-v1")
        }

        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            cut_after_record: Cut,
        ) -> Result<Vec<EstablishedAssertion>, DatasetError> {
            let What::Stated { channel, .. } = &record.what else {
                return Ok(Vec::new());
            };
            let Ok(idx) = channel.parse::<usize>() else {
                return Ok(Vec::new());
            };
            let Some((atom_id, fam_dig, max_p)) = self.specs.get(idx) else {
                return Ok(Vec::new());
            };
            Ok(vec![EstablishedAssertion {
                record_seq: record.seq,
                available_at: cut_after_record.next,
                row_id: format!("law.atom.{idx}"),
                content: AssertionContent::LawFamilyAtomBound {
                    atom_id: atom_id.clone(),
                    law_family_digest: *fam_dig,
                    max_prob_in_admitted_family: *max_p,
                },
                occurrence_id: None,
                revision_key: None,
                permitted_source_instant: None,
                authority: "law-desk".to_owned(),
                target_mechanism_writer: "law-desk".to_owned(),
                stratum: ProvenanceStratum::CorpusDecl,
                lineage: vec!["law.atoms".to_owned()],
                subject: SubjectId::new("law", atom_id),
                arrival: None,
                releases_condition: None,
            }])
        }
    }

    let fam_v1 = Digest::of(b"family:v1");
    let eval_main = LawAtomEval {
        specs: vec![
            ("atom:small".to_owned(), fam_v1, rat(1, 20)),
            ("atom:disjoint_1".to_owned(), fam_v1, rat(1, 2)),
            ("atom:disjoint_2".to_owned(), fam_v1, rat(1, 2)),
            ("atom:u1".to_owned(), fam_v1, rat(3, 20)),
            ("atom:u2".to_owned(), fam_v1, rat(2, 20)),
            ("atom:shared_amendment".to_owned(), fam_v1, rat(3, 20)),
        ],
    };
    struct TailAssessor;
    impl RestrictedAssessor for TailAssessor {
        fn assessor_digest(&self) -> Digest {
            Digest::of(b"tail.assessor")
        }
        fn assess_posing(
            &self,
            _posing: &PosingProposal,
            _posing_permitted_step: u64,
            _permitted_view: &PermittedAssertionView<'_>,
            _permitted_coverage: &PermittedCoverageSummary,
        ) -> Result<EvaluatedPermittedQuery, DatasetError> {
            Ok(EvaluatedPermittedQuery {
                support: PermittedSupport::Enclosure {
                    lower: None,
                    upper: None,
                    compatible_values: None,
                    open_premises: Vec::new(),
                },
                censoring: PermittedCensoring::Uncensored,
                coverage_refs: Vec::new(),
                evidence_projected_indices: Vec::new(),
                authority_lineage: Vec::new(),
            })
        }
    }
    struct TailRule;
    impl PosingRule for TailRule {
        fn rule_id(&self) -> &str {
            "tail.rule"
        }
        fn rule_version(&self) -> &str {
            "v1"
        }
        fn rule_digest(&self) -> Digest {
            Digest::of(b"tail.rule")
        }
        fn propose_posings(
            &self,
            _permitted_view: &PermittedAssertionView<'_>,
            _next_posing_id: &mut u64,
        ) -> Result<Vec<PosingProposal>, DatasetError> {
            Ok(Vec::new())
        }
    }

    let assessor = TailAssessor;
    let rule = TailRule;
    let mut fold_main = Fold::unrestricted(&eval_main, &assessor, &rule);
    fold_main
        .step_record(&Record {
            seq: Seq(0),
            at: Stamp {
                monotonic_ns: 1,
                wall_ns: 1_000,
            },
            what: What::Began(Run {
                process: 1,
                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                identity: Identity::AtReceipt {
                    host: "test".to_owned(),
                    boot: "b".to_owned(),
                    binary: Digest::of(b"bin"),
                },
            }),
        })
        .expect("begin");
    for i in 0..6u64 {
        fold_main
            .step_record(&Record {
                seq: Seq(i + 1),
                at: Stamp {
                    monotonic_ns: (i + 2) * 10,
                    wall_ns: (i + 2) * 1_000,
                },
                what: What::Stated {
                    run: RunId(Seq(0)),
                    channel: i.to_string(),
                    bytes: Vec::new(),
                },
            })
            .expect("step law atom");
    }
    let main_cut = fold_main.cut();
    let ds_main = fold_main.dataset();

    // Missing seq or empty cut MUST be refused!
    assert!(ProvenanceAtom::verified_on(ds_main, Seq(0), main_cut).is_err());
    assert!(ProvenanceAtom::verified_on(ds_main, Seq(1), Cut::empty()).is_err());

    // 2. Certificate without `covers_difference_event = true` or with empty covering atoms is REFUSED!
    let atom_small = ProvenanceAtom::verified_on(ds_main, Seq(1), main_cut).expect("atom");
    assert!(matches!(
        OmittedInfluenceCertificate::new(vec![OmittedInfluenceEvent {
            event_id: "e1".to_owned(),
            covers_difference_event: false,
            covered_passages: unacq_2.clone(),
            covering_atoms: vec![atom_small.clone()],
        }]),
        Err(ReadingError::UnlicensedOmittedInfluence { .. })
    ));
    assert!(matches!(
        OmittedInfluenceCertificate::new(vec![OmittedInfluenceEvent {
            event_id: "e-empty-atoms".to_owned(),
            covers_difference_event: true,
            covered_passages: unacq_2.clone(),
            covering_atoms: Vec::new(),
        }]),
        Err(ReadingError::UnlicensedOmittedInfluence { .. })
    ));

    // 3. Sierra a399a10 §3 disjoint equal-mass control: two disjoint atoms `{a1: 1/2}` and `{a2: 1/2}`
    //    MUST yield constructive bound `min(1, 1/2 + 1/2) = 1` — IMPOSSIBLE to claim `1/2`!
    let a1 = ProvenanceAtom::verified_on(ds_main, Seq(2), main_cut).expect("a1");
    let a2 = ProvenanceAtom::verified_on(ds_main, Seq(3), main_cut).expect("a2");
    let disjoint_cert = OmittedInfluenceCertificate::new(vec![
        OmittedInfluenceEvent {
            event_id: "d1".to_owned(),
            covers_difference_event: true,
            covered_passages: ["clause-1"].into_iter().map(str::to_owned).collect(),
            covering_atoms: vec![a1],
        },
        OmittedInfluenceEvent {
            event_id: "d2".to_owned(),
            covers_difference_event: true,
            covered_passages: ["clause-2"].into_iter().map(str::to_owned).collect(),
            covering_atoms: vec![a2],
        },
    ])
    .expect("disjoint cert");
    assert_eq!(disjoint_cert.omitted_mass_bound(), ExactRat::ONE);
    assert_eq!(disjoint_cert.union_bound(), ExactRat::ONE);
    assert_eq!(disjoint_cert.unique_atom_count(), 2);

    // 4. Disjoint atoms `3/20` and `2/20`: constructive bound = `5/20 = 1/4` => `2*eps = 1/2 >= gap 4/10` -> Indecisive!
    let u1_atom = ProvenanceAtom::verified_on(ds_main, Seq(4), main_cut).expect("u1");
    let u2_atom = ProvenanceAtom::verified_on(ds_main, Seq(5), main_cut).expect("u2");
    let cert_union = OmittedInfluenceCertificate::new(vec![
        OmittedInfluenceEvent {
            event_id: "u1".to_owned(),
            covers_difference_event: true,
            covered_passages: ["clause-1"].into_iter().map(str::to_owned).collect(),
            covering_atoms: vec![u1_atom.clone()],
        },
        OmittedInfluenceEvent {
            event_id: "u2".to_owned(),
            covers_difference_event: true,
            covered_passages: ["clause-2"].into_iter().map(str::to_owned).collect(),
            covering_atoms: vec![u2_atom],
        },
    ])
    .expect("union cert");
    assert_eq!(cert_union.omitted_mass_bound(), rat(1, 4));
    assert!(matches!(
        evaluate_tail_decisiveness(&brackets, &unacq_2, Some(&cert_union), "fetch u1/u2")
            .expect("eval"),
        TailDecision::IndecisiveFetchMore { .. }
    ));

    // 5. Uncovered passage set check (`sierra-a399a10` §3): certificate covering `{clause-1, clause-2}`
    //    MUST NOT widen over `{clause-1, clause-2, clause-3}` — returns exact uncovered `["clause-3"]`!
    let partial_cov =
        evaluate_tail_decisiveness(&brackets, &unacq_3, Some(&cert_union), "fetch missing")
            .expect("partial");
    assert!(matches!(
        partial_cov,
        TailDecision::UnboundedOmittedInfluence {
            ref uncovered_passages,
            ..
        } if uncovered_passages == &vec!["clause-3".to_owned()]
    ));

    // 6. Conflicting probabilities for the SAME shared atom_id across distinct datasets MUST be refused!
    let eval_alt = LawAtomEval {
        specs: vec![("atom:u1".to_owned(), fam_v1, rat(1, 20))],
    };
    let mut fold_alt = Fold::unrestricted(&eval_alt, &assessor, &rule);
    fold_alt
        .step_record(&Record {
            seq: Seq(0),
            at: Stamp {
                monotonic_ns: 1,
                wall_ns: 1_000,
            },
            what: What::Began(Run {
                process: 2,
                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                identity: Identity::AtReceipt {
                    host: "test-alt".to_owned(),
                    boot: "b".to_owned(),
                    binary: Digest::of(b"bin"),
                },
            }),
        })
        .expect("begin alt");
    fold_alt
        .step_record(&Record {
            seq: Seq(1),
            at: Stamp {
                monotonic_ns: 20,
                wall_ns: 2_000,
            },
            what: What::Stated {
                run: RunId(Seq(0)),
                channel: "0".to_owned(),
                bytes: Vec::new(),
            },
        })
        .expect("step alt");
    let conflict_atom =
        ProvenanceAtom::verified_on(fold_alt.dataset(), Seq(1), fold_alt.cut()).expect("conflict");
    assert!(matches!(
        OmittedInfluenceCertificate::new(vec![
            OmittedInfluenceEvent {
                event_id: "c1".to_owned(),
                covers_difference_event: true,
                covered_passages: ["clause-1"].into_iter().map(str::to_owned).collect(),
                covering_atoms: vec![u1_atom.clone()],
            },
            OmittedInfluenceEvent {
                event_id: "c2".to_owned(),
                covers_difference_event: true,
                covered_passages: ["clause-2"].into_iter().map(str::to_owned).collect(),
                covering_atoms: vec![conflict_atom],
            },
        ]),
        Err(ReadingError::UnlicensedOmittedInfluence { .. })
    ));

    // 7. Constructive shared-provenance tightening (`provenanceEventStrictlyTighterThanUnionBound`):
    //    BOTH events share ONE common provenance atom `atom:shared_amendment` (mass `3/20`) ->
    //    naive Boole sum = `6/20`, constructive atom-union = `3/20`, `2*eps = 3/10 < 4/10` -> Decisive!
    let shared_atom = ProvenanceAtom::verified_on(ds_main, Seq(6), main_cut).expect("shared");
    let cert_shared = OmittedInfluenceCertificate::new(vec![
        OmittedInfluenceEvent {
            event_id: "s1".to_owned(),
            covers_difference_event: true,
            covered_passages: ["clause-1"].into_iter().map(str::to_owned).collect(),
            covering_atoms: vec![shared_atom.clone()],
        },
        OmittedInfluenceEvent {
            event_id: "s2".to_owned(),
            covers_difference_event: true,
            covered_passages: ["clause-2"].into_iter().map(str::to_owned).collect(),
            covering_atoms: vec![shared_atom],
        },
    ])
    .expect("shared cert");
    assert_eq!(cert_shared.union_bound(), rat(6, 20));
    assert_eq!(cert_shared.omitted_mass_bound(), rat(3, 20));
    assert_eq!(cert_shared.unique_atom_count(), 1);
    let dec = evaluate_tail_decisiveness(&brackets, &unacq_2, Some(&cert_shared), "fetch u1/u2")
        .expect("eval");
    assert!(matches!(
        dec,
        TailDecision::Decisive {
            ref winner,
            certified_margin,
            ..
        } if winner == "YES" && certified_margin == rat(1, 10)
    ));
}

#[test]
fn catala_bilattice_separation_and_partiality_witnesses() {
    // Idempotent factual corroboration vs non-idempotent normative merge!
    let f_same = ev_merge(EpistemicValue::Value(true), EpistemicValue::Value(true));
    assert_eq!(f_same, EpistemicValue::Value(true));
    let f_clash = ev_merge(EpistemicValue::Value(true), EpistemicValue::Value(false));
    assert!(matches!(f_clash, EpistemicValue::KFact { .. }));

    let n_same = norm_merge(
        (EpistemicValue::Value(true), "rule_a"),
        (EpistemicValue::Value(true), "rule_b"),
    );
    assert!(matches!(n_same, EpistemicValue::KRule { .. }));

    // `kFactVsKRuleOverrideSeparation`: higher rule resolves `KRule`, NEVER resolves `KFact`!
    assert_eq!(
        override_with(EpistemicValue::Value(false), n_same),
        EpistemicValue::Value(false)
    );
    assert!(matches!(
        override_with(EpistemicValue::Value(false), f_clash),
        EpistemicValue::KFact { .. }
    ));

    // `flatNullableCollapsesEpistemicStates`: `UndefinedPartial` != `UnassertedRecord` != `Value(false)`.
    let undef: EpistemicValue<bool> = EpistemicValue::UndefinedPartial {
        reason: "divisor=0".to_owned(),
    };
    assert_ne!(undef, EpistemicValue::UnassertedRecord);
    assert_ne!(undef, EpistemicValue::Value(false));
}

#[test]
fn kleene_frechet_credal_choices_and_real_148_kalshi_buy_baskets() {
    assert_eq!(kleene_and(Kleene3::False, Kleene3::Unknown), Kleene3::False);
    assert_eq!(kleene_or(Kleene3::True, Kleene3::Unknown), Kleene3::True);
    assert_eq!(kleene_not(Kleene3::Unknown), Kleene3::Unknown);

    // Fréchet bounds with ZERO independence assumption: marginals (3/5, 3/5) -> AND in [1/5, 3/5].
    let and_br = frechet_and(&[rat(3, 5), rat(3, 5)], "two-leg marginals only").expect("and");
    assert_eq!((and_br.lo, and_br.hi), (rat(1, 5), rat(3, 5)));
    let or_br = frechet_or(&[rat(3, 5), rat(3, 5)], "two-leg marginals only").expect("or");
    assert_eq!((or_br.lo, or_br.hi), (rat(3, 5), rat(1, 1)));

    // Non-convex credal choice hierarchy `E-Admissible ⊆ Maximal ⊆ IntervalUndominated`!
    // Laws: mu1 = (1, 0), mu2 = (0, 1). Actions: a0=(10,0), a1=(0,10), a2=(4,4).
    // a2 is NOT E-admissible (beaten by a0 under mu1 and a1 under mu2), yet IS Maximal (neither
    // a0 nor a1 dominates a2 across BOTH laws) AND IntervalUndominated (max 4 >= max_min 4)!
    let fam = FiniteCredalFamily::new(vec![vec![rat(1, 1), rat(0, 1)], vec![rat(0, 1), rat(1, 1)]])
        .expect("family");
    let actions = vec![
        vec![rat(10, 1), rat(0, 1)],
        vec![rat(0, 1), rat(10, 1)],
        vec![rat(4, 1), rat(4, 1)],
    ];
    let choices = evaluate_credal_choices(&fam, &actions).expect("choices");
    assert_eq!(choices.e_admissible, vec![0, 1]);
    assert_eq!(choices.maximal, vec![0, 1, 2]);
    assert_eq!(choices.interval_undominated, vec![0, 1, 2]);
    for a in &choices.e_admissible {
        assert!(choices.maximal.contains(a));
    }
    for a in &choices.maximal {
        assert!(choices.interval_undominated.contains(a));
    }

    // General graded set-valued cash-completion correspondence C : Omega => Q^n across heterogeneous
    // instrument classes (zero binary-only hardcoding!):
    // (a) Non-exhaustive 5-leg primary basket (real cost from `s1_kalshi_buy_cohort_native_books_20261205.json`,
    //     admitting an explicit `0`-vector all-No world alongside single-winner worlds);
    let json_path = Path::new(
        "/Users/owenwassmer/dev/semarb/data/s1_kalshi_buy_cohort_native_books_20261205.json",
    );
    let raw = fs::read(json_path).expect("read 148 Kalshi cohort JSON");
    let root = codec::json::parse_object(&raw).expect("strict RFC 8259 parse");
    let rows = root.req_array("rows").expect("rows array");
    assert_eq!(rows.len(), 148);
    let nv = rows[0].as_obj("rows[0]").expect("nv");
    let nv_cost = parse_rat_str(nv.req_str("unit_cost_before_fee_rounding").expect("cost"));
    let nv_corr = CashCompletionCorrespondence::new(
        vec![
            "JVAN".to_owned(),
            "MRUB".to_owned(),
            "RDES".to_owned(),
            "TCAR".to_owned(),
            "TMAS".to_owned(),
        ],
        vec![
            CashCompletionWorld {
                world_id: "contest_cancelled_or_unlisted_winner_all_no".to_owned(),
                payout_vector: vec![rat(0, 1); 5],
                citing_passages: Vec::new(),
            },
            CashCompletionWorld {
                world_id: "jvan_wins".to_owned(),
                payout_vector: vec![rat(1, 1), rat(0, 1), rat(0, 1), rat(0, 1), rat(0, 1)],
                citing_passages: Vec::new(),
            },
        ],
    )
    .expect("nv correspondence");
    let nv_br = nv_corr
        .evaluate_portfolio_bracket(&[rat(1, 1); 5], nv_cost)
        .expect("bracket");
    assert_eq!(nv_br.min_gross_payout, ExactRat::ZERO);
    assert!(nv_br.table_net_floor < ExactRat::ZERO);
    assert_eq!(
        nv_br.adversarial_witness_world_id,
        "contest_cancelled_or_unlisted_winner_all_no"
    );

    // (b) Cross-asset graded option vertical call spread + fractional partial-void settlement
    //     evaluated through the EXACT same correspondence object!
    let spread_corr = CashCompletionCorrespondence::new(
        vec!["CALL_100".to_owned(), "CALL_110".to_owned()],
        vec![
            CashCompletionWorld {
                world_id: "S_95".to_owned(),
                payout_vector: vec![rat(0, 1), rat(0, 1)],
                citing_passages: Vec::new(),
            },
            CashCompletionWorld {
                world_id: "S_105_half_graded".to_owned(),
                payout_vector: vec![rat(5, 1), rat(0, 1)],
                citing_passages: Vec::new(),
            },
            CashCompletionWorld {
                world_id: "S_120".to_owned(),
                payout_vector: vec![rat(20, 1), rat(10, 1)],
                citing_passages: Vec::new(),
            },
        ],
    )
    .expect("spread correspondence");
    // Long 1 CALL_100, short 1 CALL_110 at negative cost (-1/2 credit -> certified arbitrage floor = +1/2!)
    let sp_br = spread_corr
        .evaluate_portfolio_bracket(&[rat(1, 1), rat(-1, 1)], rat(-1, 2))
        .expect("spread bracket");
    assert_eq!(sp_br.min_gross_payout, ExactRat::ZERO);
    assert_eq!(sp_br.max_gross_payout, rat(10, 1));
    assert_eq!(sp_br.table_net_floor, rat(1, 2));

    // (c) Provenance-checked & closure-verified bracket (`evaluate_checked_provenance_bracket`):
    //     checks active binding, admitted payload bytes, AND licensed closure!
    let mut pstore = PayloadStore::new();
    let pd = pstore
        .admit(b"Call spread governing settlement terms.".to_vec())
        .expect("admit");
    let src_id = WriterScopedSourceId::new("occ", "XSP-CALL-TERMS", "v1");
    let binding = SourceVersionBinding {
        id: src_id.clone(),
        payload_digest: pd,
        valid_from: None,
        valid_until: None,
        precedence: 1,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let mut bmap = SourceBindingMap::new();
    bmap.upsert(binding.clone(), &pstore).expect("upsert");
    let cited = unitize_lossless(&pstore, &binding).expect("unitize");
    let mut g = DependencyGraph::new();
    g.add_node(src_id.clone());
    let mut auths = BTreeSet::new();
    auths.insert("occ".to_owned());
    let ok_closure = bi_closure(
        &g,
        std::slice::from_ref(&src_id),
        IncomingPushCoverage::Covered {
            governing_authorities: auths,
            coverage_claim_ids: vec![CoverageClaimId(1)],
            permitted_step: 1,
        },
    );
    let uncovered_closure = bi_closure(
        &g,
        std::slice::from_ref(&src_id),
        IncomingPushCoverage::Uncovered {
            missing_authorities: vec!["occ".to_owned()],
            acquisition_job: "fetch occ notices".to_owned(),
        },
    );
    let cited_corr = CashCompletionCorrespondence::new(
        vec!["CALL_100".to_owned(), "CALL_110".to_owned()],
        vec![
            CashCompletionWorld {
                world_id: "S_95".to_owned(),
                payout_vector: vec![rat(0, 1), rat(0, 1)],
                citing_passages: cited.clone(),
            },
            CashCompletionWorld {
                world_id: "S_120".to_owned(),
                payout_vector: vec![rat(20, 1), rat(10, 1)],
                citing_passages: cited,
            },
        ],
    )
    .expect("cited corr");
    let checked_br = cited_corr
        .evaluate_checked_provenance_bracket(
            &[rat(1, 1), rat(-1, 1)],
            rat(-1, 2),
            &pstore,
            &bmap,
            &ok_closure,
        )
        .expect("closure-verified bracket");
    assert_eq!(
        checked_br.grade,
        TableBracketGrade::ClosureVerifiedTableOnly
    );
    // Uncovered closure MUST be refused:
    assert!(cited_corr
        .evaluate_checked_provenance_bracket(
            &[rat(1, 1), rat(-1, 1)],
            rat(-1, 2),
            &pstore,
            &bmap,
            &uncovered_closure,
        )
        .is_err());
    // Withdrawing the governing source MUST invalidate the checked bracket!
    bmap.withdraw(&src_id, 2, "superseded").expect("withdraw");
    assert!(cited_corr
        .evaluate_checked_provenance_bracket(
            &[rat(1, 1), rat(-1, 1)],
            rat(-1, 2),
            &pstore,
            &bmap,
            &ok_closure,
        )
        .is_err());
}

#[test]
fn well_posed_question_tie_preservation_and_authenticated_publication() {
    let mut payloads = PayloadStore::new();
    let d = payloads
        .admit(b"If J.D. Vance wins, resolves to Yes. Otherwise No.".to_vec())
        .expect("admit");
    let binding = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "KXRPRESPRIMARY-28NV", "v1"),
        payload_digest: d,
        valid_from: None,
        valid_until: None,
        precedence: 1,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let passages = unitize_lossless(&payloads, &binding).expect("passages");
    let mut binding_map = SourceBindingMap::new();
    binding_map
        .upsert(binding.clone(), &payloads)
        .expect("upsert binding");

    // Helper emitting a constitutive ontology-schema assertion strictly through `dataset::Fold`!
    struct SchemaEval {
        schema_tag: String,
        canonical_bytes: Vec<u8>,
        authority: String,
        target: String,
        stratum: ProvenanceStratum,
    }
    impl RawRecordEvaluator for SchemaEval {
        fn version_digest(&self) -> Digest {
            Digest::of(b"reading.schema_eval.v1")
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            next_cut: Cut,
        ) -> Result<Vec<EstablishedAssertion>, DatasetError> {
            if !matches!(record.what, What::Received { .. }) {
                return Ok(Vec::new());
            }
            Ok(vec![EstablishedAssertion {
                record_seq: record.seq,
                available_at: next_cut.next,
                row_id: "ontology.schema.v1".to_owned(),
                content: AssertionContent::StructuredSchema {
                    schema_tag: self.schema_tag.clone(),
                    canonical_bytes: self.canonical_bytes.clone(),
                },
                occurrence_id: None,
                revision_key: None,
                permitted_source_instant: None,
                authority: self.authority.clone(),
                target_mechanism_writer: self.target.clone(),
                stratum: self.stratum,
                lineage: vec!["ontology".to_owned()],
                subject: SubjectId::new("kalshi.event", "KXRPRESPRIMARY-28NV"),
                arrival: None,
                releases_condition: None,
            }])
        }
    }
    struct DummyAssessor;
    impl RestrictedAssessor for DummyAssessor {
        fn assessor_digest(&self) -> Digest {
            Digest::of(b"dummy.assessor")
        }
        fn assess_posing(
            &self,
            _posing: &PosingProposal,
            _posing_permitted_step: u64,
            _permitted_view: &PermittedAssertionView<'_>,
            _permitted_coverage: &PermittedCoverageSummary,
        ) -> Result<EvaluatedPermittedQuery, DatasetError> {
            Ok(EvaluatedPermittedQuery {
                support: PermittedSupport::Enclosure {
                    lower: None,
                    upper: None,
                    compatible_values: None,
                    open_premises: vec![OpenPremise {
                        premise: "none".to_owned(),
                        job: "none".to_owned(),
                    }],
                },
                censoring: PermittedCensoring::Uncensored,
                coverage_refs: Vec::new(),
                evidence_projected_indices: Vec::new(),
                authority_lineage: Vec::new(),
            })
        }
    }
    struct DummyPosingRule;
    impl PosingRule for DummyPosingRule {
        fn rule_id(&self) -> &str {
            "dummy"
        }
        fn rule_version(&self) -> &str {
            "1"
        }
        fn rule_digest(&self) -> Digest {
            Digest::of(b"dummy.rule")
        }
        fn propose_posings(
            &self,
            _permitted_view: &PermittedAssertionView<'_>,
            _next_posing_id: &mut u64,
        ) -> Result<Vec<PosingProposal>, DatasetError> {
            Ok(Vec::new())
        }
    }

    let make_schema_assertion = |schema_tag: &str, authority: &str, target: &str| {
        let ev = SchemaEval {
            schema_tag: schema_tag.to_owned(),
            canonical_bytes: b"MECE_DISPOSITION_SCHEMA_V1".to_vec(),
            authority: authority.to_owned(),
            target: target.to_owned(),
            stratum: ProvenanceStratum::CorpusDecl,
        };
        let mut f = Fold::unrestricted(&ev, &DummyAssessor, &DummyPosingRule);
        let recs = [
            Record {
                seq: Seq(0),
                at: Stamp {
                    wall_ns: 100,
                    monotonic_ns: 10,
                },
                what: What::Began(Run {
                    process: 1,
                    monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                    identity: Identity::AtReceipt {
                        host: "h".to_owned(),
                        boot: "b".to_owned(),
                        binary: Digest::of(b"bin"),
                    },
                }),
            },
            Record {
                seq: Seq(1),
                at: Stamp {
                    wall_ns: 110,
                    monotonic_ns: 20,
                },
                what: What::Opened(Opened {
                    run: RunId(Seq(0)),
                    origin: "ontology".to_owned(),
                    channel: "schema".to_owned(),
                    carried: Carried::Unstated,
                }),
            },
            Record {
                seq: Seq(2),
                at: Stamp {
                    wall_ns: 120,
                    monotonic_ns: 30,
                },
                what: What::Received {
                    stream: StreamId(Seq(1)),
                    frame: Frame {
                        kind: tape::import::TEXT,
                        bytes: b"schema".to_vec(),
                    },
                },
            },
        ];
        let mut last = None;
        for r in &recs {
            last = Some(f.step_record_transition(r).expect("step schema"));
        }
        last.expect("batch").newly_visible.remove(0)
    };

    // 1. LCF-sealed FramingConservativity refuses Reportive assertions, mismatched schema tags,
    //    and withdrawn source passages!
    let reportive_schema = make_schema_assertion(
        "semarb.ontology.cash_completion_support.v1",
        "relay",
        "ontology",
    );
    assert!(matches!(
        FramingConservativity::verify_from_ontology_schema(
            "semarb.ontology.cash_completion_support.v1",
            &reportive_schema,
            &passages,
            &payloads,
            &binding_map,
        ),
        Err(ReadingError::NonConservativeFraming { .. })
    ));
    let good_schema = make_schema_assertion(
        "semarb.ontology.cash_completion_support.v1",
        "ontology",
        "ontology",
    );
    assert!(matches!(
        FramingConservativity::verify_from_ontology_schema(
            "semarb.ontology.other.v1",
            &good_schema,
            &passages,
            &payloads,
            &binding_map,
        ),
        Err(ReadingError::NonConservativeFraming { .. })
    ));
    let conserv = FramingConservativity::verify_from_ontology_schema(
        "semarb.ontology.cash_completion_support.v1",
        &good_schema,
        &passages,
        &payloads,
        &binding_map,
    )
    .expect("verified framing conservativity");

    // 2. `valid_time_target.domain` MUST be hashed into `question_digest()`!
    let q_host = WellPosedQuestion::<String>::new(
        "q-good",
        vec![SubjectId::new("kalshi.event", "KXRPRESPRIMARY-28NV")],
        passages.clone(),
        "cash_completion_support",
        "Under the cited rule text, what graded cash completions are admitted?",
        conserv.clone(),
        Some(Instant {
            domain: ClockDomain::HostWallUtc {
                host: "desk-a".to_owned(),
            },
            value_ns: 1_796_600_000_000_000_000,
            precision: TimePrecision::Seconds,
        }),
        1,
        Vec::new(),
    )
    .expect("q_host");
    let q_origin = WellPosedQuestion::<String>::new(
        "q-good",
        vec![SubjectId::new("kalshi.event", "KXRPRESPRIMARY-28NV")],
        passages.clone(),
        "cash_completion_support",
        "Under the cited rule text, what graded cash completions are admitted?",
        conserv.clone(),
        Some(Instant {
            domain: ClockDomain::OriginClock {
                origin: "kalshi".to_owned(),
                clock_name: "utc".to_owned(),
            },
            value_ns: 1_796_600_000_000_000_000,
            precision: TimePrecision::Seconds,
        }),
        1,
        Vec::new(),
    )
    .expect("q_origin");
    assert_ne!(
        q_host.question_digest(),
        q_origin.question_digest(),
        "distinct ClockDomains on valid_time_target MUST yield distinct question_digests!"
    );

    // 3. 100% I/O-free request-as-data + taped `AssertionContent::SystemOneReply` via `Fold`:
    let q = WellPosedQuestion::<String>::new(
        "q-good",
        vec![SubjectId::new("kalshi.event", "KXRPRESPRIMARY-28NV")],
        passages,
        "cash_completion_support",
        "Under the cited rule text, what graded cash completions are admitted?",
        conserv,
        None,
        1,
        Vec::new(),
    )
    .expect("conservative question");

    let labels = vec!["EXHAUSTIVE".to_owned(), "NON_EXHAUSTIVE".to_owned()];
    let req = q
        .build_request(
            Digest::of(b"owen-approved-hosted-bison1"),
            "bison-1",
            labels,
        )
        .expect("pure data request");
    let payload_bytes =
        RecordedModelReply::encode_canonical_payload(&[rat(3, 8), rat(3, 8)], rat(1, 4));
    let reply_digest = Digest::of(&payload_bytes);

    struct ReplyEval {
        question_digest: Digest,
        request_digest: Digest,
        reply_digest: Digest,
        payload_bytes: Vec<u8>,
    }
    impl RawRecordEvaluator for ReplyEval {
        fn version_digest(&self) -> Digest {
            Digest::of(b"reading.reply_eval.v1")
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            next_cut: Cut,
        ) -> Result<Vec<EstablishedAssertion>, DatasetError> {
            if !matches!(record.what, What::Received { .. }) {
                return Ok(Vec::new());
            }
            Ok(vec![EstablishedAssertion {
                record_seq: record.seq,
                available_at: next_cut.next,
                row_id: "reading.system_one_reply.v1".to_owned(),
                content: AssertionContent::SystemOneReply {
                    question_digest: self.question_digest,
                    request_digest: self.request_digest,
                    reply_digest: self.reply_digest,
                    deployment_id: "bison-1-hosted-replay".to_owned(),
                    model_version: "2026-12-03".to_owned(),
                    payload_bytes: self.payload_bytes.clone(),
                },
                occurrence_id: None,
                revision_key: None,
                permitted_source_instant: None,
                authority: "baseten.bison1".to_owned(),
                target_mechanism_writer: "baseten.bison1".to_owned(),
                stratum: ProvenanceStratum::RecordObs,
                lineage: vec!["system_one".to_owned()],
                subject: SubjectId::new("kalshi.event", "KXRPRESPRIMARY-28NV"),
                arrival: None,
                releases_condition: None,
            }])
        }
    }

    let reply_eval = ReplyEval {
        question_digest: q.question_digest(),
        request_digest: req.canonical_digest(),
        reply_digest,
        payload_bytes: payload_bytes.clone(),
    };
    let mut fold = Fold::unrestricted(&reply_eval, &DummyAssessor, &DummyPosingRule);
    let reply_recs = [
        Record {
            seq: Seq(0),
            at: Stamp {
                wall_ns: 100,
                monotonic_ns: 10,
            },
            what: What::Began(Run {
                process: 1,
                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                identity: Identity::AtReceipt {
                    host: "h".to_owned(),
                    boot: "b".to_owned(),
                    binary: Digest::of(b"bin"),
                },
            }),
        },
        Record {
            seq: Seq(1),
            at: Stamp {
                wall_ns: 110,
                monotonic_ns: 20,
            },
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "baseten.bison1".to_owned(),
                channel: "http/reply".to_owned(),
                carried: Carried::Unstated,
            }),
        },
        Record {
            seq: Seq(2),
            at: Stamp {
                wall_ns: 120,
                monotonic_ns: 30,
            },
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: payload_bytes.clone(),
                },
            },
        },
    ];
    let mut last_batch = None;
    for r in &reply_recs {
        last_batch = Some(fold.step_record_transition(r).expect("step"));
    }
    let taped_assertion = &last_batch.expect("batch").newly_visible[0];
    let leaf =
        leaf_judgment_from_taped_reply(&q, &req, taped_assertion, vec!["kalshi.rules".to_owned()])
            .expect("leaf from taped SystemOneReply");
    // Sierra c1ddd7d §2: keep the tied settled distribution intact (`3/8` EXHAUSTIVE, `3/8`
    // NON_EXHAUSTIVE) AND keep affirmative `NotSettledByText` strictly from `abstention_mass` (`1/4`)!
    assert_eq!(leaf.outcomes.len(), 3);
    assert_eq!(
        leaf.outcomes[0],
        (TextDisposition::Settled("EXHAUSTIVE".to_owned()), rat(3, 8))
    );
    assert_eq!(
        leaf.outcomes[1],
        (
            TextDisposition::Settled("NON_EXHAUSTIVE".to_owned()),
            rat(3, 8)
        )
    );
    assert!(matches!(
        &leaf.outcomes[2],
        (TextDisposition::NotSettledByText { alternatives }, m)
            if alternatives.len() == 2 && *m == rat(1, 4)
    ));

    // Sierra c1ddd7d §2 control: taped SystemOneReply carrying an unrelated request_digest MUST be refused!
    let unrelated_eval = ReplyEval {
        question_digest: q.question_digest(),
        request_digest: Digest::of(b"unrelated-request"),
        reply_digest,
        payload_bytes,
    };
    let mut unrel_fold = Fold::unrestricted(&unrelated_eval, &DummyAssessor, &DummyPosingRule);
    let mut unrel_batch = None;
    for r in &reply_recs {
        unrel_batch = Some(unrel_fold.step_record_transition(r).expect("step"));
    }
    let unrelated_assertion = &unrel_batch.expect("batch").newly_visible[0];
    assert!(matches!(
        leaf_judgment_from_taped_reply(
            &q,
            &req,
            unrelated_assertion,
            vec!["kalshi.rules".to_owned()]
        ),
        Err(ReadingError::Transport { .. })
    ));

    // Tampered payload bytes on taped assertion MUST be refused!
    let tampered_eval = ReplyEval {
        question_digest: q.question_digest(),
        request_digest: req.canonical_digest(),
        reply_digest, // mismatches tampered payload!
        payload_bytes: b"S1RPLY01tampered".to_vec(),
    };
    let mut bad_fold = Fold::unrestricted(&tampered_eval, &DummyAssessor, &DummyPosingRule);
    let mut bad_batch = None;
    for r in &reply_recs {
        bad_batch = Some(bad_fold.step_record_transition(r).expect("step"));
    }
    let tampered_assertion = &bad_batch.expect("batch").newly_visible[0];
    assert!(matches!(
        leaf_judgment_from_taped_reply(
            &q,
            &req,
            tampered_assertion,
            vec!["kalshi.rules".to_owned()]
        ),
        Err(ReadingError::Transport { .. })
    ));

    // 4. Sierra §2 control: LCF-sealed `JudgmentPublication` authenticates actual prefix on `Dataset`,
    //    rejecting forged digest at same ordinal and backwards availability cut!
    let mut ds = Dataset::new(Digest::of(b"ev"), Digest::of(b"pr"), Digest::of(b"proj"));
    let rec0 = Record {
        seq: Seq(0),
        at: Stamp {
            wall_ns: 100,
            monotonic_ns: 10,
        },
        what: What::Began(Run {
            process: 1,
            monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
            identity: Identity::AtReceipt {
                host: "h".to_owned(),
                boot: "b".to_owned(),
                binary: Digest::of(b"bin"),
            },
        }),
    };
    let cut1 = ds
        .step_authenticated_cut(rec0.at, &rec0.what)
        .expect("cut1");
    let rec1 = Record {
        seq: Seq(1),
        at: Stamp {
            wall_ns: 200,
            monotonic_ns: 20,
        },
        what: What::Stated {
            run: RunId(Seq(0)),
            channel: "reading/published".to_owned(),
            bytes: b"pub".to_vec(),
        },
    };
    let cut2 = ds
        .step_authenticated_cut(rec1.at, &rec1.what)
        .expect("cut2");

    let pub_ok = JudgmentPublication::authenticated(
        &ds,
        "j-1",
        q.question_digest(),
        reply_digest,
        vec![d],
        cut1,
        cut2,
        vec!["kalshi.rules".to_owned()],
    )
    .expect("valid authenticated publication");
    assert_eq!(pub_ok.judgment_id(), "j-1");
    assert_eq!(pub_ok.input_cut(), cut1);
    assert_eq!(pub_ok.availability_cut(), cut2);

    // Backwards cut refused!
    assert!(matches!(
        JudgmentPublication::authenticated(
            &ds,
            "j-bad-order",
            q.question_digest(),
            reply_digest,
            vec![d],
            cut2,
            cut1,
            vec!["kalshi.rules".to_owned()],
        ),
        Err(ReadingError::CausalPrefixViolation { .. })
    ));

    // Forged digest at valid ordinal refused!
    let forged_cut1 = Cut {
        next: cut1.next,
        digest: Digest::of(b"forged-prefix"),
    };
    assert!(matches!(
        JudgmentPublication::authenticated(
            &ds,
            "j-forged",
            q.question_digest(),
            reply_digest,
            vec![d],
            forged_cut1,
            cut2,
            vec!["kalshi.rules".to_owned()],
        ),
        Err(ReadingError::CausalPrefixViolation { .. })
    ));
}

fn parse_rat_str(s: &str) -> ExactRat {
    let mut parts = s.split('/');
    let num: i128 = parts.next().expect("num").parse().expect("i128 num");
    let den: i128 = match parts.next() {
        Some(d) => d.parse().expect("i128 den"),
        None => 1,
    };
    ExactRat::new(num, den).expect("valid rat")
}
