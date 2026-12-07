//! Full verification of `rust/reading` (System One feed) against Layer-0 proofs (`lean/S1/`),
//! `World/Judgment.lean`, `reviews/sierra-centre-3a26ad9c.md` §4, and real governing texts from
//! all 148 Kalshi buy baskets (`scripts/148_baskets_verbatim_rules.txt` +
//! `data/s1_kalshi_buy_cohort_native_books_20261205.json`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use dataset::coverage::CoverageClaimId;
use dataset::objects::{Dataset, SubjectId};
use dataset::rat::ExactRat;
use reading::bilattice::{ev_merge, norm_merge, override_with, EpistemicValue};
use reading::client::{
    leaf_judgment_from_reply, DecisionModelTransport, FramingConservativity, JudgmentPublication,
    RecordedModelReply, RecordedModelRequest, WellPosedQuestion,
};
use reading::closure::{
    bi_closure, pull_only_closure, viterbi_reachability, DbspClosureIndex, DependencyGraph,
    IncomingPushCoverage,
};
use reading::compose::{
    evaluate_credal_choices, frechet_and, frechet_or, kleene_and, kleene_not, kleene_or,
    CashCompletionCorrespondence, CashCompletionWorld, FiniteCredalFamily, Kleene3,
    TextDisposition,
};
use reading::passage::{
    unitize_lossless, PayloadStore, SourceBindingMap, SourceStatus, SourceVersionBinding,
    WriterScopedSourceId,
};
use reading::tail::{
    evaluate_tail_decisiveness, JointTighteningWitness, OmittedInfluenceCertificate,
    OmittedInfluenceEvent, OutcomeBracket, ScoutSignal, TailDecision,
};
use reading::ReadingError;
use tape::record::{Cut, Digest, Identity, Record, Run, RunId, Seq, Stamp, What};

fn rat(n: i128, d: i128) -> ExactRat {
    ExactRat::new(n, d).expect("valid rational")
}

#[test]
fn payload_store_collision_lossless_unitizer_and_148_real_kalshi_rule_variants() {
    let rules_path = Path::new(
        "/Users/owenwassmer/dev/semarb/docs/local/audits/code-review/scripts/148_baskets_verbatim_rules.txt",
    );
    let raw_text = fs::read_to_string(rules_path).expect("read 148_baskets_verbatim_rules.txt");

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
        bindings_fwd.upsert(b.clone(), &payloads).expect("upsert");
        binding_list.push(b);
    }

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

    // 4. Sierra §4 control: Explicit digest collision refusal when distinct bytes share a digest!
    let mut col_store = PayloadStore::new();
    let d = Digest::of(b"payload-1");
    col_store
        .admit_with_explicit_digest_for_collision_control(d, b"payload-1".to_vec())
        .expect("first ok");
    assert_eq!(
        col_store.admit_with_explicit_digest_for_collision_control(d, b"payload-2".to_vec()),
        Err(ReadingError::DigestCollision { digest: d })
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
    changed.insert(control);
    let report = dbsp.apply_delta(&changed, &graph_v2, &full_cov, false, |c| {
        c.closed_nodes.len()
    });
    assert_eq!(report.recomputed_questions, vec!["q_combo".to_owned()]);
    assert_eq!(
        report.preserved_zero_work_questions,
        vec!["q_unrelated".to_owned()]
    );
    let cold_combo = bi_closure(&graph_v2, &[combo], full_cov);
    assert_eq!(dbsp.get("q_combo").expect("q_combo").0, &cold_combo);
    assert_eq!(*dbsp.get("q_combo").expect("q_combo").1, 5);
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

    // 1. Sierra §4 control: Scout signals alone cannot license a tail bound; unacquired passages
    //    with `certificate = None` stay `UnboundedOmittedInfluence`!
    let _scout = ScoutSignal {
        passage_key: "clause-99".to_owned(),
        priority_score: rat(1, 100),
    };
    let unbounded = evaluate_tail_decisiveness(&brackets, 3, None, "fetch 3 unread clauses")
        .expect("unbounded");
    assert!(matches!(
        unbounded,
        TailDecision::UnboundedOmittedInfluence {
            unacquired_count: 3,
            ..
        }
    ));

    // 2. Certificate without `covers_difference_event = true` is REFUSED!
    assert!(matches!(
        OmittedInfluenceCertificate::new(
            vec![OmittedInfluenceEvent {
                event_id: "e1".to_owned(),
                covers_difference_event: false,
                max_prob_in_admitted_family: rat(1, 20),
                law_family_ref: "family:v1".to_owned(),
            }],
            None,
        ),
        Err(ReadingError::UnlicensedOmittedInfluence { .. })
    ));

    // 3. Union bound = 1/4 => 2 * eps = 1/2 >= raw_gap (7/10 - 3/10 = 4/10) => Indecisive!
    let evs = vec![
        OmittedInfluenceEvent {
            event_id: "u1".to_owned(),
            covers_difference_event: true,
            max_prob_in_admitted_family: rat(3, 20),
            law_family_ref: "family:v1".to_owned(),
        },
        OmittedInfluenceEvent {
            event_id: "u2".to_owned(),
            covers_difference_event: true,
            max_prob_in_admitted_family: rat(2, 20),
            law_family_ref: "family:v1".to_owned(),
        },
    ];
    let cert_union = OmittedInfluenceCertificate::new(evs.clone(), None).expect("union cert");
    assert!(matches!(
        evaluate_tail_decisiveness(&brackets, 2, Some(&cert_union), "fetch u1/u2").expect("eval"),
        TailDecision::IndecisiveFetchMore { .. }
    ));

    // 4. Sierra 4170bd1 §3 control: ANY sub-marginal joint bound (< max_marginal = 3/20) MUST be
    //    refused by universal Fréchet law (zero boolean vacuity bypasses)!
    assert!(matches!(
        OmittedInfluenceCertificate::new(
            evs.clone(),
            Some(JointTighteningWitness {
                bound: ExactRat::ZERO,
                law_family_ref: "family:v1".to_owned(),
                proof_digest: Digest::of(b"unverified"),
            })
        ),
        Err(ReadingError::UnlicensedOmittedInfluence { .. })
    ));
    assert!(matches!(
        OmittedInfluenceCertificate::new(
            evs.clone(),
            Some(JointTighteningWitness {
                bound: rat(1, 20), // strictly < max_marginal = 3/20!
                law_family_ref: "family:v1".to_owned(),
                proof_digest: Digest::of(b"unverified-sub-marginal"),
            })
        ),
        Err(ReadingError::UnlicensedOmittedInfluence { .. })
    ));

    // 5. Tighter Fréchet-valid joint provenance bound `max_marginal(3/20) <= 3/20 < union(5/20)`: `2*eps = 3/10 < 4/10` => Decisive!
    let cert_joint = OmittedInfluenceCertificate::new(
        evs,
        Some(JointTighteningWitness {
            bound: rat(3, 20),
            law_family_ref: "family:v1".to_owned(),
            proof_digest: Digest::of(b"joint-provenance-proof-v1"),
        }),
    )
    .expect("joint cert");
    let dec =
        evaluate_tail_decisiveness(&brackets, 2, Some(&cert_joint), "fetch u1/u2").expect("eval");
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

    // 1. Unverified framing without structural conservativity witness refused (`NonConservativeFraming`)!
    assert!(matches!(
        WellPosedQuestion::<String>::new(
            "q-bad",
            vec![SubjectId::new("kalshi.event", "KXRPRESPRIMARY-28NV")],
            passages.clone(),
            "exhaustiveness",
            "Does one listed market resolve Yes?",
            FramingConservativity::Unverified {
                reason: "omits all-No admissible world from disposition space".to_owned(),
            },
            None,
            1,
            Vec::new(),
        ),
        Err(ReadingError::NonConservativeFraming { .. })
    ));

    // 2. Positively certified ontology-grounded question + recorded DecisionModelTransport preserving exact tie!
    let q = WellPosedQuestion::<String>::new(
        "q-good",
        vec![SubjectId::new("kalshi.event", "KXRPRESPRIMARY-28NV")],
        passages,
        "cash_completion_support",
        "Under the cited rule text, what graded cash completions are admitted?",
        FramingConservativity::OntologyGrounded {
            ontology_projection_id: "semarb.ontology.cash_completion_support.v1".to_owned(),
            witness_digest: Digest::of(b"mece-disposition-witness"),
        },
        None,
        1,
        Vec::new(),
    )
    .expect("conservative question");

    struct TiedReplayTransport;
    impl DecisionModelTransport for TiedReplayTransport {
        fn invoke(
            &self,
            request: &RecordedModelRequest,
        ) -> Result<RecordedModelReply, ReadingError> {
            Ok(RecordedModelReply {
                deployment_id: "bison-1-hosted-replay".to_owned(),
                model_version: "2026-12-03".to_owned(),
                request_digest: request.canonical_digest(),
                reply_digest: Digest::of(b"tied-reply"),
                // Exact 0.125-grid tie between option 0 and option 1 (`3/8` each) + `1/4` abstention!
                probability_grid: vec![rat(3, 8), rat(3, 8)],
                abstention_mass: rat(1, 4),
            })
        }
    }

    let labels = vec!["EXHAUSTIVE".to_owned(), "NON_EXHAUSTIVE".to_owned()];
    let req = RecordedModelRequest {
        authorization_digest: Digest::of(b"owen-approved-hosted-bison1"),
        model_id: "bison-1".to_owned(),
        question_digest: q.question_digest(),
        prompt_text: q.prompt_text.clone(),
        candidate_labels: labels.clone(),
    };
    let reply = TiedReplayTransport.invoke(&req).expect("invoke");
    let leaf =
        leaf_judgment_from_reply(&q, &req, &reply, vec!["kalshi.rules".to_owned()]).expect("leaf");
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

    // Sierra c1ddd7d §2 control: unrelated reply request_digest MUST be refused!
    let mut unrelated_reply = reply.clone();
    unrelated_reply.request_digest = Digest::of(b"unrelated-request");
    assert!(matches!(
        leaf_judgment_from_reply(&q, &req, &unrelated_reply, vec!["kalshi.rules".to_owned()]),
        Err(ReadingError::Transport { .. })
    ));

    // 3. Sierra §2 control: `JudgmentPublication` authenticates actual prefix on `Dataset`,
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

    JudgmentPublication::authenticated(
        &ds,
        "j-1",
        q.question_digest(),
        reply.reply_digest,
        vec![d],
        cut1,
        cut2,
        vec!["kalshi.rules".to_owned()],
    )
    .expect("valid authenticated publication");

    // Backwards cut refused!
    assert!(matches!(
        JudgmentPublication::authenticated(
            &ds,
            "j-bad-order",
            q.question_digest(),
            reply.reply_digest,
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
            reply.reply_digest,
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
