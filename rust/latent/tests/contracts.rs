//! Comprehensive contract & wrong-system test suite realizing ALL 6 pillars of
//! `lean/SemArb/Realization/Latent.lean` (605 lines).

use std::path::Path;

use dataset::clock::{ClockDomain, Instant, TimePrecision};
use dataset::evaluator::{
    AssertionContent, EstablishedAssertion, EvaluatedPermittedQuery, PermittedAssertionView,
    PermittedCoverageSummary, PosingProposal, PosingRule, ProvenanceStratum, RawRecordEvaluator,
    RestrictedAssessor,
};
use dataset::fold::Fold;
use dataset::objects::{AnswerType, AnswerValue, Dataset, OccurrenceId, SubjectId};
use dataset::permission::{InformationTerm, RecordClearance};
use dataset::rat::ExactRat;
use dataset::scoring::LikelihoodKlBallCertificate;
use latent::bundle::{
    ArchSpec, AuthorizedActivation, ScopedCalibrationSummary, WeightBundle, WeightBundleManifest,
};
use latent::engine::LatentEngine;
use latent::gate::{evaluate_gate_step_10, BisimulationProbe, GateStep10Thresholds, GaugePair};
use latent::math::usize_to_f32;
use latent::query::{
    AnswerEnclosure, CheckerVerdict, DeskMove, DiscoveryTrigger, GovernedAnswer, LatentAnswer,
    LatentQuery, ProposalKind,
};
use latent::state::{LatentState, WorkspaceFact};
use latent::LatentError;
use reading::passage::{SourceStatus, SourceVersionBinding, WriterScopedSourceId};
use tape::record::{
    Carried, Cut, Digest, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What,
};

fn test_spec() -> ArchSpec {
    // Fast schema for unit contracts (d_sem=16, d_z=16, d_g=8, d_h=16); real BGE/MLX uses
    // ArchSpec::bge_small_default() (d_sem=384, d_z=128, d_g=64, d_h=128).
    ArchSpec {
        d_sem: 16,
        d_z: 16,
        d_g: 8,
        d_h: 16,
        d_obs: 24,
        d_act: 16,
        d_exog: 16,
        num_heads: 4,
        max_hypotheses: 4,
    }
}

fn rule_5_3_term() -> InformationTerm {
    InformationTerm::pmus_rule_5_3_n_vii("latent_general_pricing")
}

fn unit_vec(dim: usize, seed: usize) -> Vec<f32> {
    let mut v = Vec::with_capacity(dim);
    let mut norm_sq = 0.0f32;
    for i in 0..dim {
        let val = (usize_to_f32((i + 1) * (seed + 3)) * 0.37).sin();
        norm_sq += val * val;
        v.push(val);
    }
    let inv = 1.0f32 / norm_sq.sqrt().max(1e-6);
    v.into_iter().map(|x| x * inv).collect()
}

fn stamp(wall_s: u64, mono_ns: u64) -> Stamp {
    Stamp {
        wall_ns: wall_s * 1_000_000_000,
        monotonic_ns: mono_ns,
    }
}

struct MiniRawEval;

impl RawRecordEvaluator for MiniRawEval {
    fn version_digest(&self) -> Digest {
        Digest::of(b"mini-raw-eval-v1")
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        stream: Option<&Opened>,
        cut_after: Cut,
    ) -> Result<Vec<EstablishedAssertion>, dataset::DatasetError> {
        let Some(opened) = stream else {
            return Ok(Vec::new());
        };
        let What::Received { frame, .. } = &record.what else {
            return Ok(Vec::new());
        };
        let text = std::str::from_utf8(&frame.bytes).expect("utf8");
        let parts: Vec<&str> = text.split(':').collect();
        if parts.len() < 3 {
            return Ok(Vec::new());
        }
        let kind = parts[0];
        let slug = parts[1];
        let price_bp: i128 = parts[2].parse().expect("bp");
        let price = ExactRat::new(price_bp, 10_000)?;
        let content = match kind {
            "TRADE" => AssertionContent::TradePrint {
                price,
                size: ExactRat::from_int(50),
                aggressor_side: Some("buy".to_owned()),
            },
            "BOOK" => AssertionContent::OrderBookLevel {
                side: "bid".to_owned(),
                price,
                size: ExactRat::from_int(100),
            },
            "BARRED_RFQ" => AssertionContent::StructuredSchema {
                schema_tag: "live_rfq".to_owned(),
                canonical_bytes: frame.bytes.clone(),
            },
            _ => AssertionContent::Settlement {
                method: "EVENT_TIER_1".to_owned(),
                is_preliminary: Some(false),
                payout: price,
                unit: "usd".to_owned(),
            },
        };
        Ok(vec![EstablishedAssertion {
            record_seq: record.seq,
            available_at: cut_after.next,
            row_id: format!("pmus.{kind}.v1"),
            content,
            occurrence_id: Some(OccurrenceId {
                authority: opened.origin.clone(),
                occurrence_key: format!("{slug}:{kind}"),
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
            subject: SubjectId::new("pmus.slug", slug),
            arrival: None,
            releases_condition: None,
        }])
    }
}

struct NoopAssessor;
impl RestrictedAssessor for NoopAssessor {
    fn assessor_digest(&self) -> Digest {
        Digest::of(b"noop-assessor-v1")
    }
    fn assess_posing(
        &self,
        _posing: &PosingProposal,
        _posing_permitted_step: u64,
        _permitted_view: &PermittedAssertionView<'_>,
        _coverage: &PermittedCoverageSummary,
    ) -> Result<EvaluatedPermittedQuery, dataset::DatasetError> {
        unreachable!("no posings emitted")
    }
}

struct NoopPosingRule;
impl PosingRule for NoopPosingRule {
    fn rule_id(&self) -> &str {
        "noop"
    }
    fn rule_version(&self) -> &str {
        "v1"
    }
    fn rule_digest(&self) -> Digest {
        Digest::of(b"noop-rule-v1")
    }
    fn propose_posings(
        &self,
        _permitted_view: &PermittedAssertionView<'_>,
        _next_posing_id: &mut u64,
    ) -> Result<Vec<PosingProposal>, dataset::DatasetError> {
        Ok(Vec::new())
    }
}

fn make_tape_records_no_as(events: &[(u64, &str)]) -> Vec<Record> {
    let mut recs = vec![
        Record {
            seq: Seq(0),
            at: stamp(1_796_600_000, 1_000),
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
            at: stamp(1_796_600_001, 2_000),
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "pmus".to_owned(),
                channel: "ws/markets:trades".to_owned(),
                carried: Carried::Connection {
                    transport: "ws".to_owned(),
                    endpoint: "wss://api.polymarket.us".to_owned(),
                },
            }),
        },
    ];
    for (i, &(wall_s, payload)) in events.iter().enumerate() {
        let idx = u64::try_from(i).expect("idx fits u64");
        recs.push(Record {
            seq: Seq(idx + 2),
            at: stamp(wall_s, (idx + 3) * 1_000_000),
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: 1,
                    bytes: payload.as_bytes().to_vec(),
                },
            },
        });
    }
    recs
}

#[test]
fn weight_bundle_integrity_roundtrip_custody_free_and_tamper_controls() {
    let spec = test_spec();
    let eval_digest = Digest::of(b"exact-establishes-v1");
    let train_digest = Digest::of(b"permitted-train-prefix-v1");
    let base = WeightBundle::deterministic_init(
        spec,
        "zstar-test-v1",
        eval_digest,
        rule_5_3_term(),
        train_digest,
        42,
    )
    .expect("deterministic init");

    // Round-trip through canonical manifest.json + weights.bin.
    let (json_bytes, bin_bytes) = base.to_json_and_bytes();
    let reloaded = WeightBundle::load_and_verify(&json_bytes, &bin_bytes).expect("round-trip load");
    assert_eq!(base.bundle_digest(), reloaded.bundle_digest());

    // Tampering 1 byte of weights.bin MUST be rejected with DigestMismatch.
    let mut tampered = bin_bytes.clone();
    tampered[0] ^= 0xFF;
    let err =
        WeightBundle::load_and_verify(&json_bytes, &tampered).expect_err("must reject tamper");
    assert!(matches!(err, LatentError::DigestMismatch { .. }));

    // NaN weight MUST be rejected even if weights_sha256 matches!
    let mut nan_bin = bin_bytes.clone();
    let nan_bytes = f32::NAN.to_le_bytes();
    nan_bin[0..4].copy_from_slice(&nan_bytes);
    let mut bad_manifest = base.manifest().clone();
    bad_manifest.weights_sha256 = Digest::of(&nan_bin);
    let bad_weights: Vec<f32> = nan_bin
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&c| f32::from_le_bytes(c))
        .collect();
    let err_nan = WeightBundle::from_parts(bad_manifest, bad_weights).expect_err("reject NaN");
    assert!(matches!(err_nan, LatentError::NonFiniteValue { .. }));

    // Non-causal calibration summary (`issued >= revealed`) MUST be refused!
    let mut non_causal_m: WeightBundleManifest = base.manifest().clone();
    non_causal_m.calibration.push(ScopedCalibrationSummary {
        scope_id: "kalshi.15m".to_owned(),
        population_id: "oos".to_owned(),
        causal_selected_step: 10,
        causal_issued_step: 20,
        causal_revealed_step: 20, // NOT strictly > issued!
        proper_brier: Some(ExactRat::new(1, 5).expect("1/5")),
        escrow_e_value: None,
        kl_certificate: None,
        realized_net_cash_usd: None,
    });
    let weights_clean: Vec<f32> = bin_bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&c| f32::from_le_bytes(c))
        .collect();
    assert!(matches!(
        WeightBundle::from_parts(non_causal_m, weights_clean),
        Err(LatentError::BundleIntegrity { .. })
    ));

    // Cut-authenticated activation: succeeds on authenticated cut, refuses forged cut!
    let mut ds = Dataset::new(
        eval_digest,
        Digest::of(b"assessor-v1"),
        Digest::of(b"rule-v1"),
    );
    let rec = Record {
        seq: Seq(0),
        at: stamp(1_796_600_000, 1_000),
        what: What::Began(Run {
            process: 7,
            monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
            identity: Identity::AtReceipt {
                host: "h".to_owned(),
                boot: "b".to_owned(),
                binary: Digest::of(b"bin"),
            },
        }),
    };
    let valid_cut = ds
        .step_authenticated_cut(rec.at, &rec.what)
        .expect("auth cut");
    // Cut-authenticated activation: refuses empty cut & unissued authorization seq; succeeds on
    // authenticated cut with `recorded_authorization_seq < activated_at_cut.next` (`sierra-4170bd1` §2)!
    assert!(matches!(
        AuthorizedActivation::verify_on(&base, Digest::of(b"unissued"), Seq(0), Cut::empty(), &ds,),
        Err(LatentError::UnauthorizedActivation { .. })
    ));
    let act =
        AuthorizedActivation::verify_on(&base, Digest::of(b"owen-auth"), Seq(0), valid_cut, &ds)
            .expect("verified activation");
    assert_eq!(act.recorded_authorization_seq(), Seq(0));
    assert_eq!(act.activated_at_cut(), valid_cut);
    let engine = LatentEngine::authorized(base.clone(), act).expect("authorized engine");
    assert_eq!(engine.bundle().bundle_digest(), base.bundle_digest());

    // Unissued seq == valid_cut.next MUST be refused!
    assert!(matches!(
        AuthorizedActivation::verify_on(
            &base,
            Digest::of(b"future-auth"),
            valid_cut.next,
            valid_cut,
            &ds,
        ),
        Err(LatentError::UnauthorizedActivation { .. })
    ));

    let forged_cut = Cut {
        next: valid_cut.next,
        digest: Digest::of(b"forged-cut-digest"),
    };
    assert!(matches!(
        AuthorizedActivation::verify_on(&base, Digest::of(b"owen-auth"), Seq(0), forged_cut, &ds,),
        Err(LatentError::UnauthorizedActivation { .. })
    ));
}

#[test]
fn eq4_eq5_corpus_permutation_invariance_byte_recovery_and_minute_one_init() {
    let spec = test_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "zstar-corpus-v1",
        Digest::of(b"eval"),
        InformationTerm::Unrestricted,
        Digest::of(b"train"),
        101,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);

    // Two distinct writer-scoped bindings sharing IDENTICAL verbatim bytes stay independent!
    let shared_rule = b"If the nominee wins the party primary by certification date, the contract resolves to $1.00; if no named candidate wins, all named contracts resolve to $0.00.".to_vec();
    let other_rule = b"Resolves to the arithmetic average of the 60 CF Benchmarks BRTI ticks in the final minute prior to expiration.".to_vec();

    let d_shared = Digest::of(&shared_rule);
    let d_other = Digest::of(&other_rule);

    let b1 = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "KXRPRESPRIMARY-A", "v1"),
        payload_digest: d_shared,
        valid_from: None,
        valid_until: None,
        precedence: 10,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let b2 = SourceVersionBinding {
        id: WriterScopedSourceId::new("pmus", "PRIMARY-MIRROR-A", "v1"),
        payload_digest: d_shared, // IDENTICAL bytes, DIFFERENT writer-scoped binding!
        valid_from: None,
        valid_until: None,
        precedence: 10,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let b3 = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "KXBTC15M-RULES", "v2"),
        payload_digest: d_other,
        valid_from: None,
        valid_until: None,
        precedence: 20,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };

    let blk1 = vec![unit_vec(spec.d_sem, 1), unit_vec(spec.d_sem, 2)];
    let blk2 = vec![unit_vec(spec.d_sem, 1), unit_vec(spec.d_sem, 2)];
    let blk3 = vec![unit_vec(spec.d_sem, 9), unit_vec(spec.d_sem, 10)];

    // Admit in order [b1, b2, b3] vs reversed [b3, b2, b1] -> BIT-IDENTICAL corpus_digest!
    let mut s_fwd = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    engine
        .admit_source(&mut s_fwd, b1.clone(), shared_rule.clone(), blk1.clone())
        .expect("b1");
    engine
        .admit_source(&mut s_fwd, b2.clone(), shared_rule.clone(), blk2.clone())
        .expect("b2");
    engine
        .admit_source(&mut s_fwd, b3.clone(), other_rule.clone(), blk3.clone())
        .expect("b3");

    let mut s_rev = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    engine
        .admit_source(&mut s_rev, b3.clone(), other_rule.clone(), blk3)
        .expect("b3");
    engine
        .admit_source(&mut s_rev, b2.clone(), shared_rule.clone(), blk2)
        .expect("b2");
    engine
        .admit_source(&mut s_rev, b1.clone(), shared_rule.clone(), blk1)
        .expect("b1");

    assert_eq!(
        s_fwd.corpus.corpus_digest(),
        s_rev.corpus.corpus_digest(),
        "Eq. 4 violation: corpus_digest must be bit-exact permutation-invariant!"
    );
    assert_eq!(s_fwd.corpus.encoded.len(), 3);
    assert_eq!(
        s_fwd.corpus.payloads.len(),
        2,
        "identical bytes stored once"
    );
    assert_eq!(
        s_fwd.corpus.fetch_admitted_bytes(d_shared),
        Some(shared_rule.as_slice()),
        "Eq. 5 exact admitted byte recovery"
    );

    // Minute-one semantic initialization BEFORE first trade print!
    let brand_new = SubjectId::new("kalshi.ticker", "KXBTC15M-NEW-MINUTE1");
    engine
        .init_subject_from_meaning(&mut s_fwd, brand_new.clone(), &b3.id)
        .expect("minute-one init");
    let st = s_fwd
        .streams
        .subjects
        .get(&brand_new)
        .expect("initialized subject present");
    assert!(st.initialized_from_meaning);
    assert_eq!(st.update_count, 0, "zero prints observed yet");
    let l2_norm: f32 = st.latent.iter().map(|x| x * x).sum::<f32>().sqrt();
    assert!(
        l2_norm > 1e-4,
        "minute-one initSubjectFromMeaning MUST produce non-zero latent prior before first print!"
    );

    // ProvenanceWorkspace enforces S1.WorkspaceProvenance: QueryHyp CANNOT flow into RecordObs!
    let illegal = s_fwd.workspace.insert_checked(WorkspaceFact {
        fact_id: "bad-downflow".to_owned(),
        stratum: ProvenanceStratum::RecordObs,
        payload_digest: d_shared,
        source_strata: vec![ProvenanceStratum::QueryHyp],
    });
    assert!(matches!(illegal, Err(LatentError::StratumViolation { .. })));

    // Forking a QueryHyp leaves persistent workspace untouched!
    let persistent_before = s_fwd.workspace.persistent_facts().len();
    let forked = s_fwd
        .workspace
        .fork_with_hypothesis(WorkspaceFact {
            fact_id: "ephemeral-hyp".to_owned(),
            stratum: ProvenanceStratum::QueryHyp,
            payload_digest: d_other,
            source_strata: vec![ProvenanceStratum::CorpusDecl],
        })
        .expect("fork hyp");
    assert_eq!(forked.len(), s_fwd.workspace.len() + 1);
    assert_eq!(s_fwd.workspace.persistent_facts().len(), persistent_before);
}

#[test]
fn rule_5_3_n_vii_permitted_factoring_bit_identity_and_eq1_equivariance() {
    let spec = test_spec();
    let term = rule_5_3_term();
    let classify = |rec: &Record| -> RecordClearance {
        if let What::Received { frame, .. } = &rec.what {
            if frame.bytes.starts_with(b"BARRED_RFQ:") {
                return RecordClearance::BarredUntilReleased {
                    release_key: "rfq:never".to_owned(),
                };
            }
        }
        RecordClearance::Permitted
    };

    // Tape A (clean) vs Tape B (padded with barred live RFQs at other timestamps, identical
    // permitted events at identical timestamps!).
    let tape_a = make_tape_records_no_as(&[
        (1_796_600_010, "BOOK:btc-15m:5200"),
        (1_796_600_020, "TRADE:btc-15m:5400"),
        (1_796_600_030, "TRADE:btc-15m:5600"),
    ]);
    let tape_b = make_tape_records_no_as(&[
        (1_796_600_005, "BARRED_RFQ:rfq-1:9900"),
        (1_796_600_010, "BOOK:btc-15m:5200"),
        (1_796_600_015, "BARRED_RFQ:rfq-2:1200"),
        (1_796_600_020, "TRADE:btc-15m:5400"),
        (1_796_600_025, "BARRED_RFQ:rfq-3:8800"),
        (1_796_600_030, "TRADE:btc-15m:5600"),
    ]);

    let mut fold_a = Fold::restricted(
        &MiniRawEval,
        &NoopAssessor,
        &NoopPosingRule,
        term.clone(),
        classify,
    )
    .expect("fold a");
    for r in &tape_a {
        fold_a.step_record(r).expect("step a");
    }
    let mut fold_b = Fold::restricted(
        &MiniRawEval,
        &NoopAssessor,
        &NoopPosingRule,
        term.clone(),
        classify,
    )
    .expect("fold b");
    for r in &tape_b {
        fold_b.step_record(r).expect("step b");
    }

    let bundle = WeightBundle::deterministic_init(
        spec,
        "zstar-rfq-clean-v1",
        Digest::of(b"mini-raw-eval-v1"),
        term.clone(),
        fold_a.permitted_view().projection_digest(),
        77,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);

    let z_a = engine
        .assimilate(
            &fold_a.permitted_view(),
            &fold_a.permitted_coverage_summary(),
            &[],
            &[],
            &[],
        )
        .expect("assimilate a");
    let z_b = engine
        .assimilate(
            &fold_b.permitted_view(),
            &fold_b.permitted_coverage_summary(),
            &[],
            &[],
            &[],
        )
        .expect("assimilate b");

    assert_eq!(
        z_a.state_distance(&z_b).expect("dist"),
        ExactRat::ZERO,
        "Rule 5.3(n)(vii) permitted factoring MUST produce distZ == 0 across barred RFQ padding!"
    );

    // Every readout and move_value MUST be bit-identical across z_a and z_b!
    let subj = SubjectId::new("pmus.slug", "btc-15m");
    let q = LatentQuery::CredalDistribution {
        scope_id: "btc15m".to_owned(),
        subject: subj.clone(),
        kl_certificate: None,
    };
    let r_a = engine
        .read(&z_a, &q, None, &AnswerEnclosure::UnboundedOpen)
        .expect("read a");
    let r_b = engine
        .read(&z_b, &q, None, &AnswerEnclosure::UnboundedOpen)
        .expect("read b");
    assert_eq!(r_a, r_b);

    let mv = DeskMove::VenueAct {
        intent_id: "act-1".to_owned(),
        subjects: vec![subj],
        estimated_cost_usd: ExactRat::new(1, 100).expect("1c"),
    };
    assert_eq!(
        engine.move_value(&z_a, &mv).expect("mv a"),
        engine.move_value(&z_b, &mv).expect("mv b")
    );

    // Eq. 1 exact equivariance: assimilate(prefix) stepped by final assertion == assimilate(full)!
    let mut fold_prefix =
        Fold::restricted(&MiniRawEval, &NoopAssessor, &NoopPosingRule, term, classify)
            .expect("fold prefix");
    for r in &tape_a[..tape_a.len() - 1] {
        fold_prefix.step_record(r).expect("step prefix");
    }
    let mut z_stepped = engine
        .assimilate(
            &fold_prefix.permitted_view(),
            &fold_prefix.permitted_coverage_summary(),
            &[],
            &[],
            &[],
        )
        .expect("assimilate prefix");
    let view_a = fold_a.permitted_view();
    let last_entry = view_a.entries().last().expect("last permitted assertion");
    engine
        .step_assertion(
            &mut z_stepped,
            last_entry,
            &fold_a.permitted_coverage_summary(),
            &[],
        )
        .expect("step last");
    assert_eq!(
        z_stepped.state_distance(&z_a).expect("eq1 dist"),
        ExactRat::ZERO,
        "Eq. 1 exact equivariance violated: step(assimilate(pv), r) != assimilate(pv + r)!"
    );
}

#[test]
fn polymorphic_query_universe_checked_enclosure_and_kl_ball_credal_reads() {
    let spec = test_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "zstar-poly-v1",
        Digest::of(b"eval"),
        InformationTerm::Unrestricted,
        Digest::of(b"train"),
        99,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);
    let mut state = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");

    let s1 = SubjectId::new("kalshi.ticker", "KXBTC15M-A");
    let s2 = SubjectId::new("pmus.slug", "btc-5m-mirror");
    let src_bytes = b"BTC 15m CFB BRTI settlement contract terms.".to_vec();
    let b1 = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "KXBTC15M-A", "v1"),
        payload_digest: Digest::of(&src_bytes),
        valid_from: None,
        valid_until: None,
        precedence: 10,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    engine
        .admit_source(
            &mut state,
            b1.clone(),
            src_bytes,
            vec![unit_vec(spec.d_sem, 5)],
        )
        .expect("admit");
    engine
        .init_subject_from_meaning(&mut state, s1.clone(), &b1.id)
        .expect("init s1");
    engine
        .init_subject_from_meaning(&mut state, s2.clone(), &b1.id)
        .expect("init s2");

    // 1. CredalDistribution with observation-verified LikelihoodKlBallCertificate (`rho = 1/40`).
    let kl_outcomes = vec![true; 200];
    let kl_preds = vec![ExactRat::new(99, 100).expect("0.99"); 200];
    let kl_cert = LikelihoodKlBallCertificate::verified_from_observations(
        &kl_outcomes,
        &kl_preds,
        ExactRat::new(99, 100).expect("0.99"),
        ExactRat::from_int(3),
        ExactRat::new(1, 20).expect("0.05"),
        ExactRat::new(1, 20).expect("1/20"),
        "kalshi.15m",
        "oos",
    )
    .expect("kl cert");
    let q_credal = LatentQuery::CredalDistribution {
        scope_id: "kalshi.15m".to_owned(),
        subject: s1.clone(),
        kl_certificate: Some(kl_cert),
    };
    let r_credal = engine
        .read(&state, &q_credal, None, &AnswerEnclosure::UnboundedOpen)
        .expect("credal read");
    match &r_credal.raw_learned {
        LatentAnswer::CredalProbability {
            point_p_yes,
            outer_lo,
            outer_hi,
            kl_enclosure,
        } => {
            assert!(outer_lo <= point_p_yes && point_p_yes <= outer_hi);
            assert!(kl_enclosure.is_some());
        }
        other @ (LatentAnswer::Scalar(_)
        | LatentAnswer::CashCorrespondence(_)
        | LatentAnswer::Continuation { .. }
        | LatentAnswer::MoveValue(_)
        | LatentAnswer::JointScopeAssessment { .. }
        | LatentAnswer::Proposal(_)) => panic!("unexpected answer variant: {other:?}"),
    }

    // 2. Checked-enclosure precedence (`Latent.lean:518, 523`):
    //    (a) Exact governs over learned while keeping raw_learned intact!
    let q_scalar = LatentQuery::ScalarLeaf {
        question_id: "q-settle".to_owned(),
        subject: s1.clone(),
        answer_type: AnswerType::GradedRational {
            unit: "usd".to_owned(),
        },
    };
    let exact_one = LatentAnswer::Scalar(AnswerValue::GradedRational {
        value: ExactRat::ONE,
        unit: "usd".to_owned(),
    });
    let tight_enclosure = AnswerEnclosure::RationalInterval {
        lo: ExactRat::new(9, 10).expect("0.9"),
        hi: ExactRat::ONE,
    };
    let r_exact = engine
        .read(&state, &q_scalar, Some(exact_one.clone()), &tight_enclosure)
        .expect("exact read");
    assert_eq!(r_exact.governed, GovernedAnswer::Exact(exact_one));
    assert_ne!(
        r_exact.raw_learned,
        LatentAnswer::Scalar(AnswerValue::GradedRational {
            value: ExactRat::ONE,
            unit: "usd".to_owned(),
        }),
        "raw_learned MUST stay untouched for Eq. 2 scoring!"
    );

    //    (b) On open query, learned answer OUTSIDE exact enclosure MUST be rejected!
    let impossible_enclosure = AnswerEnclosure::RationalInterval {
        lo: ExactRat::from_int(5),
        hi: ExactRat::from_int(6),
    };
    let r_rej = engine
        .read(&state, &q_scalar, None, &impossible_enclosure)
        .expect("rejected read");
    assert!(matches!(
        r_rej.governed,
        GovernedAnswer::RejectedOutsideEnclosure { .. }
    ));

    //    (c) Arbitrary unsupported GradedRational unit MUST be refused (`sierra-4170bd1` §3)!
    let q_bad_unit = LatentQuery::ScalarLeaf {
        question_id: "q-bad-unit".to_owned(),
        subject: s1.clone(),
        answer_type: AnswerType::GradedRational {
            unit: "barrels_of_oil".to_owned(),
        },
    };
    assert!(engine
        .read(&state, &q_bad_unit, None, &AnswerEnclosure::UnboundedOpen)
        .is_err());

    // 3. Graded set-valued CashCompletionCorrespondence + ArbitraryArityScope + all 5 DeskMoves.
    let q_cash = LatentQuery::CashCompletion {
        scope_id: "multi-venue-btc".to_owned(),
        subjects: vec![s1.clone(), s2.clone()],
    };
    let r_cash = engine
        .read(&state, &q_cash, None, &AnswerEnclosure::UnboundedOpen)
        .expect("cash read");
    assert!(matches!(
        r_cash.raw_learned,
        LatentAnswer::CashCorrespondence(_)
    ));

    let q_joint = LatentQuery::ArbitraryArityScope {
        scope_id: "joint-btc".to_owned(),
        subjects: vec![s1.clone(), s2.clone()],
    };
    let r_joint = engine
        .read(&state, &q_joint, None, &AnswerEnclosure::UnboundedOpen)
        .expect("joint read");
    assert!(matches!(
        r_joint.raw_learned,
        LatentAnswer::JointScopeAssessment { .. }
    ));

    for mv in [
        DeskMove::VenueAct {
            intent_id: "v1".to_owned(),
            subjects: vec![s1.clone()],
            estimated_cost_usd: ExactRat::new(1, 100).expect("1c"),
        },
        DeskMove::AcquireSource {
            job_id: "j1".to_owned(),
            premise: dataset::objects::OpenPremise {
                premise: "missing pmus authoritative settlement".to_owned(),
                job: "fetch /v1/markets/{slug}/settlement".to_owned(),
            },
            estimated_cost_usd: ExactRat::ZERO,
        },
        DeskMove::ReasonStep {
            scope_id: "joint-btc".to_owned(),
            step_index: 1,
            latency_decay_usd: ExactRat::new(1, 1000).expect("0.1c"),
        },
        DeskMove::VerifyWithExact {
            scope_id: "joint-btc".to_owned(),
            proposal_kind: ProposalKind::AdversarialMixture,
            compute_cost_usd: ExactRat::ZERO,
        },
        DeskMove::TrainOrScaleModel {
            target_model_id: "bison-adapter-v1".to_owned(),
            cost_asset: "USD".to_owned(),
            cost_usd: ExactRat::from_int(10),
        },
    ] {
        let _ = engine.move_value(&state, &mv).expect("move value");
    }
}

#[test]
fn recurrent_cegis_reasoner_superposition_refutation_halting_predict_and_discover() {
    let spec = test_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "zstar-cegis-v1",
        Digest::of(b"eval"),
        InformationTerm::Unrestricted,
        Digest::of(b"train"),
        314,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);
    let mut state = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");

    let s1 = SubjectId::new("kalshi.ticker", "KXPRIMARY-A");
    let s2 = SubjectId::new("kalshi.ticker", "KXPRIMARY-B");
    let raw1 = b"Primary candidate A terms.".to_vec();
    let raw2 = b"Primary candidate B terms.".to_vec();
    let b1 = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "KXPRIMARY-A", "v1"),
        payload_digest: Digest::of(&raw1),
        valid_from: None,
        valid_until: None,
        precedence: 10,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let b2 = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "KXPRIMARY-B", "v1"),
        payload_digest: Digest::of(&raw2),
        valid_from: None,
        valid_until: None,
        precedence: 10,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    engine
        .admit_source(&mut state, b1.clone(), raw1, vec![unit_vec(spec.d_sem, 11)])
        .expect("admit 1");
    engine
        .admit_source(&mut state, b2.clone(), raw2, vec![unit_vec(spec.d_sem, 11)])
        .expect("admit 2");
    engine
        .init_subject_from_meaning(&mut state, s1.clone(), &b1.id)
        .expect("init 1");
    engine
        .init_subject_from_meaning(&mut state, s2.clone(), &b2.id)
        .expect("init 2");

    let query = LatentQuery::DualProposal {
        scope_id: "primary-basket".to_owned(),
        subjects: vec![s1.clone(), s2.clone()],
        kind: ProposalKind::AdversarialMixture,
    };
    let reasoner = engine.reasoner();
    let r0 = reasoner.init(&state, &query).expect("init reasoner");
    assert_eq!(r0.hypotheses.len(), spec.max_hypotheses);
    let w0 = r0.hypothesis_weights().expect("weights 0");

    // Feed an exact counterexample (`CheckerVerdict::Refuted`) -> test-time CEGIS shifts weight
    // AWAY from the refuted leading hypothesis!
    let refuted = CheckerVerdict::Refuted {
        witness_id: "all_no_unlisted_candidate".to_owned(),
        violated_claim: "sum(payouts) >= 1".to_owned(),
        witness_payout_vector: vec![ExactRat::ZERO, ExactRat::ZERO],
        witness_digest: Digest::of(b"witness-all-no"),
    };
    let r1 = reasoner
        .step(&state, &query, r0, Some(&refuted), 50)
        .expect("step CEGIS");
    let w1 = r1.hypothesis_weights().expect("weights 1");
    assert!(
        w1[0] < w0[0],
        "CEGIS refutation MUST down-weight the refuted leading hypothesis ({} < {})!",
        w1[0],
        w0[0]
    );
    assert_eq!(
        r1.hypotheses[0].refuted_witnesses,
        vec!["all_no_unlisted_candidate"]
    );

    // Verify `halt_sound`: once elapsed latency grows large, decay >= voi => should_continue == false!
    let mut r_late = r1.clone();
    r_late.elapsed_latency_ms = 60_000;
    let voi_late = reasoner.marginal_voi(&state, &query, &r_late).expect("voi");
    let decay_late = reasoner.decay_cost(&state, &query, &r_late).expect("decay");
    assert!(voi_late <= decay_late);
    assert!(
        !reasoner
            .should_continue(&state, &query, &r_late)
            .expect("halt"),
        "halts_when_voi_le_decay MUST halt when marginalVoI <= decayCost!"
    );

    // Extract ALL FOUR ProposalKinds!
    for kind in [
        ProposalKind::PrimalAndDual,
        ProposalKind::AdversarialMixture,
        ProposalKind::FundingInvariant,
        ProposalKind::Custom("cross_venue_margin_bridge".to_owned()),
    ] {
        let prop = reasoner
            .extract_proposal(&state, &query, &r1, kind.clone())
            .expect("proposal");
        assert_eq!(prop.kind, kind);
        if prop.kind == ProposalKind::AdversarialMixture {
            let mut sum = ExactRat::ZERO;
            for w in &prop.weights {
                sum = sum.checked_add(*w).expect("add");
            }
            assert_eq!(
                sum,
                ExactRat::ONE,
                "AdversarialMixture weights must sum to 1"
            );
        }
    }

    // Action- & exogenous-conditioned `predict`.
    let pred = engine
        .predict(
            &state,
            &s1,
            &vec![0.1f32; spec.d_act],
            &vec![-0.2f32; spec.d_exog],
            30.0,
        )
        .expect("predict");
    assert_eq!(pred.mean_latent.len(), spec.d_z);
    assert!(pred.variance.iter().all(|&v| v > 0.0 && v.is_finite()));

    // All three directions of `discover`: NewListing, SourceArrival, JointUniverse!
    let d_new = engine
        .discover(
            &state,
            &DiscoveryTrigger::NewListing {
                listing: s1.clone(),
                governing_source: b1.id.clone(),
                terms: Vec::new(),
            },
        )
        .expect("discover new listing");
    assert!(!d_new.is_empty() && d_new[0].subjects.len() >= 2);

    let d_src = engine
        .discover(&state, &DiscoveryTrigger::SourceArrival { version: b1.id })
        .expect("discover source arrival");
    assert!(!d_src.is_empty() && d_src[0].subjects.len() >= 2);

    let d_joint = engine
        .discover(
            &state,
            &DiscoveryTrigger::JointUniverse {
                focus: vec![s1, s2],
            },
        )
        .expect("discover joint");
    assert!(!d_joint.is_empty());
}

#[test]
fn gate_step_10_two_sided_bisimulation_and_wrong_system_controls() {
    let spec = test_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "zstar-gate10-v1",
        Digest::of(b"eval"),
        InformationTerm::Unrestricted,
        Digest::of(b"train"),
        555,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);

    let mut s_high = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    let mut s_low = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    let subj = SubjectId::new("pmus.slug", "mkt-gate");

    let raw_hi = b"High probability governing terms.".to_vec();
    let raw_lo = b"Low probability governing terms.".to_vec();
    let b_hi = SourceVersionBinding {
        id: WriterScopedSourceId::new("pmus", "mkt-gate", "hi"),
        payload_digest: Digest::of(&raw_hi),
        valid_from: None,
        valid_until: None,
        precedence: 10,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let b_lo = SourceVersionBinding {
        id: WriterScopedSourceId::new("pmus", "mkt-gate", "lo"),
        payload_digest: Digest::of(&raw_lo),
        valid_from: None,
        valid_until: None,
        precedence: 10,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    engine
        .admit_source(
            &mut s_high,
            b_hi.clone(),
            raw_hi,
            vec![unit_vec(spec.d_sem, 1)],
        )
        .expect("hi");
    engine
        .init_subject_from_meaning(&mut s_high, subj.clone(), &b_hi.id)
        .expect("init hi");
    engine
        .admit_source(
            &mut s_low,
            b_lo.clone(),
            raw_lo,
            vec![unit_vec(spec.d_sem, 77)],
        )
        .expect("lo");
    engine
        .init_subject_from_meaning(&mut s_low, subj, &b_lo.id)
        .expect("init lo");

    let thresholds = GateStep10Thresholds {
        scope_name: "gate10.unit".to_owned(),
        tol_equiv: ExactRat::new(1, 10_000).expect("1e-4"),
        tol_faith: ExactRat::new(1, 5).expect("0.2"),
        delta_same: ExactRat::new(1, 1000).expect("1e-3"),
        tol_val: ExactRat::new(1, 10).expect("0.1"),
        margin_val: ExactRat::new(1, 2).expect("0.5"),
        margin_z: ExactRat::new(1, 100).expect("0.01"),
        tol_gauge: ExactRat::ZERO,
    };

    // Healthy system passes ALL 5 equations!
    let ok_report = evaluate_gate_step_10(
        &thresholds,
        &[(&s_high, &s_high)],
        &[ExactRat::new(1, 20).expect("0.05")],
        &[
            BisimulationProbe {
                label: "high".to_owned(),
                state: &s_high,
                continuation_value: ExactRat::from_int(2),
            },
            BisimulationProbe {
                label: "low".to_owned(),
                state: &s_low,
                continuation_value: ExactRat::ZERO,
            },
        ],
        &[GaugePair {
            label: "gauge_equiv_self".to_owned(),
            state_a: &s_high,
            state_b: &s_high,
        }],
        true,
        true,
        true,
        true,
    )
    .expect("gate ok");
    assert!(ok_report.all_passed, "failures: {:?}", ok_report.failures);

    // Wrong-system control 1 (`constant_encoder_fails_consequential_separation`):
    // constant encoder maps distinct continuation values (2 vs 0) to identical state `s_high`!
    let const_fail = evaluate_gate_step_10(
        &thresholds,
        &[(&s_high, &s_high)],
        &[ExactRat::ZERO],
        &[
            BisimulationProbe {
                label: "const_hi".to_owned(),
                state: &s_high,
                continuation_value: ExactRat::from_int(2),
            },
            BisimulationProbe {
                label: "const_lo".to_owned(),
                state: &s_high,
                continuation_value: ExactRat::ZERO,
            },
        ],
        &[],
        true,
        true,
        true,
        true,
    )
    .expect("const fail");
    assert!(!const_fail.all_passed);
    assert!(!const_fail.eq3_consequential_separation_passed);

    // Wrong-system control 2 (`raw_tape_copy_fails_gauge_collapse`):
    // gauge-equivalent histories with non-zero distZ > tol_gauge(0) MUST fail!
    let raw_copy_fail = evaluate_gate_step_10(
        &thresholds,
        &[],
        &[ExactRat::ZERO],
        &[],
        &[GaugePair {
            label: "raw_tape_copy_gauge_leak".to_owned(),
            state_a: &s_high,
            state_b: &s_low,
        }],
        true,
        true,
        true,
        true,
    )
    .expect("raw copy fail");
    assert!(!raw_copy_fail.all_passed);
    assert!(!raw_copy_fail.eq3_gauge_collapse_passed);

    // Wrong-system control 3 (`sierra-4170bd1` §5): vacuous empty GateStep10 MUST fail!
    let vacuous_fail =
        evaluate_gate_step_10(&thresholds, &[], &[], &[], &[], true, true, true, true)
            .expect("vacuous fail");
    assert!(!vacuous_fail.all_passed);
    assert!(!vacuous_fail.eq1_passed);
    assert!(!vacuous_fail.eq2_passed);
    assert!(!vacuous_fail.eq3_consequential_separation_passed);
    assert!(!vacuous_fail.eq3_gauge_collapse_passed);

    // Control 4 (`sierra-4170bd1` §5): `state_distance` MUST be > 0 when only `uncertainty_var` OR
    // `last_price_hint` differs (both directly influence `read`!), AND cross-scope KL cert is refused!
    let mut s_var_shift = s_high.clone();
    if let Some(st) = s_var_shift.streams.subjects.values_mut().next() {
        st.uncertainty_var[0] += 0.5;
    }
    let dist_var = s_high.state_distance(&s_var_shift).expect("var distance");
    assert!(
        dist_var > ExactRat::ZERO,
        "uncertainty_var shift must produce positive state_distance"
    );

    let mut s_px_shift = s_high.clone();
    if let Some(st) = s_px_shift.streams.subjects.values_mut().next() {
        st.last_price_hint = Some(0.75);
    }
    let dist_px = s_high.state_distance(&s_px_shift).expect("price distance");
    assert!(
        dist_px > ExactRat::ZERO,
        "last_price_hint shift must produce positive state_distance"
    );

    // Control 4b: PrimarySourceContext::from_benchmark_and_flow exact Asian-window formula check!
    let live_ctx = latent::engine::PrimarySourceContext::from_benchmark_and_flow(
        Some(latent::engine::StrikeGeometry::GreaterOrEqual { strike: 50_000.0 }),
        Some(50_100.0),
        Some(50_050.0),
        Some(8.0),
        Some(30.0),
        0.25,
        0.10,
        0.05,
        true,
    );
    assert!(live_ctx.asian_60s_window_active);
    assert!(live_ctx.z_moneyness.expect("z_moneyness") > 0.0);
    assert!((live_ctx.spot_moneyness_pct.expect("spot_m") - 0.2).abs() < 1e-4);
    assert!((live_ctx.avg60s_moneyness_pct.expect("avg_m") - 0.1).abs() < 1e-4);

    // Control 5 (`sierra-4170bd1` §3): mismatched exact_override family & point-only credal enclosure refused!
    let credal_q = LatentQuery::CredalDistribution {
        scope_id: "sierra.ctrl".to_owned(),
        subject: SubjectId::new("kalshi", "TEST"),
        kl_certificate: None,
    };
    assert!(engine
        .read(
            &s_high,
            &credal_q,
            Some(LatentAnswer::Scalar(AnswerValue::Boolean(true))),
            &AnswerEnclosure::UnboundedOpen,
        )
        .is_err());
    let learned_r = engine
        .read(&s_high, &credal_q, None, &AnswerEnclosure::UnboundedOpen)
        .expect("learned credal");
    if let LatentAnswer::CredalProbability { point_p_yes, .. } = learned_r.raw_learned {
        let point_only_enc = AnswerEnclosure::RationalInterval {
            lo: point_p_yes,
            hi: point_p_yes,
        };
        let point_check = engine
            .read(&s_high, &credal_q, None, &point_only_enc)
            .expect("point check");
        assert!(
            matches!(
                point_check.governed,
                GovernedAnswer::RejectedOutsideEnclosure { .. }
            ),
            "wide credal interval [outer_lo, outer_hi] MUST NOT pass point-only enclosure!"
        );
    }

    // Control 6 (`sierra-4170bd1` §2): BoundSemanticBlocks refuses tampered semantic blocks on fixed source bytes!
    let src_bytes = b"Resolves to 60s arithmetic average of CF Benchmarks BRTI.".to_vec();
    let src_dig = Digest::of(&src_bytes);
    let enc_dig = Digest::of(b"bge-small-en-v1.5-onnx-sha256");
    let mut bound =
        latent::engine::BoundSemanticBlocks::bind(enc_dig, src_dig, vec![vec![0.1f32; spec.d_sem]])
            .expect("bind");
    bound.blocks[0][0] += 0.25; // Tamper semantic block without changing source bytes or digest!
    let mut st_ctrl = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty ctrl");
    let ctrl_binding = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "CTRL-BOUND", "v1"),
        payload_digest: src_dig,
        valid_from: None,
        valid_until: None,
        precedence: 1,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    assert!(matches!(
        engine.admit_source_bound(&mut st_ctrl, ctrl_binding, src_bytes, bound),
        Err(LatentError::DigestMismatch { .. })
    ));
}

#[test]
fn verify_exported_mlx_bundle_parity_if_present() {
    let manifest_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../model/artifacts/first_real_bundle/manifest.json");
    let weights_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../model/artifacts/first_real_bundle/weights.bin");
    let parity_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../model/artifacts/first_real_bundle/parity_probe.json");

    if !manifest_path.exists() || !weights_path.exists() {
        return;
    }

    let manifest_bytes = std::fs::read(&manifest_path).expect("read manifest");
    let weights_bytes = std::fs::read(&weights_path).expect("read weights");
    let bundle = WeightBundle::load_and_verify(&manifest_bytes, &weights_bytes)
        .expect("exported MLX bundle must verify cryptographically");
    let engine = LatentEngine::for_off_path_evaluation(bundle.clone());

    if parity_path.exists() {
        let probe_bytes = std::fs::read(&parity_path).expect("read parity probe");
        let parsed = codec::json::parse_value(&probe_bytes).expect("parse parity probe");
        if let codec::json::JsonValue::Object(obj) = parsed {
            if let (
                Some(codec::json::JsonValue::Array(block_arr)),
                Some(codec::json::JsonValue::Array(exp_z_arr)),
                Some(codec::json::JsonValue::Number(exp_p_num)),
            ) = (
                obj.get("semantic_block"),
                obj.get("expected_src_vec_z"),
                obj.get("expected_init_p_yes"),
            ) {
                let block: Vec<f32> = block_arr
                    .iter()
                    .map(|v| match v {
                        codec::json::JsonValue::Number(n) => {
                            n.raw_token().parse::<f32>().expect("f32")
                        }
                        codec::json::JsonValue::Null
                        | codec::json::JsonValue::Bool(_)
                        | codec::json::JsonValue::String(_)
                        | codec::json::JsonValue::Array(_)
                        | codec::json::JsonValue::Object(_) => panic!("expected f32"),
                    })
                    .collect();
                let exp_z: Vec<f32> = exp_z_arr
                    .iter()
                    .map(|v| match v {
                        codec::json::JsonValue::Number(n) => {
                            n.raw_token().parse::<f32>().expect("f32")
                        }
                        codec::json::JsonValue::Null
                        | codec::json::JsonValue::Bool(_)
                        | codec::json::JsonValue::String(_)
                        | codec::json::JsonValue::Array(_)
                        | codec::json::JsonValue::Object(_) => panic!("expected f32"),
                    })
                    .collect();
                let exp_p: f32 = exp_p_num.raw_token().parse().expect("exp_p");

                let got_z = engine
                    .encode_source_blocks(std::slice::from_ref(&block))
                    .expect("encode block");
                assert_eq!(got_z.len(), exp_z.len());
                let max_diff = got_z
                    .iter()
                    .zip(exp_z.iter())
                    .map(|(a, b)| (a - b).abs())
                    .fold(0.0f32, f32::max);
                assert!(
                    max_diff < 1e-4,
                    "Rust vs MLX SourceBlockEncoder max abs diff {max_diff} >= 1e-4!"
                );

                // Verify minute-one init + probability readout matches MLX to < 1e-4!
                let mut st = LatentState::empty(bundle.spec(), bundle.information_term().clone())
                    .expect("empty");
                let dummy = b"parity-probe-source".to_vec();
                let binding = SourceVersionBinding {
                    id: WriterScopedSourceId::new("parity", "probe", "v1"),
                    payload_digest: Digest::of(&dummy),
                    valid_from: None,
                    valid_until: None,
                    precedence: 1,
                    status: SourceStatus::Active,
                    extraction_ref: None,
                    licensed_dependencies: Vec::new(),
                };
                engine
                    .admit_source(&mut st, binding.clone(), dummy, vec![block])
                    .expect("admit");
                let subj = SubjectId::new("parity", "probe");
                engine
                    .init_subject_from_meaning(&mut st, subj.clone(), &binding.id)
                    .expect("init");
                let r = engine
                    .read(
                        &st,
                        &LatentQuery::CredalDistribution {
                            scope_id: "parity".to_owned(),
                            subject: subj,
                            kl_certificate: None,
                        },
                        None,
                        &AnswerEnclosure::UnboundedOpen,
                    )
                    .expect("read");
                if let LatentAnswer::CredalProbability { point_p_yes, .. } = r.raw_learned {
                    let got_p = latent::math::exact_rat_to_f32(point_p_yes).expect("f32");
                    assert!(
                        (got_p - exp_p).abs() < 1e-4,
                        "Rust vs MLX minute-one p_yes mismatch: got={got_p} vs mlx={exp_p}"
                    );
                }

                // Helper emitting sealed `PermittedAssertion`s strictly through `dataset::fold::Fold`!
                let emit_via_fold = |trades: &[(&str, ExactRat, ExactRat, Option<dataset::clock::Instant>)]|
                 -> Vec<dataset::evaluator::PermittedAssertion> {
                    struct ParityEval<'a>(&'a [(&'a str, ExactRat, ExactRat, Option<dataset::clock::Instant>)]);
                    impl RawRecordEvaluator for ParityEval<'_> {
                        fn version_digest(&self) -> Digest {
                            Digest::of(b"parity-fold-eval-v1")
                        }
                        fn evaluate_record(
                            &self,
                            record: &Record,
                            _run: Option<&Run>,
                            _stream: Option<&Opened>,
                            next_cut: Cut,
                        ) -> Result<Vec<EstablishedAssertion>, dataset::DatasetError> {
                            let What::Received { frame, .. } = &record.what else {
                                return Ok(Vec::new());
                            };
                            let idx: usize = std::str::from_utf8(&frame.bytes)
                                .expect("utf8 idx")
                                .parse()
                                .expect("usize idx");
                            let (row_id, price, size, ref inst) = self.0[idx];
                            Ok(vec![EstablishedAssertion {
                                record_seq: record.seq,
                                available_at: next_cut.next,
                                row_id: row_id.to_owned(),
                                content: AssertionContent::TradePrint {
                                    price,
                                    size,
                                    aggressor_side: Some("buy".to_owned()),
                                },
                                occurrence_id: None,
                                revision_key: None,
                                permitted_source_instant: inst.clone(),
                                authority: "kalshi".to_owned(),
                                target_mechanism_writer: "kalshi".to_owned(),
                                stratum: ProvenanceStratum::RecordObs,
                                lineage: vec!["kalshi:ws/v2:trade".to_owned()],
                                subject: SubjectId::new("parity", "probe"),
                                arrival: None,
                                releases_condition: None,
                            }])
                        }
                    }
                    let ev = ParityEval(trades);
                    let mut f = Fold::unrestricted(&ev, &NoopAssessor, &NoopPosingRule);
                    let mut recs = vec![
                        Record {
                            seq: Seq(0),
                            at: stamp(1_796_600_000, 1_000),
                            what: What::Began(Run {
                                process: 7,
                                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                                identity: Identity::AtReceipt {
                                    host: "desk-host".to_owned(),
                                    boot: "boot-1".to_owned(),
                                    binary: Digest::of(b"parity-test"),
                                },
                            }),
                        },
                        Record {
                            seq: Seq(1),
                            at: stamp(1_796_600_001, 2_000),
                            what: What::Opened(Opened {
                                run: RunId(Seq(0)),
                                origin: "kalshi".to_owned(),
                                channel: "ws/v2:trade".to_owned(),
                                carried: Carried::Unstated,
                            }),
                        },
                    ];
                    for (i, _) in trades.iter().enumerate() {
                        let seq_n = u64::try_from(i + 2).expect("seq");
                        recs.push(Record {
                            seq: Seq(seq_n),
                            at: stamp(1_796_600_002 + seq_n, (seq_n + 1) * 1_000),
                            what: What::Received {
                                stream: StreamId(Seq(1)),
                                frame: Frame {
                                    kind: tape::import::TEXT,
                                    bytes: i.to_string().into_bytes(),
                                },
                            },
                        });
                    }
                    for r in &recs {
                        f.step_record(r).expect("parity fold step");
                    }
                    f.permitted_view().entries().to_vec()
                };

                // Also verify continuous-time SSM `step_assertion` parity against MLX if present!
                if let Some(codec::json::JsonValue::Number(exp_step_num)) =
                    obj.get("expected_stepped_p_yes")
                {
                    let exp_step_p: f32 = exp_step_num.raw_token().parse().expect("exp_step_p");
                    let perm_entries = emit_via_fold(&[(
                        "kalshi.trade.v1",
                        ExactRat::new(65, 100).expect("0.65"),
                        ExactRat::from_int(25),
                        None,
                    )]);
                    let empty_cov = PermittedCoverageSummary {
                        streams: Vec::new(),
                    };
                    engine
                        .step_assertion(&mut st, &perm_entries[0], &empty_cov, &[])
                        .expect("step parity assertion");
                    let r2 = engine
                        .read(
                            &st,
                            &LatentQuery::CredalDistribution {
                                scope_id: "parity".to_owned(),
                                subject: SubjectId::new("parity", "probe"),
                                kl_certificate: None,
                            },
                            None,
                            &AnswerEnclosure::UnboundedOpen,
                        )
                        .expect("read after step");
                    if let LatentAnswer::CredalProbability { point_p_yes, .. } = r2.raw_learned {
                        let got_step_p = latent::math::exact_rat_to_f32(point_p_yes).expect("f32");
                        assert!(
                            (got_step_p - exp_step_p).abs() < 1e-4,
                            "Rust vs MLX stepped SSM p_yes mismatch: got={got_step_p} vs mlx={exp_step_p}"
                        );
                    }
                }

                // Also verify full 32-channel `step_assertion_with_context` with real CFB
                // moneyness, elapsed `dt = 15s`, and market-anchored log-odds fusion!
                if let Some(codec::json::JsonValue::Number(exp_ctx_num)) =
                    obj.get("expected_context_step_p_yes")
                {
                    let exp_ctx_p: f32 = exp_ctx_num.raw_token().parse().expect("exp_ctx_p");
                    let t0 = dataset::clock::Instant {
                        domain: dataset::clock::ClockDomain::HostWallUtc {
                            host: "parity".to_owned(),
                        },
                        value_ns: 1_796_600_000_000_000_000,
                        precision: dataset::clock::TimePrecision::Nanoseconds,
                    };
                    let t1 = dataset::clock::Instant {
                        domain: dataset::clock::ClockDomain::HostWallUtc {
                            host: "parity".to_owned(),
                        },
                        value_ns: 1_796_600_015_000_000_000, // +15.0 seconds elapsed!
                        precision: dataset::clock::TimePrecision::Nanoseconds,
                    };
                    let ctx = latent::engine::PrimarySourceContext {
                        remaining_secs: Some(45.0),
                        avg60s_moneyness_pct: Some(0.18),
                        spot_moneyness_pct: Some(0.24),
                        spot_minus_avg60s_scaled: Some(0.30),
                        z_moneyness: Some(1.75),
                        realized_vol_bps: Some(8.5),
                        asian_60s_window_active: true,
                        flow_imbalance_30s: 0.42,
                        price_momentum_30s: 0.35,
                        pmus_cross_venue_flow: 0.12,
                        has_verbatim_rule: true,
                    };
                    let ctx_entries = emit_via_fold(&[
                        (
                            "kalshi.trade.ctx0",
                            ExactRat::new(62, 100).expect("0.62"),
                            ExactRat::from_int(10),
                            Some(t0),
                        ),
                        (
                            "kalshi.trade.ctx1",
                            ExactRat::new(68, 100).expect("0.68"),
                            ExactRat::from_int(35),
                            Some(t1),
                        ),
                    ]);
                    let empty_cov = PermittedCoverageSummary {
                        streams: Vec::new(),
                    };
                    engine
                        .step_assertion_with_context(
                            &mut st,
                            &ctx_entries[0],
                            &empty_cov,
                            &[],
                            Some(&ctx),
                        )
                        .expect("step ctx0");
                    engine
                        .step_assertion_with_context(
                            &mut st,
                            &ctx_entries[1],
                            &empty_cov,
                            &[],
                            Some(&ctx),
                        )
                        .expect("step ctx1");
                    let r3 = engine
                        .read(
                            &st,
                            &LatentQuery::CredalDistribution {
                                scope_id: "parity-ctx".to_owned(),
                                subject: SubjectId::new("parity", "probe"),
                                kl_certificate: None,
                            },
                            None,
                            &AnswerEnclosure::UnboundedOpen,
                        )
                        .expect("read after ctx step");
                    if let LatentAnswer::CredalProbability { point_p_yes, .. } = r3.raw_learned {
                        let got_ctx_p = latent::math::exact_rat_to_f32(point_p_yes).expect("f32");
                        assert!(
                            (got_ctx_p - exp_ctx_p).abs() < 1e-4,
                            "Rust vs MLX 32-ch PrimarySourceContext+dt=15s p_yes mismatch: got={got_ctx_p} vs mlx={exp_ctx_p}"
                        );
                    }
                }
            }
        }
    }
}
