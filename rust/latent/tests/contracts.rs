//! Comprehensive contract & wrong-system test suite realizing ALL 6 pillars of
//! `lean/SemArb/Realization/Latent.lean` (605 lines).

use std::path::Path;

use dataset::clock::{ClockBridge, ClockDomain, Instant, TimePrecision};
use dataset::evaluator::{
    AssertionContent, BookSide, EstablishedAssertion, EvaluatedPermittedQuery,
    PermittedAssertionView, PermittedCoverageSummary, PosingProposal, PosingRule,
    ProvenanceStratum, RawRecordEvaluator, RestrictedAssessor, TradeSide,
};
use dataset::fold::Fold;
use dataset::objects::{
    AnswerSupport, AnswerType, AnswerValue, Assessment, Censoring, Dataset, Finality, OccurrenceId,
    Posing, PosingId, Query, QueryId, SubjectId, ValidTimeTarget, VersionRule,
};
use dataset::permission::{InformationTerm, RecordClearance};
use dataset::rat::ExactRat;
use dataset::scoring::LikelihoodKlBallCertificate;
use latent::bundle::{
    ArchSpec, AuthorizedActivation, ScopedCalibrationSummary, WeightBundle, WeightBundleManifest,
};
use latent::engine::{BoundSemanticBlocks, LatentEngine, SemanticBlockExtractor, TimelineEvent};
use latent::gate::{
    verify_gate_step_10_on_engine, EngineGateScenario, GateStep10Thresholds, GaugeTimelinePair,
};
use latent::math::usize_to_f32;
use latent::query::{
    CheckedAnswerEnclosure, CheckedExactAnswer, CheckerVerdict, DeskMove, DiscoveryTrigger,
    GovernedAnswer, LatentAnswer, LatentQuery, ProposalKind, SemanticLabelCandidate,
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
        d_act: 16,
        d_exog: 16,
        num_heads: 4,
        num_inducing: 4,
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

struct DeterministicTestExtractor(usize);

impl SemanticBlockExtractor for DeterministicTestExtractor {
    fn encoder_digest(&self) -> Digest {
        Digest::of(b"semarb-deterministic-test-extractor-v1")
    }
    fn extract_blocks(&self, raw_bytes: &[u8]) -> Result<Vec<Vec<f32>>, LatentError> {
        let d = Digest::of(raw_bytes);
        let s1 = usize::from(d.0[0]) + 1;
        let s2 = usize::from(d.0[1]) + 3;
        Ok(vec![unit_vec(self.0, s1), unit_vec(self.0, s2)])
    }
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
                aggressor_side: Some(TradeSide::Buy),
            },
            "BOOK" => AssertionContent::OrderBookLevel {
                side: BookSide::Bid,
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

    // LCF-sealed cut-authenticated activation (`sierra-centre-a399a10.md` §2):
    // 1. A `What::Began`-only prefix MUST BE REFUSED (never counts as authorization!);
    // 2. Requires an actual constitutive `RecordedAuthorization` folded on `Dataset` matching
    //    `bundle.bundle_digest()` at `recorded_authorization_seq < activated_at_cut.next`!
    struct AuthEval {
        bundle_digest: Digest,
    }
    impl RawRecordEvaluator for AuthEval {
        fn version_digest(&self) -> Digest {
            Digest::of(b"auth-eval-v1")
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            next_cut: Cut,
        ) -> Result<Vec<EstablishedAssertion>, dataset::DatasetError> {
            match &record.what {
                What::Stated { channel, bytes, .. } if channel == "desk/weight_auth" => {
                    Ok(vec![EstablishedAssertion {
                        record_seq: record.seq,
                        available_at: next_cut.next,
                        row_id: "desk.weight_activation_auth.v1".to_owned(),
                        content: AssertionContent::WeightActivationAuthorization {
                            bundle_digest: self.bundle_digest,
                            authorized_scope: String::from_utf8_lossy(bytes).into_owned(),
                            authorization_digest: Digest::of(bytes),
                        },
                        occurrence_id: None,
                        revision_key: None,
                        permitted_source_instant: None,
                        authority: "desk.governance".to_owned(),
                        target_mechanism_writer: "desk.governance".to_owned(),
                        stratum: ProvenanceStratum::CorpusDecl,
                        lineage: vec!["desk.governance".to_owned()],
                        subject: SubjectId::new("model", "zstar-test-v1"),
                        arrival: None,
                        releases_condition: None,
                    }])
                }
                What::Began(_)
                | What::Stopped { .. }
                | What::Opened(_)
                | What::Sent { .. }
                | What::Received { .. }
                | What::Ended { .. }
                | What::Stated { .. } => Ok(Vec::new()),
            }
        }
    }
    let auth_eval = AuthEval {
        bundle_digest: base.bundle_digest(),
    };
    let mut auth_fold = Fold::unrestricted(&auth_eval, &NoopAssessor, &NoopPosingRule);
    let rec_began = Record {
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
    auth_fold.step_record(&rec_began).expect("began");
    let cut_after_began = auth_fold.cut();
    // `What::Began` alone at seq 0 MUST BE REFUSED as authorization!
    assert!(matches!(
        AuthorizedActivation::verify_on(&base, Seq(0), cut_after_began, auth_fold.dataset()),
        Err(LatentError::UnauthorizedActivation { .. })
    ));
    assert!(matches!(
        AuthorizedActivation::verify_on(&base, Seq(0), Cut::empty(), auth_fold.dataset()),
        Err(LatentError::UnauthorizedActivation { .. })
    ));

    // Fold a constitutive `WeightActivationAuthorization` at seq 1 -> cut 2:
    let rec_auth = Record {
        seq: Seq(1),
        at: stamp(1_796_600_005, 2_000),
        what: What::Stated {
            run: RunId(Seq(0)),
            channel: "desk/weight_auth".to_owned(),
            bytes: b"all_markets.shadow_and_live".to_vec(),
        },
    };
    auth_fold.step_record(&rec_auth).expect("constitutive auth");
    let valid_cut = auth_fold.cut();
    let act = AuthorizedActivation::verify_on(&base, Seq(1), valid_cut, auth_fold.dataset())
        .expect("verified activation from constitutive RecordedAuthorization");
    assert_eq!(act.recorded_authorization_seq(), Seq(1));
    assert_eq!(act.activated_at_cut(), valid_cut);
    assert_eq!(act.authorized_scope(), "all_markets.shadow_and_live");
    assert_eq!(
        act.authorization_digest(),
        Digest::of(b"all_markets.shadow_and_live")
    );
    let engine = LatentEngine::authorized(base.clone(), act).expect("authorized engine");
    assert_eq!(engine.bundle().bundle_digest(), base.bundle_digest());

    // Wrong bundle digest MUST be refused even with valid seq 1!
    let other_bundle = WeightBundle::deterministic_init(
        spec,
        "zstar-other-v1",
        eval_digest,
        rule_5_3_term(),
        train_digest,
        99,
    )
    .expect("other bundle");
    assert!(matches!(
        AuthorizedActivation::verify_on(&other_bundle, Seq(1), valid_cut, auth_fold.dataset()),
        Err(LatentError::UnauthorizedActivation { .. })
    ));

    // Unissued seq == valid_cut.next MUST be refused!
    assert!(matches!(
        AuthorizedActivation::verify_on(&base, valid_cut.next, valid_cut, auth_fold.dataset()),
        Err(LatentError::UnauthorizedActivation { .. })
    ));

    let forged_cut = Cut {
        next: valid_cut.next,
        digest: Digest::of(b"forged-cut-digest"),
    };
    assert!(matches!(
        AuthorizedActivation::verify_on(&base, Seq(1), forged_cut, auth_fold.dataset()),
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

    let extractor = DeterministicTestExtractor(spec.d_sem);
    let blk1 =
        BoundSemanticBlocks::extract_deterministic(&extractor, &shared_rule).expect("bound 1");
    let blk2 =
        BoundSemanticBlocks::extract_deterministic(&extractor, &shared_rule).expect("bound 2");
    let blk3 =
        BoundSemanticBlocks::extract_deterministic(&extractor, &other_rule).expect("bound 3");

    // Admit in order [b1, b2, b3] vs reversed [b3, b2, b1] -> BIT-IDENTICAL corpus_digest!
    let mut s_fwd = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    engine
        .admit_source_bound(&mut s_fwd, b1.clone(), shared_rule.clone(), blk1.clone())
        .expect("b1");
    engine
        .admit_source_bound(&mut s_fwd, b2.clone(), shared_rule.clone(), blk2.clone())
        .expect("b2");
    engine
        .admit_source_bound(&mut s_fwd, b3.clone(), other_rule.clone(), blk3.clone())
        .expect("b3");

    let mut s_rev = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    engine
        .admit_source_bound(&mut s_rev, b3.clone(), other_rule.clone(), blk3)
        .expect("b3");
    engine
        .admit_source_bound(&mut s_rev, b2.clone(), shared_rule.clone(), blk2)
        .expect("b2");
    engine
        .admit_source_bound(&mut s_rev, b1.clone(), shared_rule.clone(), blk1)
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
        )
        .expect("assimilate a");
    let z_b = engine
        .assimilate(
            &fold_b.permitted_view(),
            &fold_b.permitted_coverage_summary(),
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
        trajectory_certificate: None,
    };
    let enc_a = CheckedAnswerEnclosure::unbounded_open(z_a.permitted_step, z_a.projection_digest);
    let enc_b = CheckedAnswerEnclosure::unbounded_open(z_b.permitted_step, z_b.projection_digest);
    let r_a = engine.read(&z_a, &q, None, &enc_a).expect("read a");
    let r_b = engine.read(&z_b, &q, None, &enc_b).expect("read b");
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

    // Eq. 1 exact equivariance via streaming `step_view_delta`:
    let mut fold_prefix = Fold::restricted(
        &MiniRawEval,
        &NoopAssessor,
        &NoopPosingRule,
        term.clone(),
        classify,
    )
    .expect("fold prefix");
    for r in &tape_a[..tape_a.len() - 1] {
        fold_prefix.step_record(r).expect("step prefix");
    }
    let mut z_stepped = engine
        .assimilate(
            &fold_prefix.permitted_view(),
            &fold_prefix.permitted_coverage_summary(),
            &[],
        )
        .expect("assimilate prefix");
    let last_batch = fold_prefix
        .step_record_transition(tape_a.last().expect("last"))
        .expect("last transition");
    engine
        .step_view_delta(&mut z_stepped, &last_batch)
        .expect("step_view_delta");
    assert_eq!(
        z_stepped.state_distance(&z_a).expect("eq1 dist"),
        ExactRat::ZERO,
        "Eq. 1 exact equivariance violated: step_view_delta(assimilate(pv), batch) != assimilate(pv + r)!"
    );

    // Sierra a399a10 §4 clock-bridge invariance & temporal behavioral distance controls:
    // 1. Shifted clock (+100s on another ClockDomain) + exact bridge -> `distZ(bridges) == 0`!
    // 2. Same clock at t=0 vs t=100s -> `state_distance > 0`!
    struct ShiftedClockEval {
        origin_name: &'static str,
        shift_s: u64,
    }
    impl RawRecordEvaluator for ShiftedClockEval {
        fn version_digest(&self) -> Digest {
            Digest::of(self.origin_name.as_bytes())
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            cut_after: Cut,
        ) -> Result<Vec<EstablishedAssertion>, dataset::DatasetError> {
            let What::Received { frame, .. } = &record.what else {
                return Ok(Vec::new());
            };
            let bp: i128 = std::str::from_utf8(&frame.bytes)
                .expect("utf8")
                .parse()
                .expect("bp");
            Ok(vec![EstablishedAssertion {
                record_seq: record.seq,
                available_at: cut_after.next,
                row_id: "clock.trade.v1".to_owned(),
                content: AssertionContent::TradePrint {
                    price: ExactRat::new(bp, 10_000)?,
                    size: ExactRat::from_int(10),
                    aggressor_side: Some(TradeSide::Buy),
                },
                occurrence_id: None,
                revision_key: None,
                permitted_source_instant: Some(Instant {
                    domain: ClockDomain::OriginClock {
                        origin: self.origin_name.to_owned(),
                        clock_name: "utc".to_owned(),
                    },
                    value_ns: i128::from(record.at.wall_ns)
                        + i128::from(self.shift_s) * 1_000_000_000,
                    precision: TimePrecision::Nanoseconds,
                }),
                authority: "kalshi".to_owned(),
                target_mechanism_writer: "kalshi".to_owned(),
                stratum: ProvenanceStratum::RecordObs,
                lineage: vec!["kalshi:ws/v2:trade".to_owned()],
                subject: SubjectId::new("kalshi", "CLK-MKT"),
                arrival: None,
                releases_condition: None,
            }])
        }
    }
    let clock_recs = make_tape_records_no_as(&[(1_796_600_010, "5500"), (1_796_600_025, "6000")]);
    let ev_base = ShiftedClockEval {
        origin_name: "clock_a",
        shift_s: 0,
    };
    let ev_shifted = ShiftedClockEval {
        origin_name: "clock_b",
        shift_s: 100,
    };
    let mut f_base = Fold::restricted(
        &ev_base,
        &NoopAssessor,
        &NoopPosingRule,
        term.clone(),
        |_| RecordClearance::Permitted,
    )
    .expect("f_base");
    let mut f_shift = Fold::restricted(&ev_shifted, &NoopAssessor, &NoopPosingRule, term, |_| {
        RecordClearance::Permitted
    })
    .expect("f_shift");
    for r in &clock_recs {
        f_base.step_record(r).expect("step base");
        f_shift.step_record(r).expect("step shift");
    }
    let exact_bridge = ClockBridge {
        from_domain: ClockDomain::OriginClock {
            origin: "clock_a".to_owned(),
            clock_name: "utc".to_owned(),
        },
        to_domain: ClockDomain::OriginClock {
            origin: "clock_b".to_owned(),
            clock_name: "utc".to_owned(),
        },
        min_offset_ns: 100_000_000_000,
        max_offset_ns: 100_000_000_000,
        evidence_seqs: vec![Seq(1)],
    };
    let z_clk_base = engine
        .assimilate(
            &f_base.permitted_view(),
            &PermittedCoverageSummary {
                streams: Vec::new(),
            },
            std::slice::from_ref(&exact_bridge),
        )
        .expect("z_clk_base");
    let z_clk_shift = engine
        .assimilate(
            &f_shift.permitted_view(),
            &PermittedCoverageSummary {
                streams: Vec::new(),
            },
            std::slice::from_ref(&exact_bridge),
        )
        .expect("z_clk_shift");
    assert_eq!(
        z_clk_base
            .state_distance_with_bridges(&z_clk_shift, std::slice::from_ref(&exact_bridge))
            .expect("bridged clock dist"),
        ExactRat::ZERO,
        "Sierra a399a10 §4: shifted clock + exact bridge MUST have ZERO state shift!"
    );

    // Same-clock prefixes at t=0 vs t=100s with identical vectors MUST have strictly positive state_distance!
    let mut z_t0 = z_clk_base.clone();
    let mut z_t100 = z_clk_base.clone();
    if let Some(st) = z_t100.streams.subjects.values_mut().next() {
        if let Some(ref mut inst) = st.last_instant {
            inst.value_ns += 100_000_000_000;
        }
    }
    assert!(
        z_t0.state_distance(&z_t100).expect("t0 vs t100") > ExactRat::ZERO,
        "Sierra a399a10 §4: distinct last_instant (t=0 vs t=100s) MUST produce state_distance > 0!"
    );
    if let Some(ref mut inst) = z_t0.streams.last_global_instant {
        inst.value_ns += 50_000_000_000;
    }
    assert!(
        z_clk_base.state_distance(&z_t0).expect("global inst dist") > ExactRat::ZERO,
        "distinct last_global_instant MUST produce state_distance > 0!"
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
    let extractor = DeterministicTestExtractor(spec.d_sem);
    let bound_b1 =
        BoundSemanticBlocks::extract_deterministic(&extractor, &src_bytes).expect("bound b1");
    engine
        .admit_source_bound(&mut state, b1.clone(), src_bytes, bound_b1)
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
        kl_certificate: Some(kl_cert.clone()),
        trajectory_certificate: None,
    };
    let open_enc =
        CheckedAnswerEnclosure::unbounded_open(state.permitted_step, state.projection_digest);
    let r_credal = engine
        .read(&state, &q_credal, None, &open_enc)
        .expect("credal read");
    match &r_credal.raw_learned {
        LatentAnswer::CredalProbability {
            point_p_yes,
            outer_lo,
            outer_hi,
            kl_enclosure,
        } => {
            assert!(outer_lo <= point_p_yes && point_p_yes <= outer_hi);
            let enc = kl_enclosure.as_ref().expect("kl enclosure present");
            // Sierra a399a10 §3: empirical KL enclosure MUST anchor at `cert.empirical_yes_rate()`,
            // NEVER silently re-centered at arbitrary network output `point_p_yes`!
            assert_eq!(enc.empirical_p, kl_cert.empirical_yes_rate());
        }
        other @ (LatentAnswer::Scalar(_)
        | LatentAnswer::CashCorrespondence(_)
        | LatentAnswer::Continuation { .. }
        | LatentAnswer::MoveValue(_)
        | LatentAnswer::JointScopeAssessment { .. }
        | LatentAnswer::Proposal(_)) => panic!("unexpected answer variant: {other:?}"),
    }

    // 2. Checked-enclosure precedence with LCF-sealed `CheckedExactAnswer` & `CheckedAnswerEnclosure`
    //    derived STRICTLY from authenticated `Dataset` assessments (ZERO forgeable CheckerVerdict bypass!):
    let q_scalar = LatentQuery::ScalarLeaf {
        question_id: "q-settle".to_owned(),
        subject: s1.clone(),
        answer_type: AnswerType::GradedRational {
            unit: "usd".to_owned(),
        },
    };
    let mut ds = Dataset::new(Digest::of(b"ev"), Digest::of(b"pr"), Digest::of(b"proj"));
    let cut1 = ds
        .step_authenticated_cut(
            stamp(1_796_600_000, 10),
            &What::Began(Run {
                process: 1,
                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                identity: Identity::AtReceipt {
                    host: "h".to_owned(),
                    boot: "b".to_owned(),
                    binary: Digest::of(b"bin"),
                },
            }),
        )
        .expect("cut1");
    let cut2 = ds
        .step_authenticated_cut(
            stamp(1_796_600_010, 20),
            &What::Stated {
                run: RunId(Seq(0)),
                channel: "assess".to_owned(),
                bytes: b"1".to_vec(),
            },
        )
        .expect("cut2");
    let cut3 = ds
        .step_authenticated_cut(
            stamp(1_796_600_020, 30),
            &What::Stated {
                run: RunId(Seq(0)),
                channel: "assess".to_owned(),
                bytes: b"2".to_vec(),
            },
        )
        .expect("cut3");
    let posing_1 = Posing {
        id: PosingId(1),
        query: Query {
            id: QueryId(1),
            schema_kind: "q-settle".to_owned(),
            subjects: vec![s1.clone()],
            answer_type: AnswerType::GradedRational {
                unit: "usd".to_owned(),
            },
            target: ValidTimeTarget::Continuation { horizon_ns: None },
        },
        input_cut: cut1,
        version_rule: VersionRule::FixedAtInputCut,
        posing_rule_id: "r1".to_owned(),
        posing_rule_version: "1".to_owned(),
        desk_action: None,
    };
    ds.add_posing(posing_1).expect("add posing 1");
    ds.add_assessment(Assessment {
        posing_id: PosingId(1),
        evaluation_cut: cut2,
        support: AnswerSupport::Established {
            value: AnswerValue::GradedRational {
                value: ExactRat::ONE,
                unit: "usd".to_owned(),
            },
            finality: Finality::Final {
                authority_rule: "kalshi.final".to_owned(),
                finality_evidence: vec![Seq(1)],
            },
        },
        censoring: Censoring::Uncensored,
        coverage_refs: Vec::new(),
        evidence_seqs: vec![Seq(1)],
        arrivals: Vec::new(),
        temporal_order: dataset::clock::TemporalOrder::ExactEqual {
            evidence_seqs: vec![Seq(1)],
        },
        authority_lineage: vec!["kalshi".to_owned()],
    })
    .expect("add established assessment");
    ds.add_assessment(Assessment {
        posing_id: PosingId(1),
        evaluation_cut: cut3,
        support: AnswerSupport::Enclosure {
            lower: Some(ExactRat::from_int(5)),
            upper: Some(ExactRat::from_int(6)),
            compatible_values: None,
            open_premises: Vec::new(),
        },
        censoring: Censoring::Uncensored,
        coverage_refs: Vec::new(),
        evidence_seqs: vec![Seq(2)],
        arrivals: Vec::new(),
        temporal_order: dataset::clock::TemporalOrder::ExactEqual {
            evidence_seqs: vec![Seq(2)],
        },
        authority_lineage: vec!["kalshi".to_owned()],
    })
    .expect("add enclosure assessment");

    let checked_exact_one = CheckedExactAnswer::from_established_assessment(
        &ds,
        PosingId(1),
        cut2,
        &q_scalar,
        state.permitted_step,
        state.projection_digest,
    )
    .expect("checked exact from dataset");
    let tight_enclosure = CheckedAnswerEnclosure::from_dataset_assessment(
        &ds,
        PosingId(1),
        cut2,
        state.permitted_step,
        state.projection_digest,
    )
    .expect("tight checked enclosure from dataset");
    let r_exact = engine
        .read(
            &state,
            &q_scalar,
            Some(checked_exact_one.clone()),
            &tight_enclosure,
        )
        .expect("exact read");
    assert_eq!(
        r_exact.governed,
        GovernedAnswer::Exact(checked_exact_one.answer().clone())
    );
    assert_ne!(
        r_exact.raw_learned,
        LatentAnswer::Scalar(AnswerValue::GradedRational {
            value: ExactRat::ONE,
            unit: "usd".to_owned(),
        }),
        "raw_learned MUST stay untouched for Eq. 2 scoring!"
    );

    //    (b) Stale-cut CheckedAnswerEnclosure MUST be refused!
    let stale_enc =
        CheckedAnswerEnclosure::unbounded_open(state.permitted_step + 1, state.projection_digest);
    assert!(engine.read(&state, &q_scalar, None, &stale_enc).is_err());

    //    (c) On open query, learned answer OUTSIDE dataset-authenticated enclosure MUST be rejected!
    let impossible_enclosure = CheckedAnswerEnclosure::from_dataset_assessment(
        &ds,
        PosingId(1),
        cut3,
        state.permitted_step,
        state.projection_digest,
    )
    .expect("impossible checked enclosure from dataset");
    let r_rej = engine
        .read(&state, &q_scalar, None, &impossible_enclosure)
        .expect("rejected read");
    assert!(matches!(
        r_rej.governed,
        GovernedAnswer::RejectedOutsideEnclosure { .. }
    ));

    //    (d) Open-vocabulary multi-class `LatentQuery::SemanticDistribution` MUST score real
    //        semantic candidate blocks via `read.sem.{wq, wk}` and sum strictly to 1, while
    //        unembedded 3+ label `ScalarLeaf { Distribution }` and `AnswerType::Symbol` MUST be
    //        refused (ZERO SHA-256 bit-flip hash projection and ZERO hardcoded yes/no)!
    let q_unembedded_multi = LatentQuery::ScalarLeaf {
        question_id: "q-unembedded-4".to_owned(),
        subject: s1.clone(),
        answer_type: AnswerType::Distribution {
            labels: vec![
                "ALPHA".to_owned(),
                "BETA".to_owned(),
                "GAMMA".to_owned(),
                "DELTA".to_owned(),
            ],
        },
    };
    assert!(
        engine
            .read(&state, &q_unembedded_multi, None, &open_enc)
            .is_err(),
        "unembedded >=3-label Distribution MUST be refused (directing to SemanticDistribution!)"
    );

    let q_sem_multi = LatentQuery::SemanticDistribution {
        question_id: "q-sem-4".to_owned(),
        subject: s1.clone(),
        candidates: vec![
            SemanticLabelCandidate {
                label: "ALPHA".to_owned(),
                semantic_blocks: vec![unit_vec(16, 101)],
            },
            SemanticLabelCandidate {
                label: "BETA".to_owned(),
                semantic_blocks: vec![unit_vec(16, 202)],
            },
            SemanticLabelCandidate {
                label: "GAMMA".to_owned(),
                semantic_blocks: vec![unit_vec(16, 303)],
            },
            SemanticLabelCandidate {
                label: "DELTA".to_owned(),
                semantic_blocks: vec![unit_vec(16, 404)],
            },
        ],
    };
    let r_multi = engine
        .read(&state, &q_sem_multi, None, &open_enc)
        .expect("4-class semantic distribution");
    if let LatentAnswer::Scalar(AnswerValue::Distribution(entries)) = &r_multi.raw_learned {
        assert_eq!(entries.len(), 4);
        let mut sum = ExactRat::ZERO;
        for (_, p) in entries {
            sum = sum.checked_add(*p).expect("sum");
        }
        assert_eq!(sum, ExactRat::ONE);
        let uniform = ExactRat::new(1, 4).expect("1/4");
        assert!(
            entries.iter().any(|(_, p)| *p != uniform),
            "4-class SemanticDistribution MUST depend on semantic embeddings & latent state!"
        );
    } else {
        panic!("expected Distribution scalar answer");
    }
    let q_sym = LatentQuery::ScalarLeaf {
        question_id: "q-sym".to_owned(),
        subject: s1.clone(),
        answer_type: AnswerType::Symbol {
            vocabulary: "settlement_status".to_owned(),
        },
    };
    assert!(
        engine.read(&state, &q_sym, None, &open_enc).is_err(),
        "AnswerType::Symbol without finite candidate tokens MUST NOT fabricate yes/no!"
    );

    // 3. Graded set-valued CashCompletionCorrespondence + ArbitraryArityScope + all 5 subject-aware DeskMoves.
    let q_cash = LatentQuery::CashCompletion {
        scope_id: "multi-venue-btc".to_owned(),
        subjects: vec![s1.clone(), s2.clone()],
    };
    let r_cash = engine
        .read(&state, &q_cash, None, &open_enc)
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
        .read(&state, &q_joint, None, &open_enc)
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
            subjects: vec![s1.clone()],
            premise: dataset::objects::OpenPremise {
                premise: "missing pmus authoritative settlement".to_owned(),
                job: "fetch /v1/markets/{slug}/settlement".to_owned(),
            },
            estimated_cost_usd: ExactRat::ZERO,
        },
        DeskMove::ReasonStep {
            scope_id: "joint-btc".to_owned(),
            subjects: vec![s1.clone(), s2.clone()],
            step_index: 1,
            latency_decay_usd: ExactRat::new(1, 1000).expect("0.1c"),
        },
        DeskMove::VerifyWithExact {
            scope_id: "joint-btc".to_owned(),
            subjects: vec![s1.clone(), s2.clone()],
            proposal_kind: ProposalKind::AdversarialMixture,
            compute_cost_usd: ExactRat::ZERO,
        },
        DeskMove::TrainOrScaleModel {
            target_model_id: "bison-adapter-v1".to_owned(),
            subjects: vec![s1, s2],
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
    let extractor = DeterministicTestExtractor(spec.d_sem);
    let bound1 = BoundSemanticBlocks::extract_deterministic(&extractor, &raw1).expect("bound 1");
    let bound2 = BoundSemanticBlocks::extract_deterministic(&extractor, &raw2).expect("bound 2");
    engine
        .admit_source_bound(&mut state, b1.clone(), raw1, bound1)
        .expect("admit 1");
    engine
        .admit_source_bound(&mut state, b2.clone(), raw2, bound2)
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

    // Real engine-run Gate Step 10 (`verify_gate_step_10_on_engine` — ZERO `(&s_high, &s_high)`
    // self-pairs and ZERO caller-supplied `true` booleans!):
    struct DetExtractor(usize);
    impl SemanticBlockExtractor for DetExtractor {
        fn encoder_digest(&self) -> Digest {
            Digest::of(b"deterministic-test-extractor-v1")
        }
        fn extract_blocks(&self, raw_bytes: &[u8]) -> Result<Vec<Vec<f32>>, LatentError> {
            let d = Digest::of(raw_bytes);
            let seed = usize::from(d.0[0]) + 1;
            Ok(vec![unit_vec(self.0, seed)])
        }
    }
    let extractor = DetExtractor(spec.d_sem);
    let raw_hi = b"High probability governing terms.".to_vec();
    let raw_lo = b"Low probability governing terms.".to_vec();
    let bound_hi = BoundSemanticBlocks::extract_deterministic(&extractor, &raw_hi).expect("det hi");
    let bound_lo = BoundSemanticBlocks::extract_deterministic(&extractor, &raw_lo).expect("det lo");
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

    // Fold a real 2-event tape through `dataset::Fold` for Eq. 1 & bridged clock-shift Eq. 3c!
    let gate_recs = make_tape_records_no_as(&[
        (1_796_600_010, "BOOK:mkt-gate:5200"),
        (1_796_600_020, "TRADE:mkt-gate:5400"),
    ]);
    let mut gate_fold = Fold::unrestricted(&MiniRawEval, &NoopAssessor, &NoopPosingRule);
    for r in &gate_recs {
        gate_fold.step_record(r).expect("gate fold step");
    }
    let gate_entries = gate_fold.permitted_view().entries().to_vec();

    let subj = SubjectId::new("pmus.slug", "mkt-gate");
    let mut equiv_tl = vec![
        TimelineEvent::SourceAdmission {
            binding: b_hi.clone(),
            raw_bytes: raw_hi.clone(),
            bound_blocks: bound_hi.clone(),
        },
        TimelineEvent::SubjectSourceLink {
            subject: subj.clone(),
            source_id: b_hi.id.clone(),
        },
    ];
    for e in &gate_entries {
        equiv_tl.push(TimelineEvent::Assertion(e.clone()));
    }

    // Read raw learned probability on the assimilated full state so Eq. 2 checks a real engine read!
    let z_ref = engine
        .assimilate_view(
            &InformationTerm::Unrestricted,
            &PermittedCoverageSummary {
                streams: Vec::new(),
            },
            &[],
            &equiv_tl,
            gate_fold.permitted_view().permitted_step(),
            gate_fold.permitted_view().projection_digest(),
        )
        .expect("z_ref");
    let q_faith = LatentQuery::CredalDistribution {
        scope_id: "gate10.faith".to_owned(),
        subject: subj.clone(),
        kl_certificate: None,
        trajectory_certificate: None,
    };
    let z_ref_read = engine
        .read(
            &z_ref,
            &q_faith,
            None,
            &CheckedAnswerEnclosure::unbounded_open(z_ref.permitted_step, z_ref.projection_digest),
        )
        .expect("ref read");
    let ref_p = match z_ref_read.raw_learned {
        LatentAnswer::CredalProbability { point_p_yes, .. } => point_p_yes,
        LatentAnswer::Scalar(_)
        | LatentAnswer::CashCorrespondence(_)
        | LatentAnswer::Continuation { .. }
        | LatentAnswer::MoveValue(_)
        | LatentAnswer::JointScopeAssessment { .. }
        | LatentAnswer::Proposal(_) => panic!("expected credal prob"),
    };

    // Build real shifted-clock gauge pair (+100s on clock_b + exact attested bridge) for Eq. 3c!
    struct GateClockEval {
        origin: &'static str,
        shift_s: u64,
    }
    impl RawRecordEvaluator for GateClockEval {
        fn version_digest(&self) -> Digest {
            Digest::of(self.origin.as_bytes())
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            cut_after: Cut,
        ) -> Result<Vec<EstablishedAssertion>, dataset::DatasetError> {
            let What::Received { frame, .. } = &record.what else {
                return Ok(Vec::new());
            };
            let bp: i128 = std::str::from_utf8(&frame.bytes)
                .expect("utf8")
                .parse()
                .expect("bp");
            Ok(vec![EstablishedAssertion {
                record_seq: record.seq,
                available_at: cut_after.next,
                row_id: "gate.clk.v1".to_owned(),
                content: AssertionContent::TradePrint {
                    price: ExactRat::new(bp, 10_000)?,
                    size: ExactRat::from_int(10),
                    aggressor_side: Some(TradeSide::Buy),
                },
                occurrence_id: None,
                revision_key: None,
                permitted_source_instant: Some(Instant {
                    domain: ClockDomain::OriginClock {
                        origin: self.origin.to_owned(),
                        clock_name: "utc".to_owned(),
                    },
                    value_ns: i128::from(record.at.wall_ns)
                        + i128::from(self.shift_s) * 1_000_000_000,
                    precision: TimePrecision::Nanoseconds,
                }),
                authority: "kalshi".to_owned(),
                target_mechanism_writer: "kalshi".to_owned(),
                stratum: ProvenanceStratum::RecordObs,
                lineage: vec!["kalshi:ws/v2:trade".to_owned()],
                subject: SubjectId::new("pmus.slug", "mkt-gate"),
                arrival: None,
                releases_condition: None,
            }])
        }
    }
    let clk_recs = make_tape_records_no_as(&[(1_796_600_010, "5100"), (1_796_600_030, "5300")]);
    let mut fc_a = Fold::unrestricted(
        &GateClockEval {
            origin: "clk_a",
            shift_s: 0,
        },
        &NoopAssessor,
        &NoopPosingRule,
    );
    let mut fc_b = Fold::unrestricted(
        &GateClockEval {
            origin: "clk_b",
            shift_s: 100,
        },
        &NoopAssessor,
        &NoopPosingRule,
    );
    for r in &clk_recs {
        fc_a.step_record(r).expect("fc_a");
        fc_b.step_record(r).expect("fc_b");
    }
    let gate_bridge = ClockBridge {
        from_domain: ClockDomain::OriginClock {
            origin: "clk_a".to_owned(),
            clock_name: "utc".to_owned(),
        },
        to_domain: ClockDomain::OriginClock {
            origin: "clk_b".to_owned(),
            clock_name: "utc".to_owned(),
        },
        min_offset_ns: 100_000_000_000,
        max_offset_ns: 100_000_000_000,
        evidence_seqs: vec![Seq(1)],
    };
    let tl_clk_a: Vec<TimelineEvent> = fc_a
        .permitted_view()
        .entries()
        .iter()
        .cloned()
        .map(TimelineEvent::Assertion)
        .collect();
    let tl_clk_b: Vec<TimelineEvent> = fc_b
        .permitted_view()
        .entries()
        .iter()
        .cloned()
        .map(TimelineEvent::Assertion)
        .collect();

    let thresholds = GateStep10Thresholds {
        scope_name: "gate10.real_engine".to_owned(),
        tol_equiv: ExactRat::new(1, 10_000).expect("1e-4"),
        tol_faith: ExactRat::new(1, 5).expect("0.2"),
        delta_same: ExactRat::new(1, 1000).expect("1e-3"),
        tol_val: ExactRat::new(1, 10).expect("0.1"),
        margin_val: ExactRat::new(1, 2).expect("0.5"),
        margin_z: ExactRat::new(1, 100).expect("0.01"),
        tol_gauge: ExactRat::ZERO,
    };

    let scenario = EngineGateScenario {
        term: InformationTerm::Unrestricted,
        initial_coverage: PermittedCoverageSummary {
            streams: Vec::new(),
        },
        initial_bridges: Vec::new(),
        equivariance_timeline: equiv_tl,
        equivariance_final_step: gate_fold.permitted_view().permitted_step(),
        equivariance_final_digest: gate_fold.permitted_view().projection_digest(),
        faithfulness_probes: vec![(q_faith, ref_p)],
        bisim_histories: vec![
            (
                "high".to_owned(),
                vec![
                    TimelineEvent::SourceAdmission {
                        binding: b_hi.clone(),
                        raw_bytes: raw_hi.clone(),
                        bound_blocks: bound_hi.clone(),
                    },
                    TimelineEvent::SubjectSourceLink {
                        subject: subj.clone(),
                        source_id: b_hi.id.clone(),
                    },
                ],
                ExactRat::from_int(2),
            ),
            (
                "low".to_owned(),
                vec![
                    TimelineEvent::SourceAdmission {
                        binding: b_lo.clone(),
                        raw_bytes: raw_lo.clone(),
                        bound_blocks: bound_lo.clone(),
                    },
                    TimelineEvent::SubjectSourceLink {
                        subject: subj.clone(),
                        source_id: b_lo.id.clone(),
                    },
                ],
                ExactRat::ZERO,
            ),
        ],
        gauge_timelines: vec![GaugeTimelinePair {
            label: "shifted_clock_100s_with_bridge".to_owned(),
            timeline_a: tl_clk_a,
            timeline_b: tl_clk_b,
            bridges: vec![gate_bridge],
        }],
        corpus_admissions: vec![
            (b_hi.clone(), raw_hi.clone(), bound_hi.clone()),
            (b_lo.clone(), raw_lo.clone(), bound_lo.clone()),
        ],
        minute_one_probe: (subj.clone(), b_hi.id.clone()),
    };

    let ok_report =
        verify_gate_step_10_on_engine(&engine, &thresholds, &scenario).expect("gate ok");
    assert!(ok_report.all_passed, "failures: {:?}", ok_report.failures);
    assert_eq!(ok_report.eq1_max_equiv_dist, ExactRat::ZERO);
    assert_eq!(ok_report.eq3_max_gauge_z_dist, ExactRat::ZERO);

    let mut s_high = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    let mut s_low = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    engine
        .admit_source_bound(&mut s_high, b_hi.clone(), raw_hi, bound_hi)
        .expect("hi");
    engine
        .init_subject_from_meaning(&mut s_high, subj.clone(), &b_hi.id)
        .expect("init hi");
    engine
        .admit_source_bound(&mut s_low, b_lo.clone(), raw_lo, bound_lo)
        .expect("lo");
    engine
        .init_subject_from_meaning(&mut s_low, subj.clone(), &b_lo.id)
        .expect("init lo");

    // Wrong-system control 1 (`constant_encoder_fails_consequential_separation`) run DIRECTLY
    // through `verify_gate_step_10_on_engine` (using an identical timeline for distinct values -> dist == 0!):
    let mut const_scenario = scenario.clone();
    const_scenario.bisim_histories = vec![
        (
            "const_hi".to_owned(),
            scenario.bisim_histories[0].1.clone(),
            ExactRat::from_int(2),
        ),
        (
            "const_lo".to_owned(),
            scenario.bisim_histories[0].1.clone(),
            ExactRat::ZERO,
        ),
    ];
    let const_fail =
        verify_gate_step_10_on_engine(&engine, &thresholds, &const_scenario).expect("const fail");
    assert!(!const_fail.all_passed);
    assert!(!const_fail.eq3_consequential_separation_passed);

    // Wrong-system control 2 (`raw_tape_copy_fails_gauge_collapse`) run DIRECTLY through
    // `verify_gate_step_10_on_engine`: shifted clock WITHOUT attested bridge MUST fail Eq. 3c!
    let mut unbridged_scenario = scenario.clone();
    unbridged_scenario.gauge_timelines[0].bridges.clear();
    let raw_copy_fail = verify_gate_step_10_on_engine(&engine, &thresholds, &unbridged_scenario)
        .expect("gauge fail");
    assert!(!raw_copy_fail.all_passed);
    assert!(!raw_copy_fail.eq3_gauge_collapse_passed);

    // Wrong-system control 3 (`sierra-4170bd1` §5): vacuous empty EngineGateScenario MUST fail!
    let empty_scenario = EngineGateScenario {
        term: InformationTerm::Unrestricted,
        initial_coverage: PermittedCoverageSummary {
            streams: Vec::new(),
        },
        initial_bridges: Vec::new(),
        equivariance_timeline: Vec::new(),
        equivariance_final_step: 0,
        equivariance_final_digest: Digest::of(b"empty"),
        faithfulness_probes: Vec::new(),
        bisim_histories: Vec::new(),
        gauge_timelines: Vec::new(),
        corpus_admissions: Vec::new(),
        minute_one_probe: (subj.clone(), b_hi.id.clone()),
    };
    let vacuous_fail =
        verify_gate_step_10_on_engine(&engine, &thresholds, &empty_scenario).expect("vacuous fail");
    assert!(!vacuous_fail.all_passed);
    assert!(!vacuous_fail.eq1_passed);
    assert!(!vacuous_fail.eq2_passed);
    assert!(!vacuous_fail.eq3_consequential_separation_passed);
    assert!(!vacuous_fail.eq3_gauge_collapse_passed);

    // Control 4 (`sierra-4170bd1` §5): `state_distance` MUST be > 0 when only `uncertainty_var` OR
    // `last_quoted_mid` differs!
    let mut s_var_shift = s_high.clone();
    if let Some(st) = s_var_shift.streams.subjects.values_mut().next() {
        st.uncertainty_var[0] += 0.5;
    }
    assert!(s_high.state_distance(&s_var_shift).expect("var") > ExactRat::ZERO);

    let mut s_px_shift = s_high.clone();
    if let Some(st) = s_px_shift.streams.subjects.values_mut().next() {
        st.last_quoted_mid = Some(0.75);
    }
    assert!(s_high.state_distance(&s_px_shift).expect("px") > ExactRat::ZERO);

    // Control 5 (`sierra-4170bd1` §3 & `sierra-a399a10` §3): wide credal interval rejected by
    // point-only dataset-authenticated enclosure!
    let credal_q = LatentQuery::CredalDistribution {
        scope_id: "sierra.ctrl".to_owned(),
        subject: SubjectId::new("kalshi", "TEST"),
        kl_certificate: None,
        trajectory_certificate: None,
    };
    let open_hi =
        CheckedAnswerEnclosure::unbounded_open(s_high.permitted_step, s_high.projection_digest);
    let learned_r = engine
        .read(&s_high, &credal_q, None, &open_hi)
        .expect("learned credal");
    if let LatentAnswer::CredalProbability { point_p_yes, .. } = learned_r.raw_learned {
        let mut pt_ds = Dataset::new(Digest::of(b"ev"), Digest::of(b"pr"), Digest::of(b"proj"));
        let c1 = pt_ds
            .step_authenticated_cut(
                stamp(1_796_600_000, 10),
                &What::Began(Run {
                    process: 1,
                    monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                    identity: Identity::AtReceipt {
                        host: "h".to_owned(),
                        boot: "b".to_owned(),
                        binary: Digest::of(b"bin"),
                    },
                }),
            )
            .expect("c1");
        pt_ds
            .add_posing(Posing {
                id: PosingId(7),
                query: Query {
                    id: QueryId(7),
                    schema_kind: "pt".to_owned(),
                    subjects: vec![SubjectId::new("kalshi", "TEST")],
                    answer_type: AnswerType::GradedRational {
                        unit: "prob".to_owned(),
                    },
                    target: ValidTimeTarget::Continuation { horizon_ns: None },
                },
                input_cut: c1,
                version_rule: VersionRule::FixedAtInputCut,
                posing_rule_id: "r".to_owned(),
                posing_rule_version: "1".to_owned(),
                desk_action: None,
            })
            .expect("posing");
        pt_ds
            .add_assessment(Assessment {
                posing_id: PosingId(7),
                evaluation_cut: c1,
                support: AnswerSupport::Enclosure {
                    lower: Some(point_p_yes),
                    upper: Some(point_p_yes),
                    compatible_values: None,
                    open_premises: Vec::new(),
                },
                censoring: Censoring::Uncensored,
                coverage_refs: Vec::new(),
                evidence_seqs: vec![Seq(0)],
                arrivals: Vec::new(),
                temporal_order: dataset::clock::TemporalOrder::ExactEqual {
                    evidence_seqs: vec![Seq(0)],
                },
                authority_lineage: vec!["exact".to_owned()],
            })
            .expect("assessment");
        let point_only_enc = CheckedAnswerEnclosure::from_dataset_assessment(
            &pt_ds,
            PosingId(7),
            c1,
            s_high.permitted_step,
            s_high.projection_digest,
        )
        .expect("point enc from dataset");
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

    // Control 6 (`sierra-a399a10` §2): Sealed `BoundSemanticBlocks::from_recorded_attestation`
    // refuses unattested/tampered blocks AND `CorpusState` refuses conflicting outputs on identical `(encoder, bytes)`!
    let src_bytes = b"Resolves to 60s arithmetic average of CF Benchmarks BRTI.".to_vec();
    let src_dig = Digest::of(&src_bytes);
    let good_blocks = vec![vec![0.1f32; spec.d_sem]];
    let good_out_dig = BoundSemanticBlocks::compute_blocks_digest(&good_blocks);
    let enc_dig = Digest::of(b"bge-small-en-v1.5-onnx-sha256");

    struct TransformAttEval {
        enc_dig: Digest,
        payload_dig: Digest,
        out_dig: Digest,
    }
    impl RawRecordEvaluator for TransformAttEval {
        fn version_digest(&self) -> Digest {
            Digest::of(b"transform-att-eval-v1")
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            next_cut: Cut,
        ) -> Result<Vec<EstablishedAssertion>, dataset::DatasetError> {
            match &record.what {
                What::Stated { channel, .. } if channel == "desk/transform" => {
                    Ok(vec![EstablishedAssertion {
                        record_seq: record.seq,
                        available_at: next_cut.next,
                        row_id: "desk.transform_att.v1".to_owned(),
                        content: AssertionContent::TransformAttestation {
                            encoder_digest: self.enc_dig,
                            payload_digest: self.payload_dig,
                            output_blocks_digest: self.out_dig,
                            transform_digest: Digest::of(b"att-1"),
                        },
                        occurrence_id: None,
                        revision_key: None,
                        permitted_source_instant: None,
                        authority: "desk.encoder".to_owned(),
                        target_mechanism_writer: "desk.encoder".to_owned(),
                        stratum: ProvenanceStratum::CorpusDecl,
                        lineage: vec!["desk.encoder".to_owned()],
                        subject: SubjectId::new("source", "CTRL-BOUND"),
                        arrival: None,
                        releases_condition: None,
                    }])
                }
                What::Began(_)
                | What::Stopped { .. }
                | What::Opened(_)
                | What::Sent { .. }
                | What::Received { .. }
                | What::Ended { .. }
                | What::Stated { .. } => Ok(Vec::new()),
            }
        }
    }
    let att_eval = TransformAttEval {
        enc_dig,
        payload_dig: src_dig,
        out_dig: good_out_dig,
    };
    let mut att_fold = Fold::unrestricted(&att_eval, &NoopAssessor, &NoopPosingRule);
    att_fold
        .step_record(&Record {
            seq: Seq(0),
            at: stamp(1_796_600_000, 1_000),
            what: What::Began(Run {
                process: 9,
                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                identity: Identity::AtReceipt {
                    host: "h".to_owned(),
                    boot: "b".to_owned(),
                    binary: Digest::of(b"bin"),
                },
            }),
        })
        .expect("began");
    att_fold
        .step_record(&Record {
            seq: Seq(1),
            at: stamp(1_796_600_001, 2_000),
            what: What::Stated {
                run: RunId(Seq(0)),
                channel: "desk/transform".to_owned(),
                bytes: b"att".to_vec(),
            },
        })
        .expect("att");

    // Tampered blocks against recorded attestation MUST be refused!
    let mut bad_blocks = good_blocks.clone();
    bad_blocks[0][0] += 0.25;
    assert!(matches!(
        BoundSemanticBlocks::from_recorded_attestation(
            att_fold.dataset(),
            Seq(1),
            &src_bytes,
            bad_blocks,
        ),
        Err(LatentError::DigestMismatch { .. })
    ));

    // Valid attested blocks succeed, AND admitting conflicting blocks from the same encoder on
    // identical bytes into `CorpusState` MUST be refused!
    let valid_att_blocks = BoundSemanticBlocks::from_recorded_attestation(
        att_fold.dataset(),
        Seq(1),
        &src_bytes,
        good_blocks,
    )
    .expect("valid attested blocks");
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
    engine
        .admit_source_bound(
            &mut st_ctrl,
            ctrl_binding.clone(),
            src_bytes.clone(),
            valid_att_blocks,
        )
        .expect("admit valid attested");

    struct ConflictingExtractor {
        enc_dig: Digest,
        d_sem: usize,
    }
    impl SemanticBlockExtractor for ConflictingExtractor {
        fn encoder_digest(&self) -> Digest {
            self.enc_dig
        }
        fn extract_blocks(&self, _raw_bytes: &[u8]) -> Result<Vec<Vec<f32>>, LatentError> {
            Ok(vec![vec![0.9f32; self.d_sem]])
        }
    }
    let rogue_blocks = BoundSemanticBlocks::extract_deterministic(
        &ConflictingExtractor {
            enc_dig,
            d_sem: spec.d_sem,
        },
        &src_bytes,
    )
    .expect("rogue extract");
    assert!(matches!(
        engine.admit_source_bound(&mut st_ctrl, ctrl_binding, src_bytes, rogue_blocks),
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
                struct ParityBlockExtractor(Vec<f32>);
                impl SemanticBlockExtractor for ParityBlockExtractor {
                    fn encoder_digest(&self) -> Digest {
                        Digest::of(b"parity-probe-extractor-v1")
                    }
                    fn extract_blocks(
                        &self,
                        _raw_bytes: &[u8],
                    ) -> Result<Vec<Vec<f32>>, LatentError> {
                        Ok(vec![self.0.clone()])
                    }
                }
                let p_ext = ParityBlockExtractor(block);
                let bound_probe = BoundSemanticBlocks::extract_deterministic(&p_ext, &dummy)
                    .expect("bound probe");
                engine
                    .admit_source_bound(&mut st, binding.clone(), dummy, bound_probe)
                    .expect("admit");
                let subj = SubjectId::new("parity", "probe");
                engine
                    .init_subject_from_meaning(&mut st, subj.clone(), &binding.id)
                    .expect("init");
                let open_st =
                    CheckedAnswerEnclosure::unbounded_open(st.permitted_step, st.projection_digest);
                let r = engine
                    .read(
                        &st,
                        &LatentQuery::CredalDistribution {
                            scope_id: "parity".to_owned(),
                            subject: subj,
                            kl_certificate: None,
                            trajectory_certificate: None,
                        },
                        None,
                        &open_st,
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
                                    aggressor_side: Some(TradeSide::Buy),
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
                    let open_st2 = CheckedAnswerEnclosure::unbounded_open(
                        st.permitted_step,
                        st.projection_digest,
                    );
                    let r2 = engine
                        .read(
                            &st,
                            &LatentQuery::CredalDistribution {
                                scope_id: "parity".to_owned(),
                                subject: SubjectId::new("parity", "probe"),
                                kl_certificate: None,
                                trajectory_certificate: None,
                            },
                            None,
                            &open_st2,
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

                // Verify semantic distribution (`read.sem`) parity if present!
                if let (
                    Some(codec::json::JsonValue::Array(cand_blocks_arr)),
                    Some(codec::json::JsonValue::Array(exp_sem_probs_arr)),
                ) = (
                    obj.get("semantic_label_blocks"),
                    obj.get("expected_sem_probs"),
                ) {
                    let mut cands = Vec::with_capacity(cand_blocks_arr.len());
                    for (idx, cv) in cand_blocks_arr.iter().enumerate() {
                        if let codec::json::JsonValue::Array(vec_arr) = cv {
                            let vec_f: Vec<f32> = vec_arr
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
                            cands.push(SemanticLabelCandidate {
                                label: format!("L{idx}"),
                                semantic_blocks: vec![vec_f],
                            });
                        }
                    }
                    let got_dist = engine
                        .score_semantic_distribution(
                            &st,
                            &SubjectId::new("parity", "probe"),
                            &cands,
                        )
                        .expect("semantic dist");
                    assert_eq!(got_dist.len(), exp_sem_probs_arr.len());
                    for ((_, got_rat), exp_v) in got_dist.iter().zip(exp_sem_probs_arr.iter()) {
                        let exp_f = match exp_v {
                            codec::json::JsonValue::Number(n) => {
                                n.raw_token().parse::<f32>().expect("f32")
                            }
                            codec::json::JsonValue::Null
                            | codec::json::JsonValue::Bool(_)
                            | codec::json::JsonValue::String(_)
                            | codec::json::JsonValue::Array(_)
                            | codec::json::JsonValue::Object(_) => panic!("expected f32"),
                        };
                        let got_f = latent::math::exact_rat_to_f32(*got_rat).expect("f32");
                        assert!(
                            (got_f - exp_f).abs() < 1e-4,
                            "Rust vs MLX read.sem mismatch: got={got_f} vs mlx={exp_f}"
                        );
                    }
                }

                // Verify learned time-to-event horizon (`read.time`) parity if present!
                if let Some(codec::json::JsonValue::Number(exp_t_num)) =
                    obj.get("expected_time_horizon_secs")
                {
                    let exp_t: f32 = exp_t_num.raw_token().parse().expect("exp_t");
                    let got_t = engine
                        .subject_time_horizon_secs(&st, &SubjectId::new("parity", "probe"))
                        .expect("time horizon");
                    assert!(
                        (got_t - exp_t).abs() < 1e-3,
                        "Rust vs MLX read.time mismatch: got={got_t} vs mlx={exp_t}"
                    );
                }

                // Verify FiLM multi-world `RecurrentReasoner` cash payouts parity if present!
                if let Some(codec::json::JsonValue::Array(exp_worlds)) =
                    obj.get("expected_film_world_payouts")
                {
                    let corr = engine
                        .reasoner()
                        .joint_cash_correspondence(
                            &st,
                            "parity-film",
                            &[SubjectId::new("parity", "probe")],
                        )
                        .expect("film correspondence");
                    assert_eq!(corr.admissible_completions.len(), exp_worlds.len());
                    for (w, exp_v) in corr.admissible_completions.iter().zip(exp_worlds.iter()) {
                        let exp_f = match exp_v {
                            codec::json::JsonValue::Number(n) => {
                                n.raw_token().parse::<f32>().expect("f32")
                            }
                            codec::json::JsonValue::Null
                            | codec::json::JsonValue::Bool(_)
                            | codec::json::JsonValue::String(_)
                            | codec::json::JsonValue::Array(_)
                            | codec::json::JsonValue::Object(_) => panic!("expected f32"),
                        };
                        let got_f =
                            latent::math::exact_rat_to_f32(w.payout_vector[0]).expect("f32");
                        assert!(
                            (got_f - exp_f).abs() < 1e-4,
                            "Rust vs MLX FiLM world payout mismatch: got={got_f} vs mlx={exp_f}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn semarb_zstar_v3_orthogonal_ingress_live_xent_film_and_exact_time() {
    let spec = test_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "semarb-zstar-v3-canonical-test",
        Digest::of(b"eval-v3"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v3"),
        1337,
    )
    .expect("v3 bundle");
    assert_eq!(bundle.manifest().architecture_version, "semarb-zstar-v4");
    assert_eq!(bundle.manifest().tensors.len(), 99);
    let engine = LatentEngine::for_off_path_evaluation(bundle.clone());

    // Helper emitting arbitrary `AssertionContent` through a real `dataset::Fold`!
    struct ContentEval(Vec<(SubjectId, AssertionContent, Option<Instant>)>);
    impl RawRecordEvaluator for ContentEval {
        fn version_digest(&self) -> Digest {
            Digest::of(b"v3-content-eval")
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            next_cut: Cut,
        ) -> Result<Vec<EstablishedAssertion>, dataset::DatasetError> {
            let What::Stated { channel, .. } = &record.what else {
                return Ok(Vec::new());
            };
            let idx: usize = channel.parse().expect("idx");
            let (ref subj, ref content, ref inst) = self.0[idx];
            Ok(vec![EstablishedAssertion {
                record_seq: record.seq,
                available_at: next_cut.next,
                row_id: format!("v3.row.{idx}"),
                content: content.clone(),
                occurrence_id: None,
                revision_key: None,
                permitted_source_instant: inst.clone(),
                authority: "venue".to_owned(),
                target_mechanism_writer: "venue".to_owned(),
                stratum: ProvenanceStratum::RecordObs,
                lineage: vec!["v3".to_owned()],
                subject: subj.clone(),
                arrival: None,
                releases_condition: None,
            }])
        }
    }
    let emit = |items: Vec<(SubjectId, AssertionContent, Option<Instant>)>| {
        let n = items.len();
        let ev = ContentEval(items);
        let mut f = Fold::unrestricted(&ev, &NoopAssessor, &NoopPosingRule);
        f.step_record(&Record {
            seq: Seq(0),
            at: stamp(1_796_600_000, 100),
            what: What::Began(Run {
                process: 1,
                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                identity: Identity::AtReceipt {
                    host: "h".to_owned(),
                    boot: "b".to_owned(),
                    binary: Digest::of(b"v3"),
                },
            }),
        })
        .expect("begin");
        for i in 0..n {
            let sq = u64::try_from(i + 1).expect("sq");
            f.step_record(&Record {
                seq: Seq(sq),
                at: stamp(1_796_600_000 + sq, (sq + 1) * 100),
                what: What::Stated {
                    run: RunId(Seq(0)),
                    channel: i.to_string(),
                    bytes: Vec::new(),
                },
            })
            .expect("step");
        }
        f.permitted_view().entries().to_vec()
    };

    let cov = PermittedCoverageSummary {
        streams: Vec::new(),
    };
    let s_kalshi = SubjectId::new("kalshi", "KXBTC15M-A");
    let s_coinbase = SubjectId::new("coinbase", "BTC-USD");
    let s_pmus = SubjectId::new("pmus", "btc-15m-up");

    // 1. Unbounded L2 depth sensitivity (`enc.book`): identical L1 touch, distinct behind-touch ladder!
    let l2_shallow = AssertionContent::OrderBookSnapshot {
        bids: vec![
            (
                ExactRat::new(62, 100).expect("0.62"),
                ExactRat::from_u64(40),
            ),
            (
                ExactRat::new(60, 100).expect("0.60"),
                ExactRat::from_u64(10),
            ),
        ],
        asks: vec![
            (
                ExactRat::new(64, 100).expect("0.64"),
                ExactRat::from_u64(35),
            ),
            (
                ExactRat::new(66, 100).expect("0.66"),
                ExactRat::from_u64(10),
            ),
        ],
        unit: "usd".to_owned(),
    };
    let l2_deep_bid = AssertionContent::OrderBookSnapshot {
        bids: vec![
            (
                ExactRat::new(62, 100).expect("0.62"),
                ExactRat::from_u64(40),
            ),
            (
                ExactRat::new(61, 100).expect("0.61"),
                ExactRat::from_u64(5_000),
            ),
            (
                ExactRat::new(58, 100).expect("0.58"),
                ExactRat::from_u64(12_000),
            ),
        ],
        asks: vec![
            (
                ExactRat::new(64, 100).expect("0.64"),
                ExactRat::from_u64(35),
            ),
            (ExactRat::new(72, 100).expect("0.72"), ExactRat::from_u64(5)),
        ],
        unit: "usd".to_owned(),
    };
    let l2_assertions = emit(vec![
        (s_kalshi.clone(), l2_shallow, None),
        (s_kalshi.clone(), l2_deep_bid, None),
    ]);
    let mut st_shallow = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    let mut st_deep = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    engine
        .step_assertion(&mut st_shallow, &l2_assertions[0], &cov, &[])
        .expect("step shallow");
    engine
        .step_assertion(&mut st_deep, &l2_assertions[1], &cov, &[])
        .expect("step deep");
    assert!(
        st_shallow.state_distance(&st_deep).expect("dist") > ExactRat::ZERO,
        "behind-touch L2 ladder depth MUST change LatentState via enc.book!"
    );

    // 2. Decoded `S1RPLY01` sensitivity (`enc.s1`): identical byte length, distinct probabilities/abstention!
    let s1_payload_a = reading::client::RecordedModelReply::encode_canonical_payload(
        &[
            ExactRat::new(85, 100).expect("0.85"),
            ExactRat::new(10, 100).expect("0.10"),
        ],
        ExactRat::new(5, 100).expect("0.05"),
    );
    let s1_payload_b = reading::client::RecordedModelReply::encode_canonical_payload(
        &[
            ExactRat::new(20, 100).expect("0.20"),
            ExactRat::new(30, 100).expect("0.30"),
        ],
        ExactRat::new(50, 100).expect("0.50"),
    );
    assert_eq!(s1_payload_a.len(), s1_payload_b.len());
    let s1_assertions = emit(vec![
        (
            s_kalshi.clone(),
            AssertionContent::SystemOneReply {
                question_digest: Digest::of(b"q-s1"),
                request_digest: Digest::of(b"req-s1"),
                reply_digest: Digest::of(&s1_payload_a),
                deployment_id: "dep".to_owned(),
                model_version: "bison-1".to_owned(),
                payload_bytes: s1_payload_a,
            },
            None,
        ),
        (
            s_kalshi.clone(),
            AssertionContent::SystemOneReply {
                question_digest: Digest::of(b"q-s1"),
                request_digest: Digest::of(b"req-s1"),
                reply_digest: Digest::of(&s1_payload_b),
                deployment_id: "dep".to_owned(),
                model_version: "bison-1".to_owned(),
                payload_bytes: s1_payload_b,
            },
            None,
        ),
        (
            s_kalshi.clone(),
            AssertionContent::SystemOneReply {
                question_digest: Digest::of(b"q-s1"),
                request_digest: Digest::of(b"req-s1"),
                reply_digest: Digest::of(b"tampered-digest"),
                deployment_id: "dep".to_owned(),
                model_version: "bison-1".to_owned(),
                payload_bytes: b"not-s1rply01".to_vec(),
            },
            None,
        ),
    ]);
    let mut st_s1a = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    let mut st_s1b = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    engine
        .step_assertion(&mut st_s1a, &s1_assertions[0], &cov, &[])
        .expect("step s1a");
    engine
        .step_assertion(&mut st_s1b, &s1_assertions[1], &cov, &[])
        .expect("step s1b");
    assert!(
        st_s1a.state_distance(&st_s1b).expect("dist") > ExactRat::ZERO,
        "equal-length SystemOneReply payloads with distinct probability grids/abstention MUST yield distinct LatentStates!"
    );
    assert!(
        engine
            .step_assertion(&mut st_s1a, &s1_assertions[2], &cov, &[])
            .is_err(),
        "tampered/malformed SystemOneReply MUST be refused!"
    );

    // 3. Live Read-Time Cross-Entity Shock Propagation (`xent.*`):
    //    Step Kalshi once, read Kalshi, then tick Coinbase `BTC-USD` (WITHOUT ticking Kalshi!),
    //    and verify Kalshi's readout IMMEDIATELY reprices!
    let t_base = Instant {
        domain: ClockDomain::OriginClock {
            origin: "kalshi".to_owned(),
            clock_name: "utc".to_owned(),
        },
        value_ns: 1_796_600_000_000_000_000,
        precision: TimePrecision::Nanoseconds,
    };
    let shock_assertions = emit(vec![
        (
            s_kalshi.clone(),
            AssertionContent::TradePrint {
                price: ExactRat::new(50, 100).expect("0.50"),
                size: ExactRat::from_u64(10),
                aggressor_side: Some(TradeSide::Buy),
            },
            Some(t_base.clone()),
        ),
        (
            s_coinbase.clone(),
            AssertionContent::ReferenceQuote {
                value: ExactRat::from_u64(98_500),
                unit: "usd".to_owned(),
                metric_kind: "spot_mid".to_owned(),
            },
            Some(Instant {
                domain: t_base.domain.clone(),
                value_ns: t_base.value_ns + 10_000_000,
                precision: TimePrecision::Nanoseconds,
            }),
        ),
        (
            s_pmus.clone(),
            AssertionContent::TradePrint {
                price: ExactRat::new(55, 100).expect("0.55"),
                size: ExactRat::from_u64(25),
                aggressor_side: Some(TradeSide::Sell),
            },
            Some(Instant {
                domain: t_base.domain.clone(),
                value_ns: t_base.value_ns + 20_000_000,
                precision: TimePrecision::Nanoseconds,
            }),
        ),
    ]);
    let mut st_live = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    engine
        .step_assertion(&mut st_live, &shock_assertions[0], &cov, &[])
        .expect("step kalshi");
    let q_kalshi = LatentQuery::CredalDistribution {
        scope_id: "live-shock".to_owned(),
        subject: s_kalshi.clone(),
        kl_certificate: None,
        trajectory_certificate: None,
    };
    let enc_before =
        CheckedAnswerEnclosure::unbounded_open(st_live.permitted_step, st_live.projection_digest);
    let r_before = engine
        .read(&st_live, &q_kalshi, None, &enc_before)
        .expect("read before coinbase tick");
    engine
        .step_assertion(&mut st_live, &shock_assertions[1], &cov, &[])
        .expect("step coinbase shock");
    let enc_after =
        CheckedAnswerEnclosure::unbounded_open(st_live.permitted_step, st_live.projection_digest);
    let r_after = engine
        .read(&st_live, &q_kalshi, None, &enc_after)
        .expect("read after coinbase tick");
    assert_ne!(
        r_before.raw_learned, r_after.raw_learned,
        "Coinbase shock MUST instantaneously reprice passive Kalshi subject via live xent attention!"
    );

    // 4. Claim-Order Permutation Equivariance (`reas.film` + `reas.prop`):
    engine
        .step_assertion(&mut st_live, &shock_assertions[2], &cov, &[])
        .expect("step pmus");
    let enc_full =
        CheckedAnswerEnclosure::unbounded_open(st_live.permitted_step, st_live.projection_digest);
    let LatentAnswer::CashCorrespondence(corr_ab) = engine
        .read(
            &st_live,
            &LatentQuery::CashCompletion {
                scope_id: "perm-ab".to_owned(),
                subjects: vec![s_kalshi.clone(), s_pmus.clone()],
            },
            None,
            &enc_full,
        )
        .expect("corr ab")
        .raw_learned
    else {
        panic!("expected CashCorrespondence");
    };
    let LatentAnswer::CashCorrespondence(corr_ba) = engine
        .read(
            &st_live,
            &LatentQuery::CashCompletion {
                scope_id: "perm-ba".to_owned(),
                subjects: vec![s_pmus.clone(), s_kalshi.clone()],
            },
            None,
            &enc_full,
        )
        .expect("corr ba")
        .raw_learned
    else {
        panic!("expected CashCorrespondence");
    };
    assert_eq!(
        corr_ab.admissible_completions.len(),
        spec.max_hypotheses,
        "CashCompletion MUST emit M-world FiLM superposition correspondence!"
    );
    for (wa, wb) in corr_ab
        .admissible_completions
        .iter()
        .zip(corr_ba.admissible_completions.iter())
    {
        assert_eq!(wa.payout_vector[0], wb.payout_vector[1]);
        assert_eq!(wa.payout_vector[1], wb.payout_vector[0]);
    }
    let LatentAnswer::Proposal(prop_ab) = engine
        .read(
            &st_live,
            &LatentQuery::DualProposal {
                scope_id: "prop-ab".to_owned(),
                subjects: vec![s_kalshi.clone(), s_pmus.clone()],
                kind: ProposalKind::PrimalAndDual,
            },
            None,
            &enc_full,
        )
        .expect("prop ab")
        .raw_learned
    else {
        panic!("expected Proposal");
    };
    let LatentAnswer::Proposal(prop_ba) = engine
        .read(
            &st_live,
            &LatentQuery::DualProposal {
                scope_id: "prop-ba".to_owned(),
                subjects: vec![s_pmus.clone(), s_kalshi.clone()],
                kind: ProposalKind::PrimalAndDual,
            },
            None,
            &enc_full,
        )
        .expect("prop ba")
        .raw_learned
    else {
        panic!("expected Proposal");
    };
    assert_eq!(prop_ab.weights[0], prop_ba.weights[1]);
    assert_eq!(prop_ab.weights[1], prop_ba.weights[0]);

    // 5. Distinct per-component `AnswerType::CashCompletionVector` (zero `vec![mid; n]` cloning!):
    let LatentAnswer::Scalar(AnswerValue::CashCompletionVector(cvec)) = engine
        .read(
            &st_live,
            &LatentQuery::ScalarLeaf {
                question_id: "q-cvec".to_owned(),
                subject: s_kalshi.clone(),
                answer_type: AnswerType::CashCompletionVector { claim_count: 3 },
            },
            None,
            &enc_full,
        )
        .expect("cvec")
        .raw_learned
    else {
        panic!("expected CashCompletionVector");
    };
    assert_eq!(cvec.len(), 3);
    assert!(
        cvec[0] != cvec[1] || cvec[1] != cvec[2],
        "CashCompletionVector MUST emit distinct FiLM component payouts, not cloned scalars!"
    );

    // 6. Learned `AnswerType::Instant` advances authenticated clock AND refuses unauthenticated subjects!
    let LatentAnswer::Scalar(AnswerValue::Instant(inst_ans)) = engine
        .read(
            &st_live,
            &LatentQuery::ScalarLeaf {
                question_id: "q-inst".to_owned(),
                subject: s_kalshi.clone(),
                answer_type: AnswerType::Instant,
            },
            None,
            &enc_full,
        )
        .expect("instant")
        .raw_learned
    else {
        panic!("expected Instant");
    };
    assert_eq!(inst_ans.domain, t_base.domain);
    assert!(
        inst_ans.value_ns > t_base.value_ns,
        "read.time MUST advance subject's authenticated clock forward!"
    );
    assert!(
        engine
            .read(
                &st_live,
                &LatentQuery::ScalarLeaf {
                    question_id: "q-inst-unseen".to_owned(),
                    subject: SubjectId::new("unseen", "no-clock"),
                    answer_type: AnswerType::Instant,
                },
                None,
                &enc_full,
            )
            .is_err(),
        "AnswerType::Instant MUST refuse subjects without an authenticated clock instant!"
    );

    // 7. Attention-pooled multi-subject `move_value`: sensitive to subject #2 AND permutation-invariant!
    let mv_ab = engine
        .move_value(
            &st_live,
            &DeskMove::VenueAct {
                intent_id: "m-ab".to_owned(),
                subjects: vec![s_kalshi.clone(), s_pmus.clone()],
                estimated_cost_usd: ExactRat::ZERO,
            },
        )
        .expect("mv ab");
    let mv_ba = engine
        .move_value(
            &st_live,
            &DeskMove::VenueAct {
                intent_id: "m-ba".to_owned(),
                subjects: vec![s_pmus.clone(), s_kalshi.clone()],
                estimated_cost_usd: ExactRat::ZERO,
            },
        )
        .expect("mv ba");
    assert_eq!(
        mv_ab, mv_ba,
        "attention-pooled multi-subject move_value MUST be permutation-invariant in subject order!"
    );
    let mv_ac = engine
        .move_value(
            &st_live,
            &DeskMove::VenueAct {
                intent_id: "m-ac".to_owned(),
                subjects: vec![s_kalshi.clone(), s_coinbase.clone()],
                estimated_cost_usd: ExactRat::ZERO,
            },
        )
        .expect("mv ac");
    assert_ne!(
        mv_ab, mv_ac,
        "move_value MUST depend on subject #2 (NOT just touched_subjects.first())!"
    );

    // 8. Exact `1 ns` rational temporal distance (ZERO `1e-6` float floor!):
    let mut st_t0 = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    let mut st_t1ns = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");
    st_t0.streams.last_global_instant = Some(t_base.clone());
    st_t1ns.streams.last_global_instant = Some(Instant {
        domain: t_base.domain,
        value_ns: t_base.value_ns + 1,
        precision: TimePrecision::Nanoseconds,
    });
    assert_eq!(
        st_t0.state_distance(&st_t1ns).expect("1ns dist"),
        ExactRat::new(1, 1_000_000_000).expect("1e-9 exact"),
        "1 ns bridged gap MUST yield exact rational 1/1_000_000_000 with zero 1e-6 float floor!"
    );
}

#[test]
fn semarb_zstar_v4_induced_monoid_exact_invariance_verdicts_and_dbsp_closure_bridge() {
    use latent::bridge::CorpusClosureBridge;
    use reading::closure::IncomingPushCoverage;
    use reading::tail::{OmittedInfluenceCertificate, OmittedInfluenceEvent, ProvenanceAtom};
    use std::collections::BTreeSet;

    let spec = test_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "semarb-zstar-v4-monoid-bridge",
        Digest::of(b"eval-v4"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v4"),
        2026,
    )
    .expect("v4 bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);

    struct VecExtractor {
        tag: &'static str,
        vec: Vec<f32>,
    }
    impl SemanticBlockExtractor for VecExtractor {
        fn encoder_digest(&self) -> Digest {
            Digest::of(self.tag.as_bytes())
        }
        fn extract_blocks(&self, _raw_bytes: &[u8]) -> Result<Vec<Vec<f32>>, LatentError> {
            Ok(vec![self.vec.clone()])
        }
    }

    // 1. Exact i128 InducedUniverseBank permutation invariance across 12 admitted sources in
    //    forward vs. reversed order: BIT-EXACT monoid sums AND state_distance == 0!
    let mut st_fwd = LatentState::empty(spec, InformationTerm::Unrestricted).expect("fwd");
    let mut st_rev = LatentState::empty(spec, InformationTerm::Unrestricted).expect("rev");
    let mut items = Vec::new();
    for i in 0..12usize {
        let bytes = format!("Governing rulebook clause set number {i}.").into_bytes();
        let dig = Digest::of(&bytes);
        let binding = SourceVersionBinding {
            id: WriterScopedSourceId::new("kalshi", format!("rule-{i:02}"), "v1"),
            payload_digest: dig,
            valid_from: None,
            valid_until: None,
            precedence: 10,
            status: SourceStatus::Active,
            extraction_ref: None,
            licensed_dependencies: Vec::new(),
        };
        let ext = VecExtractor {
            tag: "v4-unit-ext",
            vec: unit_vec(spec.d_sem, i + 100),
        };
        let bb = BoundSemanticBlocks::extract_deterministic(&ext, &bytes).expect("bound");
        items.push((binding, bytes, bb));
    }
    for (b, bytes, bb) in &items {
        engine
            .admit_source_bound(&mut st_fwd, b.clone(), bytes.clone(), bb.clone())
            .expect("admit fwd");
    }
    for (b, bytes, bb) in items.iter().rev() {
        engine
            .admit_source_bound(&mut st_rev, b.clone(), bytes.clone(), bb.clone())
            .expect("admit rev");
    }
    assert_eq!(st_fwd.induced_bank.entity_count, 12);
    assert_eq!(
        st_fwd.induced_bank.total_num, st_rev.induced_bank.total_num,
        "i128 additive monoid numerator MUST be BIT-IDENTICAL under arbitrary source admission order!"
    );
    assert_eq!(
        st_fwd.induced_bank.total_den, st_rev.induced_bank.total_den,
        "i128 additive monoid denominator MUST be BIT-IDENTICAL under arbitrary source admission order!"
    );
    assert_eq!(
        st_fwd.state_distance(&st_rev).expect("eq4 dist"),
        ExactRat::ZERO
    );

    // 2. O(N * M) discover across 20 subjects (NewListing, SourceArrival, JointUniverse)
    let mut subjs = Vec::new();
    for (i, item) in items.iter().enumerate() {
        let s = SubjectId::new("kalshi", format!("MKT-{i:02}"));
        engine
            .init_subject_from_meaning(&mut st_fwd, s.clone(), &item.0.id)
            .expect("init mkt");
        subjs.push(s);
    }
    let disc_new = engine
        .discover(
            &st_fwd,
            &DiscoveryTrigger::NewListing {
                listing: subjs[0].clone(),
                governing_source: items[0].0.id.clone(),
                terms: Vec::new(),
            },
        )
        .expect("discover new");
    assert_eq!(disc_new.len(), 1);
    assert!(disc_new[0].coupling_score > ExactRat::ZERO);
    assert!(disc_new[0].subjects.len() >= 2);

    let disc_joint = engine
        .discover(
            &st_fwd,
            &DiscoveryTrigger::JointUniverse {
                focus: subjs.clone(),
            },
        )
        .expect("discover joint");
    assert_eq!(disc_joint.len(), 1);
    assert!(disc_joint[0].coupling_score > ExactRat::ZERO);

    // 3. AssertionContent::ExactCoreVerdict ingress (Refuted counterexample vs Established bracket)
    struct VerdictEval(AssertionContent);
    impl RawRecordEvaluator for VerdictEval {
        fn version_digest(&self) -> Digest {
            Digest::of(b"verdict-eval")
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            next_cut: Cut,
        ) -> Result<Vec<EstablishedAssertion>, dataset::DatasetError> {
            let What::Stated { .. } = &record.what else {
                return Ok(Vec::new());
            };
            Ok(vec![EstablishedAssertion {
                record_seq: record.seq,
                available_at: next_cut.next,
                row_id: "exact.verdict.v1".to_owned(),
                content: self.0.clone(),
                occurrence_id: None,
                revision_key: None,
                permitted_source_instant: None,
                authority: "exact".to_owned(),
                target_mechanism_writer: "exact".to_owned(),
                stratum: ProvenanceStratum::NormConseq,
                lineage: vec!["exact".to_owned()],
                subject: SubjectId::new("kalshi", "MKT-00"),
                arrival: None,
                releases_condition: None,
            }])
        }
    }
    let emit_one = |content: AssertionContent| {
        let ev = VerdictEval(content);
        let mut f = Fold::unrestricted(&ev, &NoopAssessor, &NoopPosingRule);
        f.step_record(&Record {
            seq: Seq(0),
            at: stamp(1_796_600_000, 10),
            what: What::Began(Run {
                process: 1,
                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                identity: Identity::AtReceipt {
                    host: "h".to_owned(),
                    boot: "b".to_owned(),
                    binary: Digest::of(b"bin"),
                },
            }),
        })
        .expect("began");
        f.step_record(&Record {
            seq: Seq(1),
            at: stamp(1_796_600_001, 20),
            what: What::Stated {
                run: RunId(Seq(0)),
                channel: "exact".to_owned(),
                bytes: Vec::new(),
            },
        })
        .expect("stated");
        (
            f.permitted_view().entries()[0].clone(),
            f.dataset().clone(),
            f.cut(),
        )
    };
    let (pa_refute, _, _) = emit_one(AssertionContent::ExactCoreVerdict {
        proposal_digest: Digest::of(b"prop-1"),
        scope_id: "s1".to_owned(),
        established: false,
        verified_lower_bound: None,
        verified_upper_bound: None,
        witness_world_id: Some("w-ce-1".to_owned()),
        witness_payout_vector: vec![ExactRat::ONE, ExactRat::ZERO],
    });
    let (pa_est, _, _) = emit_one(AssertionContent::ExactCoreVerdict {
        proposal_digest: Digest::of(b"prop-1"),
        scope_id: "s1".to_owned(),
        established: true,
        verified_lower_bound: Some(ExactRat::new(1, 20).expect("5c")),
        verified_upper_bound: Some(ExactRat::new(1, 10).expect("10c")),
        witness_world_id: None,
        witness_payout_vector: Vec::new(),
    });
    let cov = PermittedCoverageSummary {
        streams: Vec::new(),
    };
    let mut st_refute = st_fwd.clone();
    let mut st_est = st_fwd.clone();
    engine
        .step_assertion(&mut st_refute, &pa_refute, &cov, &[])
        .expect("step refute");
    engine
        .step_assertion(&mut st_est, &pa_est, &cov, &[])
        .expect("step est");
    assert!(
        st_refute.state_distance(&st_est).expect("verdict dist") > ExactRat::ZERO,
        "Refuted counterexample witness vs Established bracket MUST produce distinct Z* states!"
    );

    // 4. Unified reading -> latent DBSP CorpusClosureBridge (cyclic pull/push invalidation,
    //    SourceWithdrawal propagation, and Dataset-sealed tail certificate into ProvenanceWorkspace!)
    let mut covered_auths = BTreeSet::new();
    covered_auths.insert("kalshi".to_owned());
    let mut bridge = CorpusClosureBridge::new(IncomingPushCoverage::Covered {
        governing_authorities: covered_auths,
        coverage_claim_ids: vec![dataset::coverage::CoverageClaimId(1)],
        permitted_step: 1,
    });
    let root_a = items[0].0.id.clone();
    let root_b = items[1].0.id.clone();
    let shared_def = items[2].0.id.clone();
    let amend_node = WriterScopedSourceId::new("kalshi", "amendment-99", "v1");

    bridge.register_subject_roots(subjs[0].clone(), vec![root_a.clone()]);
    bridge.register_subject_roots(subjs[1].clone(), vec![root_b.clone()]);
    // Subject 0 pulls `shared_def`; Subject 1 is completely unrelated!
    let r_pull = bridge.apply_dependency_delta(
        &BTreeSet::new(),
        &[(root_a.clone(), shared_def.clone())],
        &[],
        &[],
        &[],
        None,
    );
    assert!(r_pull.invalidated_subjects.contains(&subjs[0]));
    assert!(r_pull.preserved_subjects.contains(&subjs[1]));

    // External Push amendment hits `shared_def`: MUST transitively invalidate Subject 0 while
    // keeping Subject 1 zero-work preserved!
    let amend_bytes = b"Emergency clearing amendment overriding fallback definition.".to_vec();
    let amend_binding = SourceVersionBinding {
        id: amend_node.clone(),
        payload_digest: Digest::of(&amend_bytes),
        valid_from: None,
        valid_until: None,
        precedence: 20,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let amend_ext = VecExtractor {
        tag: "v4-unit-ext",
        vec: unit_vec(spec.d_sem, 777),
    };
    let amend_bb =
        BoundSemanticBlocks::extract_deterministic(&amend_ext, &amend_bytes).expect("amend bb");
    let (_, r_push) = bridge
        .propagate_source_admission(
            &engine,
            &mut st_fwd,
            amend_binding,
            amend_bytes,
            amend_bb,
            &[],
            &[(amend_node.clone(), shared_def.clone())],
        )
        .expect("propagate push");
    assert!(r_push.invalidated_subjects.contains(&subjs[0]));
    assert!(r_push.preserved_subjects.contains(&subjs[1]));
    assert_eq!(st_fwd.induced_bank.entity_count, 25); // 13 sources + 12 subjects!

    // Withdrawing `amend_node` removes it from `induced_bank` in O(M*d_z) AND invalidates Subject 0!
    let r_wd = bridge
        .propagate_source_withdrawal(&mut st_fwd, &amend_node, 99, "retracted")
        .expect("propagate withdrawal");
    assert!(r_wd.invalidated_subjects.contains(&subjs[0]));
    assert!(r_wd.preserved_subjects.contains(&subjs[1]));
    assert_eq!(st_fwd.induced_bank.entity_count, 24);

    // Record Dataset-sealed ProvenanceAtom -> OmittedInfluenceCertificate + taped SystemOneReply!
    let (_, ds_law, cut_law) = emit_one(AssertionContent::LawFamilyAtomBound {
        atom_id: "atom:amend_outage".to_owned(),
        law_family_digest: Digest::of(b"fam-outage"),
        max_prob_in_admitted_family: ExactRat::new(1, 20).expect("0.05"),
    });
    let atom = ProvenanceAtom::verified_on(&ds_law, Seq(1), cut_law)
        .expect("dataset-sealed provenance atom");
    let tail_cert = OmittedInfluenceCertificate::new(vec![OmittedInfluenceEvent {
        event_id: "ev:amend_outage".to_owned(),
        covered_passages: BTreeSet::from(["p:omitted".to_owned()]),
        covering_atoms: vec![atom],
        covers_difference_event: true,
    }])
    .expect("tail cert");
    let s1_raw = reading::client::RecordedModelReply::encode_canonical_payload(
        &[
            ExactRat::new(7, 10).expect("0.7"),
            ExactRat::new(25, 100).expect("0.25"),
        ],
        ExactRat::new(5, 100).expect("0.05"),
    );
    let (pa_s1, _, _) = emit_one(AssertionContent::SystemOneReply {
        question_digest: Digest::of(b"q:bridge"),
        request_digest: Digest::of(b"req:bridge"),
        reply_digest: Digest::of(&s1_raw),
        deployment_id: "baseten".to_owned(),
        model_version: "bison-1".to_owned(),
        payload_bytes: s1_raw,
    });
    let (reply, tail_ub) = bridge
        .record_taped_reading_with_tail_certificate(&mut st_fwd, &pa_s1, &tail_cert)
        .expect("record taped reading with tail cert");
    assert_eq!(reply.probability_grid().len(), 2);
    assert_eq!(tail_ub, ExactRat::new(1, 20).expect("0.05"));
}

#[test]
fn semarb_zstar_v4_10k_markets_non_dilution_and_exact_i128_zero_drift() {
    use latent::state::{EntityMonoidContrib, InducedUniverseBank};

    let spec = ArchSpec {
        d_sem: 8,
        d_z: 8,
        d_g: 4,
        d_h: 8,
        d_act: 16,
        d_exog: 4,
        num_heads: 2,
        num_inducing: 4,
        max_hypotheses: 4,
    };

    // 1. Insert 10,000 orthogonal distractor markets + 1 aligned BTC-USD entity into InducedUniverseBank!
    let mut bank = InducedUniverseBank::empty(spec);
    let m_cnt = spec.num_inducing;
    let h_cnt = spec.num_heads;
    let d_z = spec.d_z;
    let d_head = d_z / h_cnt;
    let dyadic_cap = 16.0 * std::f64::consts::LN_2;
    let sqrt_dh = f64::from(latent::math::usize_to_f32(d_head)).sqrt();

    let make_contrib = |k_vec: [f64; 8], v_vec: [f64; 8]| -> EntityMonoidContrib {
        let mut num_scaled = vec![0i128; m_cnt * d_z];
        let mut den_scaled = vec![0i128; m_cnt * h_cnt];
        for h in 0..h_cnt {
            let hb = h * d_head;
            let mut sq = 0.0f64;
            for d in 0..d_head {
                sq += k_vec[hb + d] * k_vec[hb + d];
            }
            let inv_n = 1.0 / (sq + 1e-5).sqrt();
            for m in 0..m_cnt {
                // Sharp learned slot-0 norm `5.0` aligned to axis 0 (`raw = +10.0`, well inside `B = 16*ln(2)`)!
                let raw = if m == 0 {
                    sqrt_dh * 5.0 * k_vec[hb] * inv_n
                } else {
                    0.0
                };
                let logit = dyadic_cap * (raw / dyadic_cap).tanh();
                let w = logit.exp();
                den_scaled[m * h_cnt + h] = latent::math::f64_to_fixed_i128(w).expect("fixed");
                for d in 0..d_head {
                    num_scaled[m * d_z + hb + d] =
                        latent::math::f64_to_fixed_i128(w * v_vec[hb + d]).expect("fixed");
                }
            }
        }
        EntityMonoidContrib {
            num_scaled,
            den_scaled,
        }
    };

    // BTC-USD aligned along +axis 0 (`k = [+1, 0, 0, 0]` per head) -> `raw = +10.0`!
    let btc_subj = SubjectId::new("coinbase", "BTC-USD");
    let btc_c = make_contrib(
        [1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0],
        [7.5, -2.0, 1.0, 0.5, 7.5, -2.0, 1.0, 0.5],
    );
    bank.upsert_subject(btc_subj, btc_c.clone())
        .expect("upsert btc");

    // 10,000 unrelated/anti-aligned distractor markets (`k[0] = -0.5` orthogonal/negative)
    for i in 0..10_000usize {
        let ang = latent::math::usize_to_f32(i) * 0.0137;
        let k = [
            -0.5,
            f64::from(ang.cos()),
            f64::from(ang.sin()),
            0.25,
            -0.5,
            f64::from(ang.sin()),
            f64::from(ang.cos()),
            -0.25,
        ];
        let v = [
            f64::from(ang.sin()),
            0.1,
            -0.1,
            0.2,
            f64::from(ang.cos()),
            0.1,
            -0.1,
            0.2,
        ];
        bank.upsert_subject(
            SubjectId::new("distractor", format!("MKT-{i:05}")),
            make_contrib(k, v),
        )
        .expect("upsert distractor");
    }
    assert_eq!(bank.entity_count, 10_001);

    // BTC-USD MUST keep >90% of slot 0's stage-1 attention weight even among 10,000 distractors
    // (exact analytical share ≈ 0.9476 at norm 5.0 — >9,400x uniform 1/10001 and >500x fixed sqrt(d_h)!).
    let btc_share = bank
        .stage1_attention_share(&btc_c, None, None)
        .expect("stage1 share");
    assert!(
        btc_share[0] > 0.90,
        "Learned-sharpness InducedUniverseBank MUST NOT dilute across 10,000 distractors (got slot0 share = {})!",
        btc_share[0]
    );

    // 2. Extreme 2^32 dynamic-range (`w = 2^{+16}` vs `w = 2^{-16}`) 1,000-cycle zero-drift i128 proof!
    let mut drift_bank = InducedUniverseBank::empty(spec);
    let min_subj = SubjectId::new("tiny", "MIN-WEIGHT");
    let min_c = EntityMonoidContrib {
        num_scaled: vec![
            latent::math::f64_to_fixed_i128((1.0 / 65536.0) * 3.25).expect("min num");
            m_cnt * d_z
        ],
        den_scaled: vec![
            latent::math::f64_to_fixed_i128(1.0 / 65536.0).expect("min den");
            m_cnt * h_cnt
        ],
    };
    drift_bank
        .upsert_subject(min_subj, min_c.clone())
        .expect("insert min");
    let max_c = EntityMonoidContrib {
        num_scaled: vec![
            latent::math::f64_to_fixed_i128(65536.0 * -9.5).expect("max num");
            m_cnt * d_z
        ],
        den_scaled: vec![latent::math::f64_to_fixed_i128(65536.0).expect("max den"); m_cnt * h_cnt],
    };
    for cycle in 0..1_000usize {
        let sid = WriterScopedSourceId::new("churn", format!("BIG-{cycle}"), "v1");
        drift_bank
            .upsert_source(sid.clone(), max_c.clone())
            .expect("upsert max");
        drift_bank.remove_source(&sid).expect("remove max");
    }
    assert_eq!(drift_bank.entity_count, 1);
    assert_eq!(
        drift_bank.total_num, min_c.num_scaled,
        "Exact i128 monoid MUST have ZERO residual drift after 1,000 4.29B:1 cycles!"
    );
    assert_eq!(
        drift_bank.total_den, min_c.den_scaled,
        "Exact i128 monoid denominator MUST have ZERO residual drift!"
    );
}
