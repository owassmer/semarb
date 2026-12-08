//! Kernel-native contract, Gate Step 10, Gate §6.4 equivariance, 10k-scale, DBSP closure,
//! and Rust-vs-Metal-MLX parity suite for `rust/latent` (**`semarb-zstar-v5`**, 109 gauge-free
//! canonical tensors):
//!
//! 1. 109-tensor `WeightBundle` integrity, tamper refusal & LCF `AuthorizedActivation::verify_on`;
//! 2. Gate Step 10 (`verify_gate_step_10_on_engine`: Eq. 1–5 over real `LatentEngine` + failing
//!    stratum / unbridged controls);
//! 3. Gate §6.4 Renaming Equivariance by Construction across arbitrary opaque `EntityKey` &
//!    `ClockId` bijections (+ failing economic-value control);
//! 4. Minute-one signed algebraic leg incidence (`init_subject_with_legs`: exact leg-order
//!    invariance + signed long-short antisymmetry `+LegA - LegB` vs `-LegA + LegB`);
//! 5. `N = 10,000` distractor non-dilution (`> 90%` share vs `0.01%` uniform) + `1,000`-cycle
//!    exact `i128` 0-residual drift under `4.29B : 1` churn + exact $O(N \cdot M)$
//!    Chapman-Kolmogorov 2-hop learned-attention `discover` (zero cosine similarity!);
//! 6. Pure I/O-free DBSP `CorpusClosureBridge` cyclic invalidation, withdrawal & `Dataset`-sealed
//!    `OmittedInfluenceCertificate` workspace recording;
//! 7. Claim-order-permutation-equivariant FiLM `RecurrentReasoner` CEGIS & LCF-sealed
//!    `CheckedExactAnswer` / `CheckedAnswerEnclosure` governance;
//! 8. Live cryptographic & `< 1e-4` Rust-vs-Metal-MLX parity check against exported
//!    `model/artifacts/first_real_bundle/` (`semarb-zstar-v5` 109 tensors, incl. 2-leg
//!    `init_subject_with_legs`, unit-hypersphere `read.sem`, `read.time`, and FiLM reasoner!).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use codec::json::{parse_value, JsonValue};
use dataset::clock::{precision_ms, precision_ns, ClockBridge, ClockId, ClockInstant};
use dataset::coverage::CoverageClaimId;
use dataset::evaluator::{
    AssertionForce, AssertionPayload, DeskReaderRecord, EntryOrigin, EstablishedAssertion,
    EvaluatedPermittedQuery, PermittedAssertion, PermittedAssertionView, PermittedCensoring,
    PermittedCoverageSummary, PermittedFinality, PermittedSupport, PosingProposal, PosingRule,
    ProtocolObservation, ProvenanceStratum, RawRecordEvaluator, RecordEvaluation,
    RestrictedAssessor, ViewAttribution,
};
use dataset::fold::{Fold, PermittedTapeExporter};
use dataset::num_util::{int_from_i64, q_ratio_i128, q_to_ratio_string};
use dataset::objects::{
    AnswerType, AnswerValue, EntityKey, EntityKind, OpenPremise, PosingId, Query, QueryId,
    ValidTimeTarget, VersionRule,
};
use dataset::permission::InformationTerm;
use dataset::scoring::verify_pinsker_outer_radius;
use dataset::DatasetError;
use exact::amount::ScalarExpr;
use exact::decimal::Exponents;
use exact::description::{
    Additional, AssetFrom, BasisSlot, Binding, Code, CodeSlot, Condition, CountAt, CountSlot,
    Description, DigestAt, ExerciseTemplate, FlagAt, FlagSlot, Group, Instant as DescInstant,
    InstantAt, IssuerTemplate, KeeperTemplate, Key, KeyAt, LegSlots, Legs, LevelSlots, Levels,
    Made, Measure, NameSlot, NamedSlot, NumberAt, NumberSlot, Output, ParamSlot, Part,
    PartiesTemplate, Presence, ProvisionSlot, ReportTemplate, Shape, SideSlot, StatedDimension,
    TargetSlot, Template, TextSlot, UnitSlot, ValueSlot, VenueTemplate, VersionSlot,
    Written as DescWritten,
};
use exact::establish::{establish, Given};
use exact::fit::{fit, Fitted};
use exact::history::{FixBasis, Side};
use exact::instant::Precision;
use exact::num::{PosMag, PosQ, Q};
use exact::opt::Opt;
use exact::row::compile as compile_row;
use exact::text::Text as ExactText;
use exact::tree::{Member as TreeMember, Node as TreeNode};
use latent::bridge::CorpusClosureBridge;
use latent::bundle::{
    digest_hex, ArchSpec, AuthorizedActivation, WeightBundle, ARCHITECTURE_VERSION,
};
use latent::engine::{BoundSemanticBlocks, LatentEngine, SemanticBlockExtractor, TimelineEvent};
use latent::gate::{
    verify_gate_step_10_on_engine, EngineGateScenario, GateStep10Thresholds, GaugeTimelinePair,
};
use latent::math::{exact_q_to_f32, f64_to_fixed_i128, l2_distance};
use latent::query::{
    CheckedAnswerEnclosure, CheckedExactAnswer, CheckerVerdict, DeskMove, DiscoveryTrigger,
    GovernedAnswer, LatentAnswer, LatentQuery, ProposalKind, SemanticLabelCandidate,
};
use latent::state::{EntityMonoidContrib, LatentState, LegIncidence, WorkspaceFact};
use latent::LatentError;
use reading::client::RecordedModelReply;
use reading::closure::IncomingPushCoverage;
use reading::passage::{SourceStatus, SourceVersionBinding, WriterScopedSourceId};
use reading::tail::{OmittedInfluenceCertificate, OmittedInfluenceEvent, ProvenanceAtom};
use tape::directory::Appender;
use tape::record::{
    Carried, Cut, Digest, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What,
};

fn q(n: i128, d: u128) -> Q {
    q_ratio_i128(n, d).expect("valid Q")
}

fn small_spec() -> ArchSpec {
    ArchSpec {
        d_sem: 8,
        d_z: 16,
        d_g: 8,
        d_h: 16,
        d_act: 16,
        d_exog: 8,
        num_heads: 2,
        num_inducing: 4,
        max_hypotheses: 4,
    }
}

fn ek(reg: &[u8], code: &[u8]) -> EntityKey {
    EntityKey::opaque(EntityKind::VenueListing, reg.to_vec(), code.to_vec())
}

struct HashBlockExtractor {
    d_sem: usize,
}

impl SemanticBlockExtractor for HashBlockExtractor {
    fn encoder_digest(&self) -> Digest {
        Digest::of(b"hash-block-extractor-v5")
    }

    fn extract_blocks(&self, raw_bytes: &[u8]) -> Result<Vec<Vec<f32>>, LatentError> {
        let mut out = Vec::new();
        for chunk in raw_bytes.chunks(48) {
            let dig = Digest::of(chunk);
            let mut v = vec![0.0f32; self.d_sem];
            let mut norm_sq = 0.0f32;
            for (i, slot) in v.iter_mut().enumerate() {
                let b = dig.0[i % 32];
                let x = (f32::from(b) / 127.5) - 1.0;
                *slot = x;
                norm_sq += x * x;
            }
            let inv = 1.0 / norm_sq.sqrt().max(1e-6);
            for slot in &mut v {
                *slot *= inv;
            }
            out.push(v);
        }
        if out.is_empty() {
            out.push(vec![0.0f32; self.d_sem]);
        }
        Ok(out)
    }
}

/// Deterministic test evaluator sealing real `PermittedAssertion`s through `dataset::Fold`!
struct LatentTestEval {
    items: BTreeMap<u64, EstablishedAssertion>,
}

impl RawRecordEvaluator for LatentTestEval {
    fn version_digest(&self) -> Digest {
        Digest::of(b"latent-test-eval-v5")
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        _stream: Option<&Opened>,
        _cut_after: Cut,
    ) -> Result<RecordEvaluation, DatasetError> {
        match self.items.get(&record.seq.0) {
            Some(a) => Ok(RecordEvaluation::What(vec![a.clone()])),
            None => Ok(RecordEvaluation::What(Vec::new())),
        }
    }
}

struct SimplePosingRule;
impl PosingRule for SimplePosingRule {
    fn rule_id(&self) -> &str {
        "latent_test_posing"
    }
    fn rule_version(&self) -> &str {
        "v5"
    }
    fn rule_digest(&self) -> Digest {
        Digest::of(b"latent-test-posing-v5")
    }
    fn propose_posings(
        &self,
        view: &PermittedAssertionView<'_>,
        next_id: &mut u64,
    ) -> Result<Vec<PosingProposal>, DatasetError> {
        let mut out = Vec::new();
        for a in view.newly_visible() {
            if let AssertionPayload::DeskReader(DeskReaderRecord::Scalar(
                AnswerValue::GradedRational { .. },
            )) = a.payload()
            {
                let pid = *next_id;
                *next_id += 1;
                out.push(PosingProposal {
                    id: PosingId(pid),
                    query: Query {
                        id: QueryId(pid),
                        schema_kind: "BinarySettlement".to_owned(),
                        entities: vec![a.entity().clone()],
                        answer_type: AnswerType::Boolean,
                        target: ValidTimeTarget::Determination {
                            horizon_end: None,
                            authority_namespace: "kalshi".to_owned(),
                        },
                    },
                    version_rule: VersionRule::FixedAtInputCut,
                    posing_rule_id: self.rule_id().to_owned(),
                    posing_rule_version: self.rule_version().to_owned(),
                    desk_action: None,
                });
            }
        }
        Ok(out)
    }
}

struct SimpleAssessor;
impl RestrictedAssessor for SimpleAssessor {
    fn assessor_digest(&self) -> Digest {
        Digest::of(b"latent-test-assessor-v5")
    }
    fn assess_posing(
        &self,
        posing: &PosingProposal,
        _step: u64,
        view: &PermittedAssertionView<'_>,
        _cov: &PermittedCoverageSummary,
    ) -> Result<EvaluatedPermittedQuery, DatasetError> {
        let target = &posing.query.entities[0];
        for a in view.entries() {
            if a.entity() == target && a.force() == AssertionForce::Constitutive {
                if let AssertionPayload::DeskReader(DeskReaderRecord::Scalar(
                    AnswerValue::Boolean(val),
                )) = a.payload()
                {
                    return Ok(EvaluatedPermittedQuery {
                        support: PermittedSupport::Established {
                            value: AnswerValue::Boolean(*val),
                            finality: PermittedFinality::Final {
                                authority_rule: "test.constitutive".to_owned(),
                                finality_projected_indices: vec![a.projected_index()],
                            },
                        },
                        censoring: PermittedCensoring::Uncensored,
                        coverage_refs: Vec::new(),
                        evidence_projected_indices: vec![a.projected_index()],
                        authority_lineage: vec!["kalshi".to_owned()],
                    });
                }
            }
        }
        Ok(EvaluatedPermittedQuery {
            support: PermittedSupport::Enclosure {
                lower: Some(q(2, 10)),
                upper: Some(q(8, 10)),
                compatible_values: None,
                open_premises: vec![OpenPremise {
                    premise: "open".to_owned(),
                    job: "await".to_owned(),
                }],
            },
            censoring: PermittedCensoring::RightCensored {
                prior_absence_evidence: None,
                still_due_horizon: None,
            },
            coverage_refs: Vec::new(),
            evidence_projected_indices: Vec::new(),
            authority_lineage: vec!["kalshi".to_owned()],
        })
    }
}

fn seal_assertions_via_fold(
    specs: Vec<(
        EntityKey,
        AssertionForce,
        ProvenanceStratum,
        Option<ClockInstant>,
        AssertionPayload,
    )>,
) -> (Vec<PermittedAssertion>, dataset::objects::Dataset, Cut) {
    let mut map = BTreeMap::new();
    for (idx, (entity, force, stratum, valid_time, payload)) in specs.into_iter().enumerate() {
        let seq = u64::try_from(idx + 2).expect("fits u64");
        map.insert(
            seq,
            EstablishedAssertion {
                record_seq: Seq(seq),
                origin: EntryOrigin {
                    valid_time,
                    row_id: format!("row_{seq}"),
                    row_version: "v5".to_owned(),
                    stratum,
                    lineage: vec!["test".to_owned()],
                    party: None,
                },
                view: ViewAttribution {
                    force,
                    usable_from_cut: Seq(seq + 1),
                    releases_condition: None,
                },
                entity,
                payload,
                occurrence_id: None,
                revises: None,
                arrival: None,
            },
        );
    }
    let count = map.len();
    let eval = LatentTestEval { items: map };
    let mut fold = Fold::unrestricted(&eval, &SimpleAssessor, &SimplePosingRule);
    let r0 = Record {
        seq: Seq(0),
        at: Stamp {
            wall_ns: 1_000_000_000,
            monotonic_ns: 100,
        },
        what: What::Began(Run {
            process: 42,
            monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
            identity: Identity::AtReceipt {
                host: "h".to_owned(),
                boot: "b".to_owned(),
                binary: Digest::of(b"bin"),
            },
        }),
    };
    let r1 = Record {
        seq: Seq(1),
        at: Stamp {
            wall_ns: 2_000_000_000,
            monotonic_ns: 200,
        },
        what: What::Opened(Opened {
            run: RunId(Seq(0)),
            origin: "kalshi".to_owned(),
            channel: "ws/v2".to_owned(),
            carried: Carried::Unstated,
        }),
    };
    fold.step_record(&r0).expect("r0");
    fold.step_record(&r1).expect("r1");
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let seq = u64::try_from(idx + 2).expect("fits u64");
        let rec = Record {
            seq: Seq(seq),
            at: Stamp {
                wall_ns: (seq + 1) * 1_000_000_000,
                monotonic_ns: (seq + 1) * 1_000,
            },
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: 1,
                    bytes: format!("ev-{seq}").into_bytes(),
                },
            },
        };
        let batch = fold.step_record_transition(&rec).expect("step");
        out.extend(batch.newly_visible);
    }
    let cut = fold.cut();
    (out, fold.dataset().clone(), cut)
}

#[test]
fn weight_bundle_109_tensor_integrity_tamper_refusal_and_lcf_authorized_activation() {
    let spec = small_spec();
    assert_eq!(spec.expected_tensors().len(), 109);
    let bundle = WeightBundle::deterministic_init(
        spec,
        "v5-contract-model",
        Digest::of(b"eval-v5"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v5"),
        777,
    )
    .expect("init");
    assert_eq!(bundle.manifest().architecture_version, ARCHITECTURE_VERSION);
    assert_eq!(bundle.manifest().tensors.len(), 109);

    let (json_bytes, bin_bytes) = bundle.to_json_and_bytes();
    let loaded = WeightBundle::load_and_verify(&json_bytes, &bin_bytes).expect("roundtrip load");
    assert_eq!(loaded.bundle_digest(), bundle.bundle_digest());

    // Failing control: 1-bit tamper in weights.bin MUST be refused!
    let mut bad_bin = bin_bytes.clone();
    bad_bin[0] ^= 0x01;
    assert!(WeightBundle::load_and_verify(&json_bytes, &bad_bin).is_err());

    // Failing control: 1-byte tamper in manifest bundle_digest MUST be refused!
    let bad_json = String::from_utf8(json_bytes.clone())
        .expect("utf8")
        .replace(
            &digest_hex(bundle.bundle_digest()),
            &digest_hex(Digest::of(b"forged")),
        )
        .into_bytes();
    assert!(WeightBundle::load_and_verify(&bad_json, &bin_bytes).is_err());

    // LCF `AuthorizedActivation::verify_on`: succeeds ONLY on constitutive recorded authorization!
    let (_, ds, cut) = seal_assertions_via_fold(vec![(
        EntityKey::opaque(EntityKind::Desk, b"desk", b"auth"),
        AssertionForce::Constitutive,
        ProvenanceStratum::CorpusDecl,
        None,
        AssertionPayload::DeskReader(DeskReaderRecord::WeightActivationAuthorization {
            bundle_digest: bundle.bundle_digest(),
            authorized_scope: "prod_v5".to_owned(),
            authorization_digest: Digest::of(b"sig-v5"),
        }),
    )]);
    let act = AuthorizedActivation::verify_on(&loaded, Seq(2), cut, &ds).expect("auth ok");
    let eng = LatentEngine::authorized(loaded.clone(), act).expect("authorized engine");
    assert_eq!(eng.bundle().bundle_digest(), bundle.bundle_digest());

    // Failing controls: What::Began (Seq(0)), unrecorded Seq(1), or mismatched bundle MUST fail!
    assert!(AuthorizedActivation::verify_on(&loaded, Seq(0), cut, &ds).is_err());
    assert!(AuthorizedActivation::verify_on(&loaded, Seq(1), cut, &ds).is_err());
    let other_bundle = WeightBundle::deterministic_init(
        spec,
        "other-model",
        Digest::of(b"eval-v5"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v5"),
        999,
    )
    .expect("other");
    assert!(AuthorizedActivation::verify_on(&other_bundle, Seq(2), cut, &ds).is_err());
}

#[test]
fn gate_step_10_real_engine_equivariance_faithfulness_bisim_gauge_and_non_disturbing_reads() {
    let spec = small_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "v5-gate10",
        Digest::of(b"eval-v5"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v5"),
        2026,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);
    let extractor = HashBlockExtractor { d_sem: spec.d_sem };

    let raw_rule_a =
        b"Rule A: contract pays $1.00 iff BTC closes above 90,000 USD at expiry.".to_vec();
    let raw_rule_b = b"Rule B: contract voids at $0.00 on exchange trading halt.".to_vec();
    let b_a = BoundSemanticBlocks::extract_deterministic(&extractor, &raw_rule_a).expect("ba");
    let b_b = BoundSemanticBlocks::extract_deterministic(&extractor, &raw_rule_b).expect("bb");
    let src_a = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "rule_a", "v1"),
        payload_digest: Digest::of(&raw_rule_a),
        valid_from: None,
        valid_until: None,
        precedence: 1,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let src_b = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "rule_b", "v1"),
        payload_digest: Digest::of(&raw_rule_b),
        valid_from: None,
        valid_until: None,
        precedence: 2,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };

    let clk_a = ClockId::ExactClock {
        registry: b"kalshi".to_vec(),
        code: b"utc_a".to_vec(),
    };
    let clk_b = ClockId::ExactClock {
        registry: b"kalshi".to_vec(),
        code: b"utc_b".to_vec(),
    };
    let bridge_ab = ClockBridge {
        from_clock: clk_a.clone(),
        to_clock: clk_b.clone(),
        min_offset_ns: int_from_i64(5_000_000_000),
        max_offset_ns: int_from_i64(5_000_000_000),
        evidence_seqs: vec![Seq(1)],
    };

    let subj_a = ek(b"kalshi", b"BTC-90K");
    let subj_b = ek(b"kalshi", b"BTC-VOID");
    let t1_a = ClockInstant::new(clk_a.clone(), int_from_i64(10_000_000_000), precision_ns());
    let t2_a = ClockInstant::new(clk_a.clone(), int_from_i64(12_000_000_000), precision_ns());
    let t1_b = ClockInstant::new(clk_b.clone(), int_from_i64(15_000_000_000), precision_ns());
    let t2_b = ClockInstant::new(clk_b.clone(), int_from_i64(17_000_000_000), precision_ns());

    let (pa_eq, _, _) = seal_assertions_via_fold(vec![
        (
            subj_a.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::RecordObs,
            Some(t1_a.clone()),
            AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::GradedRational {
                value: q(60, 100),
                unit: "usd".to_owned(),
            })),
        ),
        (
            subj_a.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::RecordObs,
            Some(t2_a.clone()),
            AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::GradedRational {
                value: q(72, 100),
                unit: "usd".to_owned(),
            })),
        ),
    ]);
    let (pa_shifted, _, _) = seal_assertions_via_fold(vec![
        (
            subj_a.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::RecordObs,
            Some(t1_b),
            AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::GradedRational {
                value: q(60, 100),
                unit: "usd".to_owned(),
            })),
        ),
        (
            subj_a.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::RecordObs,
            Some(t2_b),
            AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::GradedRational {
                value: q(72, 100),
                unit: "usd".to_owned(),
            })),
        ),
    ]);
    let (pa_low, _, _) = seal_assertions_via_fold(vec![(
        subj_a.clone(),
        AssertionForce::Constitutive,
        ProvenanceStratum::RecordObs,
        Some(t1_a),
        AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::GradedRational {
            value: q(15, 100),
            unit: "usd".to_owned(),
        })),
    )]);

    let tl_high = vec![
        TimelineEvent::SourceAdmission {
            binding: Box::new(src_a.clone()),
            raw_bytes: raw_rule_a.clone(),
            bound_blocks: b_a.clone(),
        },
        TimelineEvent::SubjectSourceLink {
            subject: subj_a.clone(),
            source_id: src_a.id.clone(),
        },
        TimelineEvent::Assertion(Box::new(pa_eq[0].clone())),
        TimelineEvent::Assertion(Box::new(pa_eq[1].clone())),
    ];
    let tl_shifted = vec![
        TimelineEvent::SourceAdmission {
            binding: Box::new(src_a.clone()),
            raw_bytes: raw_rule_a.clone(),
            bound_blocks: b_a.clone(),
        },
        TimelineEvent::SubjectSourceLink {
            subject: subj_a.clone(),
            source_id: src_a.id.clone(),
        },
        TimelineEvent::Assertion(Box::new(pa_shifted[0].clone())),
        TimelineEvent::Assertion(Box::new(pa_shifted[1].clone())),
    ];
    let tl_low = vec![
        TimelineEvent::SourceAdmission {
            binding: Box::new(src_b.clone()),
            raw_bytes: raw_rule_b.clone(),
            bound_blocks: b_b.clone(),
        },
        TimelineEvent::SubjectSourceLink {
            subject: subj_a.clone(),
            source_id: src_b.id.clone(),
        },
        TimelineEvent::Assertion(Box::new(pa_low[0].clone())),
    ];

    let full_st = engine
        .assimilate_view(
            &InformationTerm::Unrestricted,
            &PermittedCoverageSummary::default(),
            std::slice::from_ref(&bridge_ab),
            &tl_high,
            4,
            Digest::of(b"gate10-full"),
        )
        .expect("full_st");
    let probe_q = LatentQuery::CredalDistribution {
        scope_id: "gate10".to_owned(),
        subject: subj_a.clone(),
        kl_certificate: None,
        trajectory_certificate: None,
    };
    let open_enc = CheckedAnswerEnclosure::unbounded_open(4, Digest::of(b"gate10-full"));
    let rr = engine
        .read(&full_st, &probe_q, None, &open_enc)
        .expect("probe read");
    let LatentAnswer::CredalProbability {
        point_p_yes: target_p,
        ..
    } = rr.raw_learned
    else {
        panic!("expected CredalProbability probe answer");
    };

    let scenario = EngineGateScenario {
        term: InformationTerm::Unrestricted,
        initial_coverage: PermittedCoverageSummary::default(),
        initial_bridges: vec![bridge_ab.clone()],
        equivariance_timeline: tl_high.clone(),
        equivariance_final_step: 4,
        equivariance_final_digest: Digest::of(b"gate10-full"),
        faithfulness_probes: vec![(probe_q, target_p)],
        bisim_histories: vec![
            ("high".to_owned(), tl_high.clone(), q(75, 100)),
            ("low".to_owned(), tl_low, q(20, 100)),
        ],
        gauge_timelines: vec![GaugeTimelinePair {
            label: "bridged_clock_shift".to_owned(),
            timeline_a: tl_high,
            timeline_b: tl_shifted,
            bridges: vec![bridge_ab],
        }],
        corpus_admissions: vec![(src_a.clone(), raw_rule_a, b_a), (src_b, raw_rule_b, b_b)],
        minute_one_probe: (subj_b, src_a.id),
    };
    let thresholds = GateStep10Thresholds {
        scope_name: "v5-gate10".to_owned(),
        tol_equiv: q(1, 10_000),
        tol_faith: q(1, 10_000),
        delta_same: q(1, 1_000),
        tol_val: q(1, 100),
        margin_val: q(25, 100),
        margin_z: q(1, 100),
        tol_gauge: q(1, 10_000),
    };
    let rep = verify_gate_step_10_on_engine(&engine, &thresholds, &scenario).expect("gate10");
    assert!(rep.all_passed, "Gate Step 10 failed: {:?}", rep.failures);
    assert!(rep.eq1_passed);
    assert!(rep.eq2_passed);
    assert!(rep.eq3_sufficiency_passed);
    assert!(rep.eq3_consequential_separation_passed);
    assert!(rep.eq3_gauge_collapse_passed);
    assert!(rep.eq4_corpus_perm_invariant);
    assert!(rep.eq4_minute_one_init_nonzero);
    assert!(rep.eq5_bytes_recoverable);
    assert!(rep.eq5_read_non_disturbing);

    // Failing control: illegal QueryHyp -> RecordObs provenance flow MUST be refused!
    let mut ws = full_st.workspace.clone();
    assert!(ws
        .insert_checked(WorkspaceFact {
            fact_id: "illegal_leak".to_owned(),
            stratum: ProvenanceStratum::RecordObs,
            payload_digest: Digest::of(b"hyp"),
            source_strata: vec![ProvenanceStratum::QueryHyp],
        })
        .is_err());
}

#[test]
fn gate64_renaming_equivariance_by_construction_and_failing_economic_control() {
    let spec = small_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "v5-gate64",
        Digest::of(b"eval-v5"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v5"),
        4242,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);
    let extractor = HashBlockExtractor { d_sem: spec.d_sem };

    let raw_rule = b"Governing settlement text: $1.00 iff index >= strike.".to_vec();
    let bound = BoundSemanticBlocks::extract_deterministic(&extractor, &raw_rule).expect("bound");

    // Run identical economics under two completely different opaque name bijections!
    let run_with_names = |reg: &[u8], code_a: &[u8], code_b: &[u8], code_c: &[u8], val: Q| {
        let src = SourceVersionBinding {
            id: WriterScopedSourceId::new("auth", "rule", "v1"),
            payload_digest: Digest::of(&raw_rule),
            valid_from: None,
            valid_until: None,
            precedence: 1,
            status: SourceStatus::Active,
            extraction_ref: None,
            licensed_dependencies: Vec::new(),
        };
        let clk = ClockId::ExactClock {
            registry: reg.to_vec(),
            code: code_a.to_vec(),
        };
        let sa = ek(reg, code_a);
        let sb = ek(reg, code_b);
        let sc = ek(reg, code_c);
        let t1 = ClockInstant::new(clk.clone(), int_from_i64(5_000_000_000), precision_ms());
        let t2 = ClockInstant::new(clk, int_from_i64(8_000_000_000), precision_ms());
        let (pas, _, _) = seal_assertions_via_fold(vec![
            (
                sa.clone(),
                AssertionForce::Constitutive,
                ProvenanceStratum::RecordObs,
                Some(t1),
                AssertionPayload::DeskReader(DeskReaderRecord::Scalar(
                    AnswerValue::GradedRational {
                        value: val,
                        unit: "usd".to_owned(),
                    },
                )),
            ),
            (
                sb.clone(),
                AssertionForce::Constitutive,
                ProvenanceStratum::NormConseq,
                Some(t2),
                AssertionPayload::DeskReader(DeskReaderRecord::ExactCoreVerdict {
                    proposal_digest: Digest::of(b"prop"),
                    scope_id: "scope".to_owned(),
                    established: false,
                    verified_lower_bound: Some(Q::zero()),
                    verified_upper_bound: Some(Q::one()),
                    witness_world_id: Some("w0".to_owned()),
                    witness_payout_vector: vec![Q::zero(), Q::one()],
                }),
            ),
        ]);
        let tl = vec![
            TimelineEvent::SourceAdmission {
                binding: Box::new(src.clone()),
                raw_bytes: raw_rule.clone(),
                bound_blocks: bound.clone(),
            },
            TimelineEvent::SubjectSourceLink {
                subject: sa.clone(),
                source_id: src.id.clone(),
            },
            TimelineEvent::Assertion(Box::new(pas[0].clone())),
            TimelineEvent::Assertion(Box::new(pas[1].clone())),
            TimelineEvent::SubjectLegIncidenceLink {
                subject: sc.clone(),
                governing_source: Some(src.id),
                legs: vec![
                    LegIncidence {
                        leg_entity: sa.clone(),
                        sign: 1.0,
                        log1p_ratio: 2.0f32.ln(),
                    },
                    LegIncidence {
                        leg_entity: sb.clone(),
                        sign: -1.0,
                        log1p_ratio: 1.5f32.ln(),
                    },
                ],
            },
        ];
        let st = engine
            .assimilate_view(
                &InformationTerm::Unrestricted,
                &PermittedCoverageSummary::default(),
                &[],
                &tl,
                5,
                Digest::of(b"g64"),
            )
            .expect("assimilate");
        let enc = CheckedAnswerEnclosure::unbounded_open(5, Digest::of(b"g64"));
        let ans_c = engine
            .read(
                &st,
                &LatentQuery::CredalDistribution {
                    scope_id: "s".to_owned(),
                    subject: sc.clone(),
                    kl_certificate: None,
                    trajectory_certificate: None,
                },
                None,
                &enc,
            )
            .expect("read c");
        let z_a = st.streams.subjects[&sa].latent.clone();
        let z_c = st.streams.subjects[&sc].latent.clone();
        (z_a, z_c, st.streams.market_factor, ans_c.governed)
    };

    let (za_1, zc_1, g_1, ans_1) = run_with_names(
        b"kalshi",
        b"KXBTC-90K",
        b"KXBTC-95K",
        b"COMBO-1",
        q(65, 100),
    );
    let (za_2, zc_2, g_2, ans_2) = run_with_names(
        b"opaque_reg_99",
        b"x9_alpha",
        b"y7_beta",
        b"z3_gamma",
        q(65, 100),
    );
    assert_eq!(
        za_1, za_2,
        "Gate §6.4 renaming MUST leave subject latent bit-identical!"
    );
    assert_eq!(
        zc_1, zc_2,
        "Gate §6.4 renaming MUST leave 2-leg combo latent bit-identical!"
    );
    assert_eq!(
        g_1, g_2,
        "Gate §6.4 renaming MUST leave market_factor bit-identical!"
    );
    assert_eq!(
        ans_1, ans_2,
        "Gate §6.4 renaming MUST leave GovernedAnswer bit-identical!"
    );

    // Failing economic control: changing economic value 65/100 -> 20/100 MUST move latents & answers!
    let (za_diff, zc_diff, _, ans_diff) = run_with_names(
        b"kalshi",
        b"KXBTC-90K",
        b"KXBTC-95K",
        b"COMBO-1",
        q(20, 100),
    );
    assert!(l2_distance(&za_1, &za_diff).expect("l2") > 1e-3);
    assert!(l2_distance(&zc_1, &zc_diff).expect("l2") > 1e-4);
    assert_ne!(ans_1, ans_diff);
}

#[test]
fn minute_one_signed_algebraic_leg_incidence_antisymmetry_and_leg_order_invariance() {
    let spec = small_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "v5-legs",
        Digest::of(b"eval-v5"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v5"),
        31415,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);

    let extractor = HashBlockExtractor { d_sem: spec.d_sem };
    let raw_a = b"Leg A: pays $1.00 iff BTC closes above 90,000 USD on Friday.".to_vec();
    let raw_b =
        b"Leg B: pays $1.00 iff BTC closes above 95,000 USD on Friday; voids on halt.".to_vec();
    let b_a = BoundSemanticBlocks::extract_deterministic(&extractor, &raw_a).expect("ba");
    let b_b = BoundSemanticBlocks::extract_deterministic(&extractor, &raw_b).expect("bb");
    let src_a = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "leg_a_rule", "v1"),
        payload_digest: Digest::of(&raw_a),
        valid_from: None,
        valid_until: None,
        precedence: 1,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let src_b = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "leg_b_rule", "v1"),
        payload_digest: Digest::of(&raw_b),
        valid_from: None,
        valid_until: None,
        precedence: 1,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };

    let leg_a = ek(b"kalshi", b"LEG-A");
    let leg_b = ek(b"kalshi", b"LEG-B");
    let (pas, _, _) = seal_assertions_via_fold(vec![
        (
            leg_a.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::RecordObs,
            None,
            AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::GradedRational {
                value: q(85, 100),
                unit: "usd".to_owned(),
            })),
        ),
        (
            leg_b.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::NormConseq,
            None,
            AssertionPayload::DeskReader(DeskReaderRecord::ExactCoreVerdict {
                proposal_digest: Digest::of(b"refute_b"),
                scope_id: "scope_b".to_owned(),
                established: false,
                verified_lower_bound: Some(Q::zero()),
                verified_upper_bound: Some(q(1, 10)),
                witness_world_id: Some("w_void".to_owned()),
                witness_payout_vector: vec![Q::zero(), Q::one()],
            }),
        ),
    ]);
    let mut base = engine
        .assimilate_view(
            &InformationTerm::Unrestricted,
            &PermittedCoverageSummary::default(),
            &[],
            &[
                TimelineEvent::SourceAdmission {
                    binding: Box::new(src_a.clone()),
                    raw_bytes: raw_a,
                    bound_blocks: b_a,
                },
                TimelineEvent::SourceAdmission {
                    binding: Box::new(src_b.clone()),
                    raw_bytes: raw_b,
                    bound_blocks: b_b,
                },
                TimelineEvent::SubjectSourceLink {
                    subject: leg_a.clone(),
                    source_id: src_a.id,
                },
                TimelineEvent::SubjectSourceLink {
                    subject: leg_b.clone(),
                    source_id: src_b.id,
                },
                TimelineEvent::Assertion(Box::new(pas[0].clone())),
                TimelineEvent::Assertion(Box::new(pas[1].clone())),
            ],
            6,
            Digest::of(b"legs-base"),
        )
        .expect("base");

    let combo_pos = ek(b"kalshi", b"SPREAD-AB");
    let combo_perm = ek(b"kalshi", b"SPREAD-BA-PERM");
    let combo_flip = ek(b"kalshi", b"SPREAD-FLIP");
    let combo_empty = ek(b"kalshi", b"SPREAD-EMPTY");

    let mut st_pos = base.clone();
    engine
        .init_subject_with_legs(
            &mut st_pos,
            combo_pos.clone(),
            None,
            vec![
                LegIncidence {
                    leg_entity: leg_a.clone(),
                    sign: 1.0,
                    log1p_ratio: 2.0f32.ln(),
                },
                LegIncidence {
                    leg_entity: leg_b.clone(),
                    sign: -1.0,
                    log1p_ratio: 2.0f32.ln(),
                },
            ],
        )
        .expect("pos");

    let mut st_perm = base.clone();
    engine
        .init_subject_with_legs(
            &mut st_perm,
            combo_perm.clone(),
            None,
            vec![
                LegIncidence {
                    leg_entity: leg_b.clone(),
                    sign: -1.0,
                    log1p_ratio: 2.0f32.ln(),
                },
                LegIncidence {
                    leg_entity: leg_a.clone(),
                    sign: 1.0,
                    log1p_ratio: 2.0f32.ln(),
                },
            ],
        )
        .expect("perm");

    let mut st_flip = base.clone();
    engine
        .init_subject_with_legs(
            &mut st_flip,
            combo_flip.clone(),
            None,
            vec![
                LegIncidence {
                    leg_entity: leg_a,
                    sign: -1.0,
                    log1p_ratio: 2.0f32.ln(),
                },
                LegIncidence {
                    leg_entity: leg_b,
                    sign: 1.0,
                    log1p_ratio: 2.0f32.ln(),
                },
            ],
        )
        .expect("flip");

    engine
        .init_subject_with_legs(&mut base, combo_empty.clone(), None, Vec::new())
        .expect("empty");

    let z_pos = &st_pos.streams.subjects[&combo_pos].latent;
    let z_perm = &st_perm.streams.subjects[&combo_perm].latent;
    let z_flip = &st_flip.streams.subjects[&combo_flip].latent;
    let z_empty = &base.streams.subjects[&combo_empty].latent;

    let d_perm = l2_distance(z_pos, z_perm).expect("l2");
    let d_flip = l2_distance(z_pos, z_flip).expect("l2");
    let d_empty = l2_distance(z_pos, z_empty).expect("l2");
    assert!(
        d_perm < 1e-6,
        "leg-order permutation MUST leave minute-one combo latent invariant (got {d_perm})!"
    );
    assert!(
        d_flip > 1e-3,
        "signed leg-exposure flip (+A - B vs -A + B) MUST separate minute-one combo latent (got {d_flip})!"
    );
    assert!(
        d_empty > 1e-3,
        "live constituent legs MUST move minute-one combo latent vs empty legs (got {d_empty})!"
    );
}

#[test]
fn induced_universe_bank_10k_markets_non_dilution_exact_i128_zero_drift_and_ck_discover() {
    let spec = small_spec();
    let mut state = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");

    // 1. Exact `N = 10,000` distractor non-dilution under `B = 16 ln 2` (2^16 vs 2^-16 = 4.29B : 1)!
    let m_cnt = spec.num_inducing;
    let h_cnt = spec.num_heads;
    let d_z = spec.d_z;
    let w_hi = f64_to_fixed_i128(65_536.0).expect("2^16");
    let w_lo = f64_to_fixed_i128(1.0 / 65_536.0).expect("2^-16");

    let make_contrib = |is_signal: bool| -> EntityMonoidContrib {
        let mut num = vec![0i128; m_cnt * d_z];
        let mut den = vec![w_lo; m_cnt * h_cnt];
        if is_signal {
            for v in den.iter_mut().take(h_cnt) {
                *v = w_hi;
            }
            for v in num.iter_mut().take(d_z) {
                *v = w_hi;
            }
        }
        EntityMonoidContrib {
            num_scaled: num,
            den_scaled: den,
        }
    };

    let btc_key = ek(b"coinbase", b"BTC-USD");
    let btc_c = make_contrib(true);
    state
        .induced_bank
        .upsert_subject(btc_key.clone(), btc_c.clone())
        .expect("up btc");
    for i in 0u32..10_000 {
        let dk = ek(b"distractor", &i.to_le_bytes());
        state
            .induced_bank
            .upsert_subject(dk, make_contrib(false))
            .expect("up dist");
    }
    let shares = state
        .induced_bank
        .stage1_attention_share(&btc_c, None, None)
        .expect("share");
    assert!(
        shares[0] > 0.90,
        "BTC signal MUST retain > 90% slot-0 share across 10,000 distractors (got {:.4})!",
        shares[0]
    );

    // 2. 1,000-cycle add/update/remove churn under 4.29B : 1 -> EXACT `0` `i128` residual!
    let mut churn = LatentState::empty(spec, InformationTerm::Unrestricted).expect("churn");
    let src_id = WriterScopedSourceId::new("kalshi", "churn_src", "v1");
    for step in 0u32..1_000 {
        churn
            .induced_bank
            .upsert_source(src_id.clone(), make_contrib(step % 2 == 0))
            .expect("up churn");
        churn.induced_bank.remove_source(&src_id).expect("rm churn");
    }
    assert_eq!(churn.induced_bank.entity_count, 0);
    assert!(churn.induced_bank.total_num.iter().all(|&x| x == 0));
    assert!(churn.induced_bank.total_den.iter().all(|&x| x == 0));

    // 3. Exact O(N * M) Chapman-Kolmogorov 2-hop learned-attention `discover` across all 3 triggers!
    let bundle = WeightBundle::deterministic_init(
        spec,
        "v5-discover",
        Digest::of(b"eval-v5"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v5"),
        5150,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);
    let extractor = HashBlockExtractor { d_sem: spec.d_sem };
    let raw = b"BTC 15m strike settlement terms.".to_vec();
    let bound = BoundSemanticBlocks::extract_deterministic(&extractor, &raw).expect("b");
    let binding = SourceVersionBinding {
        id: WriterScopedSourceId::new("kalshi", "btc_terms", "v1"),
        payload_digest: Digest::of(&raw),
        valid_from: None,
        valid_until: None,
        precedence: 1,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let s1 = ek(b"kalshi", b"BTC-15M-1");
    let s2 = ek(b"kalshi", b"BTC-15M-2");
    let mut ds_state = LatentState::empty(spec, InformationTerm::Unrestricted).expect("ds");
    engine
        .admit_source_bound(&mut ds_state, binding.clone(), raw, bound)
        .expect("admit");
    engine
        .init_subject_from_meaning(&mut ds_state, s1.clone(), &binding.id)
        .expect("init s1");
    engine
        .init_subject_from_meaning(&mut ds_state, s2.clone(), &binding.id)
        .expect("init s2");

    let sc_new = engine
        .discover(
            &ds_state,
            &DiscoveryTrigger::NewListing {
                listing: s1.clone(),
                governing_source: binding.id.clone(),
                terms: Vec::new(),
            },
        )
        .expect("discover new");
    assert!(!sc_new.is_empty() && sc_new[0].subjects.contains(&s2));
    let sc_src = engine
        .discover(
            &ds_state,
            &DiscoveryTrigger::SourceArrival {
                version: binding.id,
            },
        )
        .expect("discover src");
    assert!(!sc_src.is_empty() && sc_src[0].subjects.contains(&s1));
    let sc_joint = engine
        .discover(
            &ds_state,
            &DiscoveryTrigger::JointUniverse {
                focus: vec![s1, s2],
            },
        )
        .expect("discover joint");
    assert_eq!(sc_joint.len(), 1);
}

#[test]
fn corpus_closure_bridge_cyclic_invalidation_withdrawal_and_sealed_tail_certificate() {
    let spec = small_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "v5-bridge",
        Digest::of(b"eval-v5"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v5"),
        8080,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);
    let extractor = HashBlockExtractor { d_sem: spec.d_sem };
    let mut state = LatentState::empty(spec, InformationTerm::Unrestricted).expect("empty");

    let cov = IncomingPushCoverage::Covered {
        governing_authorities: BTreeSet::from(["kalshi".to_owned()]),
        coverage_claim_ids: vec![CoverageClaimId(1)],
        permitted_step: 1,
    };
    let mut bridge = CorpusClosureBridge::new(cov);
    let base_id = WriterScopedSourceId::new("kalshi", "base", "v1");
    let amend_id = WriterScopedSourceId::new("kalshi", "amend", "v1");
    let indep_id = WriterScopedSourceId::new("kalshi", "indep", "v1");

    let subj_dep = ek(b"kalshi", b"DEP");
    let subj_indep = ek(b"kalshi", b"INDEP");

    for (sid, txt) in [
        (&base_id, b"Base contract terms.".as_slice()),
        (&indep_id, b"Unrelated contract terms.".as_slice()),
    ] {
        let b = SourceVersionBinding {
            id: sid.clone(),
            payload_digest: Digest::of(txt),
            valid_from: None,
            valid_until: None,
            precedence: 1,
            status: SourceStatus::Active,
            extraction_ref: None,
            licensed_dependencies: Vec::new(),
        };
        let blk = BoundSemanticBlocks::extract_deterministic(&extractor, txt).expect("blk");
        let _ = bridge
            .propagate_source_admission(&engine, &mut state, b, txt.to_vec(), blk, &[], &[])
            .expect("admit");
    }
    bridge.register_subject_roots(subj_dep.clone(), vec![base_id.clone()]);
    bridge.register_subject_roots(subj_indep.clone(), vec![indep_id]);

    // External push amendment `amend_id -> base_id` invalidates ONLY `subj_dep`, preserving `subj_indep`!
    let amend_txt = b"Emergency push amendment overriding base settlement.";
    let amend_bind = SourceVersionBinding {
        id: amend_id.clone(),
        payload_digest: Digest::of(amend_txt),
        valid_from: None,
        valid_until: None,
        precedence: 2,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let amend_blk = BoundSemanticBlocks::extract_deterministic(&extractor, amend_txt).expect("ab");
    let (_, rep_push) = bridge
        .propagate_source_admission(
            &engine,
            &mut state,
            amend_bind,
            amend_txt.to_vec(),
            amend_blk,
            &[],
            &[(amend_id.clone(), base_id)],
        )
        .expect("push admit");
    assert!(rep_push.invalidated_subjects.contains(&subj_dep));
    assert!(rep_push.preserved_subjects.contains(&subj_indep));

    // Source withdrawal removes from `InducedUniverseBank` and invalidates ONLY `subj_dep`!
    let count_before = state.induced_bank.entity_count;
    let rep_wd = bridge
        .propagate_source_withdrawal(&mut state, &amend_id, 5, "retracted")
        .expect("withdraw");
    assert_eq!(state.induced_bank.entity_count, count_before - 1);
    assert!(rep_wd.invalidated_subjects.contains(&subj_dep));
    assert!(rep_wd.preserved_subjects.contains(&subj_indep));

    // Record taped `S1RPLY02` SystemOneReply + Dataset-sealed `OmittedInfluenceCertificate`!
    let payload_bytes =
        RecordedModelReply::encode_canonical_payload(&[q(80, 100), q(15, 100)], &q(5, 100));
    let (pas, ds, cut) = seal_assertions_via_fold(vec![
        (
            subj_dep.clone(),
            AssertionForce::Reportive,
            ProvenanceStratum::NormConseq,
            None,
            AssertionPayload::DeskReader(DeskReaderRecord::SystemOneReply {
                question_digest: Digest::of(b"q_dep"),
                request_digest: Digest::of(b"req_dep"),
                reply_digest: Digest::of(&payload_bytes),
                deployment_id: "bison-prod".to_owned(),
                model_version: "bison-1".to_owned(),
                payload_bytes,
            }),
        ),
        (
            subj_dep,
            AssertionForce::Constitutive,
            ProvenanceStratum::NormConseq,
            None,
            AssertionPayload::DeskReader(DeskReaderRecord::LawFamilyAtomBound {
                atom_id: "unseen_amendment".to_owned(),
                law_family_digest: Digest::of(b"law-v5"),
                max_prob_in_admitted_family: q(2, 100),
            }),
        ),
    ]);
    let atom = ProvenanceAtom::verified_on(&ds, Seq(3), cut).expect("atom");
    let tail_cert = OmittedInfluenceCertificate::new(vec![OmittedInfluenceEvent {
        event_id: "ev-tail".to_owned(),
        covers_difference_event: true,
        covered_passages: BTreeSet::from(["clause:9".to_owned()]),
        covering_atoms: vec![atom],
    }])
    .expect("tail cert");
    let (reply, bound_q) = bridge
        .record_taped_reading_with_tail_certificate(&mut state, &pas[0], &tail_cert)
        .expect("record reading");
    assert_eq!(reply.probability_grid().len(), 2);
    assert!(
        bound_q == q(2, 100),
        "tail bound mismatch: {}",
        q_to_ratio_string(&bound_q)
    );
}

#[test]
fn recurrent_reasoner_film_cegis_permutation_equivariance_and_governed_enclosure() {
    let spec = small_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "v5-reason",
        Digest::of(b"eval-v5"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v5"),
        6283,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);

    let sa = ek(b"kalshi", b"CLAIM-A");
    let sb = ek(b"kalshi", b"CLAIM-B");
    let (pas, _, _) = seal_assertions_via_fold(vec![
        (
            sa.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::RecordObs,
            None,
            AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::GradedRational {
                value: q(60, 100),
                unit: "usd".to_owned(),
            })),
        ),
        (
            sb.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::RecordObs,
            None,
            AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::GradedRational {
                value: q(35, 100),
                unit: "usd".to_owned(),
            })),
        ),
        (
            sa.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::RecordObs,
            None,
            AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::Boolean(true))),
        ),
    ]);
    let state = engine
        .assimilate_view(
            &InformationTerm::Unrestricted,
            &PermittedCoverageSummary::default(),
            &[],
            &[
                TimelineEvent::Assertion(Box::new(pas[0].clone())),
                TimelineEvent::Assertion(Box::new(pas[1].clone())),
            ],
            2,
            Digest::of(b"reas-st"),
        )
        .expect("state");

    // 1. FiLM claim-order permutation equivariance: `[A, B]` payouts == swapped `[B, A]` payouts!
    let reas = engine.reasoner();
    let c_ab = reas
        .joint_cash_correspondence(&state, "sc", &[sa.clone(), sb.clone()])
        .expect("c_ab");
    let c_ba = reas
        .joint_cash_correspondence(&state, "sc", &[sb.clone(), sa.clone()])
        .expect("c_ba");
    assert_eq!(
        c_ab.admissible_completions.len(),
        c_ba.admissible_completions.len()
    );
    for (wab, wba) in c_ab
        .admissible_completions
        .iter()
        .zip(c_ba.admissible_completions.iter())
    {
        assert!(wab.payout_vector[0] == wba.payout_vector[1]);
        assert!(wab.payout_vector[1] == wba.payout_vector[0]);
    }

    // 2. CEGIS step with `CheckerVerdict::Refuted` records witness & moves hypothesis weights!
    let q_scope = LatentQuery::CashCompletion {
        scope_id: "sc".to_owned(),
        subjects: vec![sa.clone(), sb.clone()],
    };
    let r0 = reas.init(&state, &q_scope).expect("r0");
    let w0 = r0.hypothesis_weights().expect("w0");
    let r1 = reas
        .step(
            &state,
            &q_scope,
            r0,
            Some(&CheckerVerdict::Refuted {
                witness_id: "w_void".to_owned(),
                violated_claim: "non_exhaustive".to_owned(),
                witness_payout_vector: vec![Q::zero(), Q::zero()],
                witness_digest: Digest::of(b"w_void"),
            }),
            5,
        )
        .expect("r1");
    let w1 = r1.hypothesis_weights().expect("w1");
    assert_eq!(r1.step_index, 1);
    assert!(r1.hypotheses[0]
        .refuted_witnesses
        .contains(&"w_void".to_owned()));
    assert_ne!(w0, w1);

    // 3. Unified meta-agency `FundedVoI` across `DeskMove` variants!
    let mv_val = engine
        .move_value(
            &state,
            &DeskMove::VerifyWithExact {
                scope_id: "sc".to_owned(),
                subjects: vec![sa.clone(), sb],
                proposal_kind: ProposalKind::PrimalAndDual,
                compute_cost_usd: q(1, 100),
            },
        )
        .expect("mv_val");
    assert!(exact_q_to_f32(&mv_val).expect("f32").is_finite());

    // 4. LCF-sealed `CheckedExactAnswer::from_established_assessment` overrides raw learned answer!
    let eval = LatentTestEval {
        items: BTreeMap::from([
            (
                2,
                EstablishedAssertion {
                    record_seq: Seq(2),
                    origin: EntryOrigin {
                        valid_time: None,
                        row_id: "px".to_owned(),
                        row_version: "v5".to_owned(),
                        stratum: ProvenanceStratum::RecordObs,
                        lineage: vec!["kalshi".to_owned()],
                        party: None,
                    },
                    view: ViewAttribution {
                        force: AssertionForce::Constitutive,
                        usable_from_cut: Seq(3),
                        releases_condition: None,
                    },
                    entity: sa.clone(),
                    payload: AssertionPayload::DeskReader(DeskReaderRecord::Scalar(
                        AnswerValue::GradedRational {
                            value: q(60, 100),
                            unit: "usd".to_owned(),
                        },
                    )),
                    occurrence_id: None,
                    revises: None,
                    arrival: None,
                },
            ),
            (
                3,
                EstablishedAssertion {
                    record_seq: Seq(3),
                    origin: EntryOrigin {
                        valid_time: None,
                        row_id: "settle".to_owned(),
                        row_version: "v5".to_owned(),
                        stratum: ProvenanceStratum::RecordObs,
                        lineage: vec!["kalshi".to_owned()],
                        party: None,
                    },
                    view: ViewAttribution {
                        force: AssertionForce::Constitutive,
                        usable_from_cut: Seq(4),
                        releases_condition: None,
                    },
                    entity: sa.clone(),
                    payload: AssertionPayload::DeskReader(DeskReaderRecord::Scalar(
                        AnswerValue::Boolean(true),
                    )),
                    occurrence_id: None,
                    revises: None,
                    arrival: None,
                },
            ),
        ]),
    };
    let mut fold = Fold::unrestricted(&eval, &SimpleAssessor, &SimplePosingRule);
    fold.step_record(&Record {
        seq: Seq(0),
        at: Stamp {
            wall_ns: 1,
            monotonic_ns: 1,
        },
        what: What::Began(Run {
            process: 1,
            monotonic_clock: "M".to_owned(),
            identity: Identity::AtReceipt {
                host: "h".to_owned(),
                boot: "b".to_owned(),
                binary: Digest::of(b"bin"),
            },
        }),
    })
    .expect("r0");
    fold.step_record(&Record {
        seq: Seq(1),
        at: Stamp {
            wall_ns: 2,
            monotonic_ns: 2,
        },
        what: What::Opened(Opened {
            run: RunId(Seq(0)),
            origin: "kalshi".to_owned(),
            channel: "ws".to_owned(),
            carried: Carried::Unstated,
        }),
    })
    .expect("r1");
    let b_pose = fold
        .step_record_transition(&Record {
            seq: Seq(2),
            at: Stamp {
                wall_ns: 3,
                monotonic_ns: 3,
            },
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: 1,
                    bytes: b"px".to_vec(),
                },
            },
        })
        .expect("r2");
    let pid = b_pose.new_posings[0].id;
    let _ = fold
        .assess_at_current_cut(pid, None, None)
        .expect("open assmt");
    let open_cut = fold.cut();
    fold.step_record(&Record {
        seq: Seq(3),
        at: Stamp {
            wall_ns: 4,
            monotonic_ns: 4,
        },
        what: What::Received {
            stream: StreamId(Seq(1)),
            frame: Frame {
                kind: 1,
                bytes: b"settle".to_vec(),
            },
        },
    })
    .expect("r3");
    let _ = fold
        .assess_at_current_cut(pid, None, None)
        .expect("final assmt");
    let final_cut = fold.cut();

    let q_bool = LatentQuery::ScalarLeaf {
        question_id: "q_bool".to_owned(),
        subject: sa,
        answer_type: AnswerType::Boolean,
    };
    let checked_exact = CheckedExactAnswer::from_established_assessment(
        fold.dataset(),
        pid,
        final_cut,
        &q_bool,
        state.permitted_step,
        state.projection_digest,
    )
    .expect("checked exact");
    // Failing control: open_cut is Enclosure, NOT Established -> MUST refuse CheckedExactAnswer!
    assert!(CheckedExactAnswer::from_established_assessment(
        fold.dataset(),
        pid,
        open_cut,
        &q_bool,
        state.permitted_step,
        state.projection_digest,
    )
    .is_err());

    let enc = CheckedAnswerEnclosure::unbounded_open(state.permitted_step, state.projection_digest);
    let res = engine
        .read(&state, &q_bool, Some(checked_exact), &enc)
        .expect("governed read");
    assert_eq!(
        res.governed,
        GovernedAnswer::Exact(LatentAnswer::Scalar(AnswerValue::Boolean(true)))
    );
}

#[test]
fn verify_exported_mlx_bundle_parity_if_present() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("rust/")
        .parent()
        .expect("repo root");
    let bundle_dir = repo_root.join("model/artifacts/first_real_bundle");
    let manifest_path = bundle_dir.join("manifest.json");
    let weights_path = bundle_dir.join("weights.bin");
    let probe_path = bundle_dir.join("parity_probe.json");
    if !manifest_path.exists() || !weights_path.exists() || !probe_path.exists() {
        return;
    }

    let manifest_bytes = fs::read(&manifest_path).expect("read manifest.json");
    let weights_bytes = fs::read(&weights_path).expect("read weights.bin");
    let bundle = WeightBundle::load_and_verify(&manifest_bytes, &weights_bytes)
        .expect("Rust WeightBundle::load_and_verify MUST pass on exported v5 bundle");
    assert_eq!(bundle.manifest().architecture_version, ARCHITECTURE_VERSION);
    assert_eq!(bundle.manifest().tensors.len(), 109);

    // Verify any embedded observation-verified KL certificate satisfies exact Pinsker!
    for cal in &bundle.manifest().calibration {
        if let Some(ref kl) = cal.kl_certificate {
            assert!(kl.is_observation_verified());
            assert!(verify_pinsker_outer_radius(&Q::one(), kl.kl_radius_upper_rho()).expect("pk"));
        }
    }

    let probe_bytes = fs::read(&probe_path).expect("read parity_probe.json");
    let root = parse_value(&probe_bytes).expect("parse parity_probe.json");
    let JsonValue::Object(obj) = root else {
        panic!("parity_probe.json root must be object");
    };
    let read_f32_vec = |key: &str| -> Vec<f32> {
        let Some(JsonValue::Array(arr)) = obj.get(key) else {
            panic!("missing or non-array {key}");
        };
        arr.iter()
            .map(|v| {
                let JsonValue::Number(n) = v else {
                    panic!("expected number in {key}");
                };
                n.raw_token().parse::<f32>().expect("f32")
            })
            .collect()
    };
    let read_f32 = |key: &str| -> f32 {
        let Some(JsonValue::Number(n)) = obj.get(key) else {
            panic!("missing or non-number {key}");
        };
        n.raw_token().parse::<f32>().expect("f32")
    };

    let probe_block = read_f32_vec("semantic_block");
    let exp_src_z = read_f32_vec("expected_src_vec_z");
    let exp_init_p = read_f32("expected_init_p_yes");
    let exp_step_p = read_f32("expected_stepped_p_yes");
    let exp_combo_p = read_f32("expected_combo_m1_p_yes");
    let exp_sem_probs = read_f32_vec("expected_sem_probs");
    let exp_time_secs = read_f32("expected_time_horizon_secs");
    let exp_film = read_f32_vec("expected_film_world_payouts");
    let Some(JsonValue::Array(label_rows)) = obj.get("semantic_label_blocks") else {
        panic!("missing semantic_label_blocks array");
    };
    let label_blocks: Vec<Vec<f32>> = label_rows
        .iter()
        .map(|row| {
            let JsonValue::Array(vals) = row else {
                panic!("expected array in semantic_label_blocks");
            };
            vals.iter()
                .map(|v| {
                    let JsonValue::Number(n) = v else {
                        panic!("expected f32 in semantic_label_blocks");
                    };
                    n.raw_token().parse::<f32>().expect("f32")
                })
                .collect()
        })
        .collect();

    struct FixedBlockExtractor(Vec<f32>);
    impl SemanticBlockExtractor for FixedBlockExtractor {
        fn encoder_digest(&self) -> Digest {
            Digest::of(b"parity-fixed-block-v5")
        }
        fn extract_blocks(&self, _raw: &[u8]) -> Result<Vec<Vec<f32>>, LatentError> {
            Ok(vec![self.0.clone()])
        }
    }

    let engine = LatentEngine::for_off_path_evaluation(bundle.clone());
    let mut state =
        LatentState::empty(bundle.spec(), bundle.information_term().clone()).expect("empty");
    let raw_doc = b"parity_doc_v5".to_vec();
    let src_id = WriterScopedSourceId::new("parity", "doc", "v1");
    let binding = SourceVersionBinding {
        id: src_id.clone(),
        payload_digest: Digest::of(&raw_doc),
        valid_from: None,
        valid_until: None,
        precedence: 1,
        status: SourceStatus::Active,
        extraction_ref: None,
        licensed_dependencies: Vec::new(),
    };
    let bound =
        BoundSemanticBlocks::extract_deterministic(&FixedBlockExtractor(probe_block), &raw_doc)
            .expect("bound");
    engine
        .admit_source_bound(&mut state, binding, raw_doc, bound)
        .expect("admit");
    let actual_src_z = &state.corpus.encoded[&src_id].vec_z;
    assert!(
        l2_distance(actual_src_z, &exp_src_z).expect("l2") < 1e-4,
        "src.* Rust-vs-MLX parity exceeded 1e-4!"
    );

    // 1. Minute-one init of `subj_a`!
    let subj_a = ek(b"parity", b"subj_a");
    engine
        .init_subject_from_meaning(&mut state, subj_a.clone(), &src_id)
        .expect("init subj_a");
    let enc0 =
        CheckedAnswerEnclosure::unbounded_open(state.permitted_step, state.projection_digest);
    let init_rr = engine
        .read(
            &state,
            &LatentQuery::CredalDistribution {
                scope_id: "parity".to_owned(),
                subject: subj_a.clone(),
                kl_certificate: None,
                trajectory_certificate: None,
            },
            None,
            &enc0,
        )
        .expect("read init");
    let LatentAnswer::CredalProbability { point_p_yes, .. } = init_rr.raw_learned else {
        panic!("expected CredalProbability for init_rr");
    };
    let init_p = exact_q_to_f32(&point_p_yes).expect("f32");
    assert!(
        (init_p - exp_init_p).abs() < 1e-4,
        "init_p Rust ({init_p}) != MLX ({exp_init_p})"
    );

    // 2. Step `subj_a` with `DeskReader::Scalar(65/100)` + `DeskReader::ExactCoreVerdict`!
    let (pas, _, _) = seal_assertions_via_fold(vec![
        (
            subj_a.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::RecordObs,
            None,
            AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::GradedRational {
                value: q(65, 100),
                unit: "usd".to_owned(),
            })),
        ),
        (
            subj_a.clone(),
            AssertionForce::Constitutive,
            ProvenanceStratum::NormConseq,
            None,
            AssertionPayload::DeskReader(DeskReaderRecord::ExactCoreVerdict {
                proposal_digest: Digest([0u8; 32]),
                scope_id: "parity_scope".to_owned(),
                established: false,
                verified_lower_bound: Some(Q::zero()),
                verified_upper_bound: Some(Q::one()),
                witness_world_id: Some("w_refute".to_owned()),
                witness_payout_vector: vec![Q::zero(), Q::one()],
            }),
        ),
    ]);
    let empty_cov = PermittedCoverageSummary::default();
    engine
        .step_assertion(&mut state, &pas[0], &empty_cov, &[])
        .expect("step scalar");
    let enc1 =
        CheckedAnswerEnclosure::unbounded_open(state.permitted_step, state.projection_digest);
    let step_rr = engine
        .read(
            &state,
            &LatentQuery::CredalDistribution {
                scope_id: "parity".to_owned(),
                subject: subj_a.clone(),
                kl_certificate: None,
                trajectory_certificate: None,
            },
            None,
            &enc1,
        )
        .expect("read stepped");
    let LatentAnswer::CredalProbability { point_p_yes, .. } = step_rr.raw_learned else {
        panic!("expected CredalProbability for step_rr");
    };
    let step_p = exact_q_to_f32(&point_p_yes).expect("f32");
    assert!(
        (step_p - exp_step_p).abs() < 1e-4,
        "stepped_p Rust ({step_p}) != MLX ({exp_step_p})"
    );

    // 5. Semantic distribution, time horizon & FiLM reasoner right after step 1 (matching Python!).
    let cands: Vec<SemanticLabelCandidate> = label_blocks
        .into_iter()
        .enumerate()
        .map(|(i, blk)| SemanticLabelCandidate {
            label: format!("L{i}"),
            semantic_blocks: vec![blk],
        })
        .collect();
    let sem_dist = engine
        .score_semantic_distribution(&state, &subj_a, &cands)
        .expect("sem dist");
    for ((_, pq), &exp_p) in sem_dist.iter().zip(exp_sem_probs.iter()) {
        let pf = exact_q_to_f32(pq).expect("f32");
        assert!(
            (pf - exp_p).abs() < 1e-4,
            "read.sem Rust ({pf}) != MLX ({exp_p})"
        );
    }
    let time_secs = engine
        .subject_time_horizon_secs(&state, &subj_a)
        .expect("time");
    assert!(
        (time_secs - exp_time_secs).abs() < 1e-3 * exp_time_secs.abs().max(1.0),
        "read.time Rust ({time_secs}) != MLX ({exp_time_secs})"
    );
    let corr = engine
        .reasoner()
        .joint_cash_correspondence(&state, "parity", std::slice::from_ref(&subj_a))
        .expect("film");
    assert_eq!(corr.admissible_completions.len(), exp_film.len());
    for (w, &exp_w) in corr.admissible_completions.iter().zip(exp_film.iter()) {
        let wf = exact_q_to_f32(&w.payout_vector[0]).expect("f32");
        assert!(
            (wf - exp_w).abs() < 1e-4,
            "FiLM reasoner Rust ({wf}) != MLX ({exp_w})"
        );
    }

    // 3 & 4. Step `ExactCoreVerdict` -> 2-leg `init_subject_with_legs` (`subj_a +1*ln(2), subj_b -1*ln(1.5)`)!
    engine
        .step_assertion(&mut state, &pas[1], &empty_cov, &[])
        .expect("step verdict");
    let subj_b = ek(b"parity", b"subj_b");
    let combo_c = ek(b"parity", b"combo_c");
    engine
        .init_subject_with_legs(
            &mut state,
            combo_c.clone(),
            None,
            vec![
                LegIncidence {
                    leg_entity: subj_a,
                    sign: 1.0,
                    log1p_ratio: 2.0f32.ln(),
                },
                LegIncidence {
                    leg_entity: subj_b,
                    sign: -1.0,
                    log1p_ratio: 1.5f32.ln(),
                },
            ],
        )
        .expect("init combo");
    let enc2 =
        CheckedAnswerEnclosure::unbounded_open(state.permitted_step, state.projection_digest);
    let combo_rr = engine
        .read(
            &state,
            &LatentQuery::CredalDistribution {
                scope_id: "parity".to_owned(),
                subject: combo_c,
                kl_certificate: None,
                trajectory_certificate: None,
            },
            None,
            &enc2,
        )
        .expect("read combo");
    let LatentAnswer::CredalProbability { point_p_yes, .. } = combo_rr.raw_learned else {
        panic!("expected CredalProbability for combo_rr");
    };
    let combo_p = exact_q_to_f32(&point_p_yes).expect("f32");
    assert!(
        (combo_p - exp_combo_p).abs() < 1e-4,
        "2-leg combo_m1_p Rust ({combo_p}) != MLX ({exp_combo_p})"
    );
}

// =================================================================================================
// 9. LIVE Kernel-Minted `exact::history::Occurrence` End-to-End Integration in `rust/latent`:
//    All 6 Templated Mechanisms (`compile` -> `fit` -> `establish` -> `Fold` -> `LatentEngine`)
//    + Gate §6.4 Renaming & `$1`/`1c` Unit-Rescaling Equivariance Directly on Real Kernel
//    `Occurrence`s + Failing Controls (ZERO feature flags, ZERO manual Cut!)
// =================================================================================================

fn kt(s: &str) -> ExactText {
    ExactText::from_bytes(s.as_bytes())
}

fn kn_text(s: &str) -> TreeNode {
    TreeNode::Text { bytes: kt(s) }
}

fn kn_num(s: &str) -> TreeNode {
    TreeNode::Number { bytes: kt(s) }
}

fn kn_obj(members: Vec<(&str, TreeNode)>) -> TreeNode {
    TreeNode::Object {
        members: members
            .into_iter()
            .map(|(k, v)| TreeMember {
                key: kt(k),
                value: v,
            })
            .collect(),
    }
}

fn kn_arr(items: Vec<TreeNode>) -> TreeNode {
    TreeNode::Array { items }
}

fn ks_obj(members: Vec<Part>) -> Shape {
    Shape::Object {
        members,
        additional: Additional::Absent,
    }
}

fn ks_always(k: &str, shape: Shape) -> Part {
    Part::Of {
        key: kt(k),
        presence: Presence::Always,
        shape,
    }
}

fn ks_tok(read: Binding) -> Shape {
    Shape::Token {
        read,
        also: Vec::new(),
        unsaid: Opt::None,
    }
}

fn ks_key(reg: &str) -> Shape {
    ks_tok(Binding::Key {
        registry: kt(reg),
        written: DescWritten::Text,
    })
}

fn ks_num_scaled(measure: Measure, scale: PosQ) -> Shape {
    ks_tok(Binding::Number {
        written: DescWritten::Text,
        exponents: Exponents::None,
        scale,
        measure,
    })
}

fn ks_num(measure: Measure) -> Shape {
    ks_num_scaled(measure, PosQ::one())
}

fn ks_num_count() -> Shape {
    ks_tok(Binding::Number {
        written: DescWritten::Number,
        exponents: Exponents::None,
        scale: PosQ::one(),
        measure: Measure::Stated {
            numerator: StatedDimension::Count,
            denominator: Opt::None,
        },
    })
}

fn ks_code(reg: &str, code: &str) -> Code {
    Code {
        registry: kt(reg),
        code: kt(code),
    }
}

fn ks_stated(reg: &str, code: &str) -> NameSlot {
    NameSlot::Stated {
        code: ks_code(reg, code),
    }
}

fn ks_the_num(out: usize, at: usize) -> NumberSlot {
    NumberSlot {
        inputs: vec![NumberAt { out, at }],
        expr: ScalarExpr::Input { name: 0 },
    }
}

fn ks_unit_asset(reg: &str, code: &str) -> UnitSlot {
    UnitSlot {
        numerator: StatedDimension::Asset {
            asset: AssetFrom::Stated {
                asset: ks_code(reg, code),
            },
        },
        denominator: Opt::None,
    }
}

fn ks_sec_instant(clock_reg: &str, clock_code: &str, num_at: usize) -> DescInstant {
    let sec = Precision::of(PosMag::from_u64(1_000_000_000).expect("1s > 0"));
    DescInstant {
        clock: ks_code(clock_reg, clock_code),
        precision: sec.clone(),
        made: Made::Count {
            count: NumberAt { out: 0, at: num_at },
            step: sec,
        },
    }
}

fn ks_mint(desc: Description, frame: &TreeNode) -> Vec<Given> {
    let row = compile_row(desc).expect("description compiles");
    match fit(&row, frame) {
        Fitted::As { scope } => establish(&row, &scope).entries,
        Fitted::Not { place } => panic!("frame not as described at depth {}", place.len()),
    }
}

struct GivenSeqEvaluator {
    items: BTreeMap<u64, Result<Given, (String, String)>>,
}

impl RawRecordEvaluator for GivenSeqEvaluator {
    fn version_digest(&self) -> Digest {
        Digest::of(b"latent-live-kernel-eval-v5")
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        stream: Option<&Opened>,
        cut_after: Cut,
    ) -> Result<RecordEvaluation, DatasetError> {
        let Some(item) = self.items.get(&record.seq.0) else {
            return Ok(RecordEvaluation::What(Vec::new()));
        };
        match item {
            Ok(given) => {
                let valid_time = match &given.valid {
                    Opt::Some { value } => Some(ClockInstant::from_utc(value)),
                    Opt::None => None,
                };
                let lineage = match stream {
                    Some(o) => vec![o.origin.clone(), o.channel.clone()],
                    None => vec!["kernel".to_owned()],
                };
                Ok(RecordEvaluation::What(vec![
                    EstablishedAssertion::from_world_occurrence(
                        record.seq,
                        EntryOrigin {
                            valid_time,
                            row_id: "kernel.live".to_owned(),
                            row_version: "7e873af".to_owned(),
                            stratum: ProvenanceStratum::RecordObs,
                            lineage,
                            party: None,
                        },
                        ViewAttribution {
                            force: AssertionForce::Constitutive,
                            usable_from_cut: cut_after.next,
                            releases_condition: None,
                        },
                        given.occurrence.clone(),
                        None,
                    ),
                ]))
            }
            Err((of, place)) => Ok(RecordEvaluation::NotAsDescribed {
                of: of.clone(),
                place: place.clone(),
            }),
        }
    }
}

fn run_given_sequence_through_tape_and_engine(
    engine: &LatentEngine,
    givens: Vec<Result<Given, (String, String)>>,
    tag: &str,
) -> LatentState {
    let dir = std::env::temp_dir().join(format!(
        "semarb_latent_live_kernel_{tag}_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    let mut app = Appender::open(&dir, 3, 1 << 20).expect("open appender");
    let st = |s: u64| Stamp {
        wall_ns: s * 1_000_000_000,
        monotonic_ns: s * 1_000,
    };
    let s0 = app
        .append(
            st(10),
            &What::Began(Run {
                process: 42,
                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                identity: Identity::AtReceipt {
                    host: "h".to_owned(),
                    boot: "b".to_owned(),
                    binary: Digest::of(b"bin"),
                },
            }),
        )
        .expect("began");
    let s1 = app
        .append(
            st(11),
            &What::Opened(Opened {
                run: RunId(s0),
                origin: "kalshi".to_owned(),
                channel: "ws/v2:live".to_owned(),
                carried: Carried::Connection {
                    transport: "wss".to_owned(),
                    endpoint: "wss://kalshi.test/v2".to_owned(),
                },
            }),
        )
        .expect("opened");
    let mut map = BTreeMap::new();
    for (idx, item) in givens.into_iter().enumerate() {
        let t = 12 + u64::try_from(idx).expect("fits u64");
        let seq = app
            .append(
                st(t),
                &What::Received {
                    stream: StreamId(s1),
                    frame: Frame {
                        kind: 1,
                        bytes: format!("rec-{idx}").into_bytes(),
                    },
                },
            )
            .expect("append");
        map.insert(seq.0, item);
    }
    let _ = app.mark(st(1000)).expect("mark");
    drop(app);

    let eval = GivenSeqEvaluator { items: map };
    let fold = Fold::unrestricted(&eval, &SimpleAssessor, &SimplePosingRule);
    let mut exporter = PermittedTapeExporter::open(fold, &dir);
    let mut state = LatentState::empty(engine.bundle().spec(), InformationTerm::Unrestricted)
        .expect("empty state");
    while let Some(batch) = exporter.next_transition().expect("step") {
        engine
            .step_view_delta(&mut state, &batch)
            .expect("engine step");
    }
    let _ = fs::remove_dir_all(&dir);
    state
}

fn single_subject_latent(state: &LatentState) -> Vec<f32> {
    assert_eq!(
        state.streams.subjects.len(),
        1,
        "expected exactly one subject in single-entity control"
    );
    state
        .streams
        .subjects
        .values()
        .next()
        .expect("one subject")
        .latent
        .clone()
}

#[test]
fn live_kernel_minted_occurrences_all_six_mechanisms_and_gate64_equivariance_in_rust() {
    let spec = small_spec();
    let bundle = WeightBundle::deterministic_init(
        spec,
        "v5-live-kernel-rust",
        Digest::of(b"eval-live"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-live"),
        20261207,
    )
    .expect("bundle");
    let engine = LatentEngine::for_off_path_evaluation(bundle);

    let root_key = |reg: &str, at: usize| Key {
        registry: kt(reg),
        first: KeyAt { out: 0, at },
        more: Vec::new(),
        at: Opt::None,
        seq: Opt::None,
    };

    // 1. Live end-to-end execution of ALL 6 templated mechanisms + NotAsDescribed through
    //    `Appender` -> `PermittedTapeExporter` -> `Fold` -> `LatentEngine::step_view_delta`!
    let mut all_givens: Vec<Result<Given, (String, String)>> = Vec::new();

    // Publisher (Number + Code + Instant)
    let pub_desc = Description {
        message: Group {
            shape: ks_obj(vec![
                ks_always("id", ks_key("pub.id")),
                ks_always("px", ks_num(Measure::SubjectPrice)),
                ks_always("st", ks_key("pub.st")),
                ks_always("ts", ks_num_count()),
                ks_always("fut", ks_num_count()),
            ]),
            instants: vec![
                ks_sec_instant("clk", "pub", 1),
                ks_sec_instant("clk", "pub", 2),
            ],
        },
        outputs: vec![
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("pub.n", 0),
                valid: Opt::Some {
                    value: InstantAt { out: 0, at: 0 },
                },
                written: Template::Publisher {
                    party: ks_stated("party", "cb"),
                    quantity: ks_stated("qty", "BTC"),
                    entry: ReportTemplate::Number {
                        value: ks_the_num(0, 0),
                        in_unit: ks_unit_asset("asset", "USD"),
                        revises: Opt::None,
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("pub.c", 0),
                valid: Opt::Some {
                    value: InstantAt { out: 0, at: 0 },
                },
                written: Template::Publisher {
                    party: ks_stated("party", "ms"),
                    quantity: ks_stated("qty", "state"),
                    entry: ReportTemplate::Code {
                        code: CodeSlot::At {
                            key: KeyAt { out: 0, at: 1 },
                        },
                        revises: Opt::None,
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("pub.i", 0),
                valid: Opt::Some {
                    value: InstantAt { out: 0, at: 0 },
                },
                written: Template::Publisher {
                    party: ks_stated("party", "sched"),
                    quantity: ks_stated("qty", "exp"),
                    entry: ReportTemplate::Instant {
                        at: InstantAt { out: 0, at: 1 },
                        revises: Opt::None,
                    },
                },
            },
        ],
    };
    let pub_frame = kn_obj(vec![
        ("id", kn_text("r1")),
        ("px", kn_text("90000.5")),
        ("st", kn_text("scheduled")),
        ("ts", kn_num("1798070400")),
        ("fut", kn_num("1798070430")),
    ]);
    for g in ks_mint(pub_desc, &pub_frame) {
        all_givens.push(Ok(g));
    }

    // Power (Fix + Halt + Amend)
    let power_desc = Description {
        message: Group {
            shape: ks_obj(vec![
                ks_always("mkt", ks_key("kalshi.mkt")),
                ks_always("v", ks_num(Measure::SubjectPrice)),
                ks_always("h", ks_tok(Binding::Flag)),
            ]),
            instants: Vec::new(),
        },
        outputs: vec![
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("pw.fix", 0),
                valid: Opt::None,
                written: Template::Power {
                    agreement: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    provision: ProvisionSlot {
                        source: ks_stated("src", "rules"),
                        locator: TextSlot::Stated {
                            stated: kt("7.1"),
                        },
                    },
                    entry: ExerciseTemplate::Fix {
                        value: ks_the_num(0, 0),
                        in_unit: ks_unit_asset("asset", "USD"),
                        basis: BasisSlot::Stated {
                            basis: FixBasis::Nominal,
                        },
                        preliminary: Opt::Some {
                            value: FlagSlot::Stated { flag: false },
                        },
                        revises: Opt::None,
                        result_label: Opt::None,
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("pw.halt", 0),
                valid: Opt::None,
                written: Template::Power {
                    agreement: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    provision: ProvisionSlot {
                        source: ks_stated("src", "rules"),
                        locator: TextSlot::Stated {
                            stated: kt("8.1"),
                        },
                    },
                    entry: ExerciseTemplate::Halt {
                        halted: FlagSlot::At {
                            flag: FlagAt { out: 0, at: 0 },
                        },
                    },
                },
            },
        ],
    };
    for g in ks_mint(
        power_desc,
        &kn_obj(vec![
            ("mkt", kn_text("KXBTC")),
            ("v", kn_text("1.00")),
            ("h", TreeNode::Flag { value: true }),
        ]),
    ) {
        all_givens.push(Ok(g));
    }

    // Venue (BookSnapshot, LevelNow, LevelChange, RowInserted, RowDeleted, Trade, Fill, InterestStep, ListingTerms, Attestation)
    let lvl_g = Group {
        shape: Shape::Tuple {
            parts: vec![
                ks_num(Measure::SubjectPrice),
                ks_num(Measure::SubjectQuantity),
            ],
        },
        instants: Vec::new(),
    };
    let venue_desc = Description {
        message: Group {
            shape: ks_obj(vec![
                ks_always("mkt", ks_key("kalshi.mkt")),
                ks_always("tid", ks_key("kalshi.tr")),
                ks_always("px", ks_num(Measure::SubjectPrice)),
                ks_always("qty", ks_num(Measure::SubjectQuantity)),
                ks_always("by", ks_num(Measure::SubjectQuantity)),
                ks_always(
                    "pos",
                    ks_tok(Binding::Count {
                        written: DescWritten::Number,
                        exponents: Exponents::None,
                    }),
                ),
                ks_always("fl", ks_tok(Binding::Flag)),
                ks_always(
                    "bids",
                    Shape::List {
                        element: Box::new(lvl_g.clone()),
                    },
                ),
                ks_always(
                    "asks",
                    Shape::List {
                        element: Box::new(lvl_g),
                    },
                ),
            ]),
            instants: Vec::new(),
        },
        outputs: vec![
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.sn", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::BookSnapshot {
                        protocol: ks_stated("proto", "clob"),
                        bids: Levels {
                            list: 0,
                            when: Condition::Always,
                            each: LevelSlots {
                                price: ks_the_num(0, 0),
                                qty: ks_the_num(0, 1),
                            },
                        },
                        asks: Levels {
                            list: 1,
                            when: Condition::Always,
                            each: LevelSlots {
                                price: ks_the_num(0, 0),
                                qty: ks_the_num(0, 1),
                            },
                        },
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.ln", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::LevelNow {
                        protocol: ks_stated("proto", "clob"),
                        side: SideSlot::Stated { side: Side::Buy },
                        price: ks_the_num(0, 0),
                        qty: ks_the_num(0, 1),
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.lc", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::LevelChange {
                        protocol: ks_stated("proto", "clob"),
                        side: SideSlot::Stated { side: Side::Sell },
                        price: ks_the_num(0, 0),
                        by: ks_the_num(0, 2),
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.ri", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::RowInserted {
                        protocol: ks_stated("proto", "l2"),
                        side: SideSlot::Stated { side: Side::Buy },
                        position: CountSlot::At {
                            count: CountAt { out: 0, at: 0 },
                        },
                        price: ks_the_num(0, 0),
                        qty: ks_the_num(0, 1),
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.rd", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::RowDeleted {
                        protocol: ks_stated("proto", "l2"),
                        side: SideSlot::Stated { side: Side::Buy },
                        position: CountSlot::At {
                            count: CountAt { out: 0, at: 0 },
                        },
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.tr", 1),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::Trade {
                        protocol: ks_stated("proto", "clob"),
                        trade_id: CodeSlot::At {
                            key: KeyAt { out: 0, at: 1 },
                        },
                        aggressor_side: SideSlot::Stated { side: Side::Buy },
                        price: ks_the_num(0, 0),
                        qty: ks_the_num(0, 1),
                        legs: Opt::None,
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.fl", 1),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::Fill {
                        interest: ks_stated("ord", "o1"),
                        account: ks_stated("acct", "a1"),
                        liquidity_role: Opt::Some {
                            value: ks_stated("role", "maker"),
                        },
                        trade_id: CodeSlot::At {
                            key: KeyAt { out: 0, at: 1 },
                        },
                        price: ks_the_num(0, 0),
                        qty: ks_the_num(0, 1),
                        delivered_legs: Opt::None,
                        spawned_interest: Opt::None,
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.st", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::InterestStep {
                        interest: ks_stated("rfq", "r1"),
                        protocol: ks_stated("proto", "rfq"),
                        step: ks_stated("step", "open"),
                        account: Opt::None,
                        fields: vec![NamedSlot {
                            quantity: ks_stated("q", "px"),
                            value: ks_the_num(0, 0),
                        }],
                        deadline: Opt::None,
                        causing_act: Opt::None,
                        spawned_interest: Opt::None,
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.lt", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::ListingTerms {
                        params: vec![ParamSlot {
                            quantity: ks_stated("term", "exclusive"),
                            value: ValueSlot::Flag {
                                flag: FlagSlot::At {
                                    flag: FlagAt { out: 0, at: 0 },
                                },
                            },
                        }],
                        trading_state: Opt::Some {
                            value: ks_stated("state", "online"),
                        },
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.at", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::Attestation {
                        projection: ks_stated("stat", "volume"),
                        value: ks_the_num(0, 1),
                    },
                },
            },
        ],
    };
    for g in ks_mint(
        venue_desc,
        &kn_obj(vec![
            ("mkt", kn_text("KXBTC")),
            ("tid", kn_text("t-1")),
            ("px", kn_text("0.55")),
            ("qty", kn_text("25")),
            ("by", kn_text("-10")),
            ("pos", kn_num("0")),
            ("fl", TreeNode::Flag { value: true }),
            ("bids", kn_arr(vec![kn_arr(vec![kn_text("0.54"), kn_text("50")])])),
            ("asks", kn_arr(vec![kn_arr(vec![kn_text("0.56"), kn_text("60")])])),
        ]),
    ) {
        all_givens.push(Ok(g));
    }

    // Keeper + Issuer + Parties + NotAsDescribed
    let keeper_desc = Description {
        message: Group {
            shape: ks_obj(vec![
                ks_always("acct", ks_key("acct")),
                ks_always("cause", ks_key("cause")),
                ks_always("amt", ks_num(Measure::SubjectQuantity)),
            ]),
            instants: Vec::new(),
        },
        outputs: vec![Output {
            scope: Vec::new(),
            condition: Condition::Always,
            key: root_key("k.p", 1),
            valid: Opt::None,
            written: Template::Keeper {
                account: NameSlot::At {
                    key: KeyAt { out: 0, at: 0 },
                },
                entry: KeeperTemplate::Posting {
                    term: ProvisionSlot {
                        source: ks_stated("src", "fee"),
                        locator: TextSlot::Stated { stated: kt("s2") },
                    },
                    cause: CodeSlot::At {
                        key: KeyAt { out: 0, at: 1 },
                    },
                    asset: ks_stated("asset", "USD"),
                    target: TargetSlot::Balance,
                    posted: ks_the_num(0, 0),
                    resulting_balance: Opt::None,
                },
            },
        }],
    };
    for g in ks_mint(
        keeper_desc,
        &kn_obj(vec![
            ("acct", kn_text("A1")),
            ("cause", kn_text("f1")),
            ("amt", kn_text("-1.25")),
        ]),
    ) {
        all_givens.push(Ok(g));
    }

    let issuer_desc = Description {
        message: Group {
            shape: ks_obj(vec![
                ks_always("src", ks_key("src")),
                ks_always("dig", ks_tok(Binding::Digest)),
                ks_always("ts", ks_num_count()),
            ]),
            instants: vec![ks_sec_instant("clk", "iss", 0)],
        },
        outputs: vec![Output {
            scope: Vec::new(),
            condition: Condition::Always,
            key: root_key("iss.v", 0),
            valid: Opt::Some {
                value: InstantAt { out: 0, at: 0 },
            },
            written: Template::Issuer {
                source: NameSlot::At {
                    key: KeyAt { out: 0, at: 0 },
                },
                entry: IssuerTemplate::VersionIssued {
                    version: VersionSlot {
                        source: NameSlot::At {
                            key: KeyAt { out: 0, at: 0 },
                        },
                        digest: DigestAt { out: 0, at: 0 },
                    },
                    effective_at: InstantAt { out: 0, at: 0 },
                },
            },
        }],
    };
    for g in ks_mint(
        issuer_desc,
        &kn_obj(vec![
            ("src", kn_text("kalshi.rules")),
            (
                "dig",
                TreeNode::Text {
                    bytes: ExactText::from_bytes(&[0x7au8; 32]),
                },
            ),
            ("ts", kn_num("1798070500")),
        ]),
    ) {
        all_givens.push(Ok(g));
    }

    let parties_desc = Description {
        message: Group {
            shape: ks_obj(vec![
                ks_always("ag", ks_key("ag")),
                ks_always("ts", ks_num_count()),
            ]),
            instants: vec![ks_sec_instant("clk", "par", 0)],
        },
        outputs: vec![Output {
            scope: Vec::new(),
            condition: Condition::Always,
            key: root_key("par.r", 0),
            valid: Opt::Some {
                value: InstantAt { out: 0, at: 0 },
            },
            written: Template::Parties {
                agreement: NameSlot::At {
                    key: KeyAt { out: 0, at: 0 },
                },
                entry: PartiesTemplate::RoleAssigned {
                    role: ks_stated("role", "clearing"),
                    party: ks_stated("party", "OCC"),
                    effective_at: InstantAt { out: 0, at: 0 },
                },
            },
        }],
    };
    for g in ks_mint(
        parties_desc,
        &kn_obj(vec![("ag", kn_text("KXBTC")), ("ts", kn_num("1798070600"))]),
    ) {
        all_givens.push(Ok(g));
    }
    all_givens.push(Err(("Row(0)".to_owned(), "price".to_owned())));

    let full_state = run_given_sequence_through_tape_and_engine(&engine, all_givens, "six_mech");
    assert!(
        full_state.streams.subjects.len() >= 8,
        "all 6 kernel mechanisms + UndescribedFrame must populate distinct Z* entities"
    );
    assert!(
        full_state
            .active_coverage
            .streams
            .iter()
            .any(|s| s.undescribed_frames == 1),
        "NotAsDescribed must surface undescribed_frames == 1 in LatentState.active_coverage"
    );

    // 2. Gate §6.4 Renaming & Unit-Rescaling Equivariance DIRECTLY ON REAL KERNEL `Occurrence`s!
    // (a) `$0.53` (`scale = 1`) vs `53c` (`scale = 1/100`) vs renamed party/asset/clock -> EXACT 0.0!
    let make_pub_num = |party: &str, qty: &str, asset: &str, clk: &str, raw: &str, scale: PosQ| {
        let d = Description {
            message: Group {
                shape: ks_obj(vec![
                    ks_always("id", ks_key("id")),
                    ks_always("px", ks_num_scaled(Measure::SubjectPrice, scale)),
                    ks_always("ts", ks_num_count()),
                ]),
                instants: vec![ks_sec_instant("clk", clk, 1)],
            },
            outputs: vec![Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("k", 0),
                valid: Opt::Some {
                    value: InstantAt { out: 0, at: 0 },
                },
                written: Template::Publisher {
                    party: ks_stated("party", party),
                    quantity: ks_stated("qty", qty),
                    entry: ReportTemplate::Number {
                        value: ks_the_num(0, 0),
                        in_unit: ks_unit_asset("asset", asset),
                        revises: Opt::None,
                    },
                },
            }],
        };
        ks_mint(
            d,
            &kn_obj(vec![
                ("id", kn_text("x")),
                ("px", kn_text(raw)),
                ("ts", kn_num("1798070400")),
            ]),
        )
        .pop()
        .expect("one")
    };
    let g_dollars = make_pub_num("cb", "BTC", "USD", "utc", "0.53", PosQ::one());
    let g_cents_renamed = make_pub_num(
        "renamed_p",
        "renamed_q",
        "renamed_a",
        "renamed_c",
        "53",
        PosQ::from_ratio(PosMag::one(), PosMag::from_u64(100).expect("100")),
    );
    let g_wrong_val = make_pub_num("cb", "BTC", "USD", "utc", "53", PosQ::one());

    let z_dollars = single_subject_latent(&run_given_sequence_through_tape_and_engine(
        &engine,
        vec![Ok(g_dollars)],
        "unit_usd",
    ));
    let z_cents_ren = single_subject_latent(&run_given_sequence_through_tape_and_engine(
        &engine,
        vec![Ok(g_cents_renamed)],
        "unit_cents_ren",
    ));
    let z_wrong = single_subject_latent(&run_given_sequence_through_tape_and_engine(
        &engine,
        vec![Ok(g_wrong_val)],
        "unit_wrong",
    ));
    assert_eq!(
        l2_distance(&z_dollars, &z_cents_ren).expect("l2"),
        0.0,
        "real kernel Occurrence $0.53 vs renamed 53c MUST be bit-identical (0.0 L2)!"
    );
    assert!(
        l2_distance(&z_dollars, &z_wrong).expect("l2") > 1e-3,
        "real kernel Occurrence $0.53 vs $53.00 MUST strictly diverge!"
    );

    // (b) `Reported::Code` bijection-invariant code change vs repeated code control!
    let make_pub_code = |party: &str, code_reg: &str, code_val: &str| {
        let d = Description {
            message: Group {
                shape: ks_obj(vec![
                    ks_always("id", ks_key("id")),
                    ks_always("st", ks_key(code_reg)),
                ]),
                instants: Vec::new(),
            },
            outputs: vec![Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("k", 0),
                valid: Opt::None,
                written: Template::Publisher {
                    party: ks_stated("party", party),
                    quantity: ks_stated("qty", "status"),
                    entry: ReportTemplate::Code {
                        code: CodeSlot::At {
                            key: KeyAt { out: 0, at: 1 },
                        },
                        revises: Opt::None,
                    },
                },
            }],
        };
        ks_mint(
            d,
            &kn_obj(vec![("id", kn_text("c")), ("st", kn_text(code_val))]),
        )
        .pop()
        .expect("one")
    };
    let z_code_chg = single_subject_latent(&run_given_sequence_through_tape_and_engine(
        &engine,
        vec![
            Ok(make_pub_code("ms", "regA", "scheduled")),
            Ok(make_pub_code("ms", "regA", "finished")),
        ],
        "code_chg",
    ));
    let z_code_chg_ren = single_subject_latent(&run_given_sequence_through_tape_and_engine(
        &engine,
        vec![
            Ok(make_pub_code("ms_bijected", "regZ", "opaque_01")),
            Ok(make_pub_code("ms_bijected", "regZ", "opaque_02")),
        ],
        "code_chg_ren",
    ));
    let z_code_same = single_subject_latent(&run_given_sequence_through_tape_and_engine(
        &engine,
        vec![
            Ok(make_pub_code("ms", "regA", "scheduled")),
            Ok(make_pub_code("ms", "regA", "scheduled")),
        ],
        "code_same",
    ));
    assert_eq!(
        l2_distance(&z_code_chg, &z_code_chg_ren).expect("l2"),
        0.0,
        "Reported::Code renaming bijection MUST be bit-identical (0.0 L2)!"
    );
    assert!(
        l2_distance(&z_code_chg, &z_code_same).expect("l2") > 1e-3,
        "Reported::Code transition vs repetition MUST strictly diverge!"
    );

    // (c) `Trade` unsaid legs (`Opt::None`) vs explicitly empty legs (`Opt::Some { [] }`) +
    //     `LevelNow` vs signed `LevelChange` + `ParamValue::Flag` true vs false!
    let make_trade = |with_legs: bool| {
        let leg_g = Group {
            shape: ks_obj(vec![
                ks_always("inst", ks_key("asset")),
                ks_always("sq", ks_num(Measure::SubjectQuantity)),
            ]),
            instants: Vec::new(),
        };
        let d = Description {
            message: Group {
                shape: ks_obj(vec![
                    ks_always("mkt", ks_key("mkt")),
                    ks_always("tid", ks_key("tid")),
                    ks_always("px", ks_num(Measure::SubjectPrice)),
                    ks_always("qty", ks_num(Measure::SubjectQuantity)),
                    ks_always(
                        "legs",
                        Shape::List {
                            element: Box::new(leg_g),
                        },
                    ),
                ]),
                instants: Vec::new(),
            },
            outputs: vec![Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("tr", 1),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::Trade {
                        protocol: ks_stated("proto", "clob"),
                        trade_id: CodeSlot::At {
                            key: KeyAt { out: 0, at: 1 },
                        },
                        aggressor_side: SideSlot::Stated { side: Side::Buy },
                        price: ks_the_num(0, 0),
                        qty: ks_the_num(0, 1),
                        legs: if with_legs {
                            Opt::Some {
                                value: Legs {
                                    list: 0,
                                    each: LegSlots {
                                        instrument: NameSlot::At {
                                            key: KeyAt { out: 0, at: 0 },
                                        },
                                        signed_qty: ks_the_num(0, 0),
                                        price: Opt::None,
                                    },
                                },
                            }
                        } else {
                            Opt::None
                        },
                    },
                },
            }],
        };
        ks_mint(
            d,
            &kn_obj(vec![
                ("mkt", kn_text("M")),
                ("tid", kn_text("T")),
                ("px", kn_text("0.50")),
                ("qty", kn_text("10")),
                ("legs", kn_arr(Vec::new())),
            ]),
        )
        .pop()
        .expect("one")
    };
    let z_tr_unsaid = single_subject_latent(&run_given_sequence_through_tape_and_engine(
        &engine,
        vec![Ok(make_trade(false))],
        "tr_unsaid",
    ));
    let z_tr_empty = single_subject_latent(&run_given_sequence_through_tape_and_engine(
        &engine,
        vec![Ok(make_trade(true))],
        "tr_empty",
    ));
    assert!(
        l2_distance(&z_tr_unsaid, &z_tr_empty).expect("l2") > 1e-3,
        "unsaid Trade.legs (Opt::None) MUST remain distinct from explicitly empty legs (Opt::Some([]))!"
    );

    let make_terms_flag = |flag_val: bool| {
        let d = Description {
            message: Group {
                shape: ks_obj(vec![
                    ks_always("mkt", ks_key("mkt")),
                    ks_always("ex", ks_tok(Binding::Flag)),
                ]),
                instants: Vec::new(),
            },
            outputs: vec![Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("lt", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::ListingTerms {
                        params: vec![ParamSlot {
                            quantity: ks_stated("term", "exclusive"),
                            value: ValueSlot::Flag {
                                flag: FlagSlot::At {
                                    flag: FlagAt { out: 0, at: 0 },
                                },
                            },
                        }],
                        trading_state: Opt::None,
                    },
                },
            }],
        };
        ks_mint(
            d,
            &kn_obj(vec![
                ("mkt", kn_text("M")),
                ("ex", TreeNode::Flag { value: flag_val }),
            ]),
        )
        .pop()
        .expect("one")
    };
    let z_flag_t = single_subject_latent(&run_given_sequence_through_tape_and_engine(
        &engine,
        vec![Ok(make_terms_flag(true))],
        "flag_t",
    ));
    let z_flag_f = single_subject_latent(&run_given_sequence_through_tape_and_engine(
        &engine,
        vec![Ok(make_terms_flag(false))],
        "flag_f",
    ));
    assert!(
        l2_distance(&z_flag_t, &z_flag_f).expect("l2") > 1e-3,
        "ParamValue::Flag true vs false MUST strictly diverge!"
    );

    // Avoid unused warning on `ProtocolObservation` import by verifying variant matches cleanly.
    let _obs = ProtocolObservation::UndescribedFrame {
        origin: "kalshi".to_owned(),
        channel: "ws/v2:live".to_owned(),
        of: "Row(0)".to_owned(),
        place: "price".to_owned(),
    };
}
