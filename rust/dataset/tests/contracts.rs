//! Kernel-native contract & failing-control integration suite for `rust/dataset` (`semarb-permitted-v5`):
//! 1. Arbitrary-precision `exact::num::Q` (512-bit `Mag::Wide`, zero `i128` overflow) & `hash_q`;
//! 2. Nothing later (authenticated cut chain, atomic rollback on evaluator refusal, prefix
//!    agreement, immutable cut-indexed assessments, no retroactive posing erasure);
//! 3. Permitted information & zero forged force (`ViewAttribution`, explicit `revises` revision
//!    chains, Rule 5.3(n)(vii) release cut, existence-leak invariance, 7-axis full-composition
//!    factoring + failing controls);
//! 4. Coverage (`AtReceipt` vs `Imported`, `tape/held` hole preservation, PID 33610 unverified
//!    breaks vs break-free continuity, orthogonal `KeepClass` join completeness, catalog snapshot
//!    authentication, and optional live read on `data/slice/tape/`);
//! 5. Clocks & `exact::instant::Precision` (native 5Hz `200ms` + `1s` overlap, `TimeWindow`
//!    boundary overlap, multi-hop unbounded `exact::num::Int` clock bridges);
//! 6. Three-claim scoring on `exact::num::Q` (exact censoring brackets, schedule-bound
//!    `EscrowEProcess` + Ville failing control, observation-verified `LikelihoodKlBallCertificate`
//!    + Pinsker radius + `certify_binary_kl_enclosure`, keeper-tied `EconomicAssessment`, and
//!      `Dataset`-sealed `RecordedForecastIssuance` + `TrajectoryLawTransportCertificate`);
//! 7. Streaming framed `.jsonl.zst` (`ZstdBatchWriter`) round-trip & physical re-encoding invariance.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Cursor;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};

use dataset::clock::{
    compare_instants, precision_ms, precision_ns, precision_seconds, ClockBridge, ClockId,
    ClockInstant, TemporalOrder,
};
use dataset::coverage::{
    check_join_completeness, classify_sequence_span, CatalogSnapshotCoverage, ContinuityProof,
    CoverageState, JoinCompleteness, JoinScope, KeepClass, SequenceSpanReport, TimeWindow,
    WindowMembership, WriterCoverageBasis, TAPE_HELD_CHANNEL,
};
use dataset::evaluator::{
    AssertionForce, AssertionPayload, DeskReaderRecord, EntryOrigin, EstablishedAssertion,
    EvaluatedPermittedQuery, PermittedAssertionView, PermittedCensoring, PermittedCoverageSummary,
    PermittedFinality, PermittedSupport, PosingProposal, PosingRule, ProtocolObservation,
    ProvenanceStratum, RawRecordEvaluator, RecordEvaluation, RestrictedAssessor, ViewAttribution,
};
use dataset::export::ZstdBatchWriter;
use dataset::fold::{
    assert_no_posing_erased, verify_prefix_agreement, verify_reencoding_semantic_equivalence, Fold,
    PermittedTapeExporter,
};
use dataset::num_util::{
    hash_q, int_from_i64, parse_q_ratio, q_cmp, q_ratio_i128, q_ratio_u64, q_to_ratio_string,
};
use dataset::objects::{
    AnswerSupport, AnswerType, AnswerValue, Censoring, EntityKey, EntityKind, Finality, ForecastId,
    OpaqueScopedKey, OpenPremise, PosingId, Query, QueryId, RecordedForecastIssuance,
    ValidTimeTarget, VersionRule,
};
use dataset::permission::{
    project_permitted_prefix, verify_factored_composition, CompositionLineage, InformationTerm,
    RecordClearance,
};
use dataset::scoring::{
    certify_binary_kl_enclosure, score_proper_population, verify_pinsker_outer_radius,
    verify_schedule_under_null_laws, CapitalRecovery, EconomicAssessment, EscrowEProcess,
    EvidenceGrade, LikelihoodKlBallCertificate, OutcomePayoffRule, PayoffSchedule,
    PublishedPriceBaseline, ScheduleNullAtom, ScheduleNullLaw, ScoredUnit, TicketId, TicketOpening,
    TrajectoryConditioningPredicate, TrajectoryCredalLaw, TrajectoryLawTransportCertificate,
    TrajectoryOutcome,
};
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
use exact::history::{FixBasis, Side, Written as HistoryWritten};
use exact::instant::Precision;
use exact::num::{Mag, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::row::compile as compile_row;
use exact::text::Text as ExactText;
use exact::tree::{Member as TreeMember, Node as TreeNode};
use sha2::{Digest as _, Sha256};
use tape::directory::Appender;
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
            binary: Digest::of(b"desk-binary-v5"),
        },
    }
}

fn ek(code: &str) -> EntityKey {
    EntityKey::opaque(
        EntityKind::VenueListing,
        b"kalshi".to_vec(),
        code.as_bytes().to_vec(),
    )
}

fn clock_kalshi() -> ClockId {
    ClockId::ExactClock {
        registry: b"kalshi".to_vec(),
        code: b"exchange_utc".to_vec(),
    }
}

fn clock_cb() -> ClockId {
    ClockId::ExactClock {
        registry: b"coinbase".to_vec(),
        code: b"spot_utc".to_vec(),
    }
}

fn make_began(seq: u64, wall_s: u64, pid: u64) -> Record {
    Record {
        seq: Seq(seq),
        at: stamp(wall_s, seq * 1_000 + 100),
        what: What::Began(at_receipt_run(pid)),
    }
}

fn make_opened(seq: u64, wall_s: u64, run: RunId, origin: &str, channel: &str) -> Record {
    Record {
        seq: Seq(seq),
        at: stamp(wall_s, seq * 1_000 + 200),
        what: What::Opened(Opened {
            run,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            carried: Carried::Connection {
                transport: "wss".to_owned(),
                endpoint: format!("wss://{origin}.test/{channel}"),
            },
        }),
    }
}

fn make_frame_rec(seq: u64, wall_s: u64, stream: StreamId, body: &str) -> Record {
    Record {
        seq: Seq(seq),
        at: stamp(wall_s, seq * 1_000 + 300),
        what: What::Received {
            stream,
            frame: Frame {
                kind: 1,
                bytes: body.as_bytes().to_vec(),
            },
        },
    }
}

/// Custody-boundary evaluator emitting kernel-native `DeskReaderRecord` & `ProtocolObservation`
/// assertions with explicit `ViewAttribution` (ZERO dataset-forged force!).
struct KernelTestEvaluator {
    fail_once: AtomicBool,
}

impl KernelTestEvaluator {
    fn new() -> Self {
        KernelTestEvaluator {
            fail_once: AtomicBool::new(false),
        }
    }
}

impl RawRecordEvaluator for KernelTestEvaluator {
    fn version_digest(&self) -> Digest {
        Digest::of(b"kernel-test-evaluator-v5")
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        stream: Option<&Opened>,
        cut_after: Cut,
    ) -> Result<RecordEvaluation, DatasetError> {
        if self.fail_once.swap(false, Ordering::SeqCst) {
            return Err(DatasetError::ContractViolation {
                detail: "injected atomic rollback refusal".to_owned(),
            });
        }
        let Some(opened) = stream else {
            return Ok(RecordEvaluation::What(Vec::new()));
        };
        let What::Received { frame, .. } = &record.what else {
            return Ok(RecordEvaluation::What(Vec::new()));
        };
        let text =
            std::str::from_utf8(&frame.bytes).map_err(|e| DatasetError::ContractViolation {
                detail: format!("non-utf8 test frame: {e}"),
            })?;
        let parts: Vec<&str> = text.split(':').collect();
        if parts.is_empty() {
            return Ok(RecordEvaluation::What(Vec::new()));
        }
        let usable = cut_after.next;
        match parts[0] {
            // `px:<slug>:<num>/<den>:<force>:<occ_id>[:<revises_id>]`
            "px" => {
                let slug = parts[1];
                let val = parse_q_ratio(parts[2])?;
                let force = if parts[3] == "const" {
                    AssertionForce::Constitutive
                } else {
                    AssertionForce::Reportive
                };
                let occ_id = OpaqueScopedKey::from_bytes(b"kalshi", parts[4].as_bytes());
                let revises = parts
                    .get(5)
                    .filter(|s| !s.is_empty())
                    .map(|s| OpaqueScopedKey::from_bytes(b"kalshi", s.as_bytes()));
                Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    origin: EntryOrigin {
                        valid_time: Some(ClockInstant::new(
                            clock_kalshi(),
                            int_from_i64(i64::try_from(record.at.wall_ns).expect("fits i64")),
                            precision_ms(),
                        )),
                        row_id: format!("{}.px", opened.origin),
                        row_version: "v5".to_owned(),
                        stratum: ProvenanceStratum::RecordObs,
                        lineage: vec![opened.origin.clone(), opened.channel.clone()],
                        party: None,
                    },
                    view: ViewAttribution {
                        force,
                        usable_from_cut: usable,
                        releases_condition: None,
                    },
                    entity: ek(slug),
                    payload: AssertionPayload::DeskReader(DeskReaderRecord::Scalar(
                        AnswerValue::GradedRational {
                            value: val,
                            unit: "usd".to_owned(),
                        },
                    )),
                    occurrence_id: Some(occ_id),
                    revises,
                    arrival: None,
                }]))
            }
            // `settle:<slug>:<yes|no>:<force>[:<release_cond>]`
            "settle" => {
                let slug = parts[1];
                let yes = parts[2] == "yes";
                let force = if parts[3] == "const" {
                    AssertionForce::Constitutive
                } else {
                    AssertionForce::Reportive
                };
                let rel = parts.get(4).map(|s| (*s).to_owned());
                Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    origin: EntryOrigin {
                        valid_time: Some(ClockInstant::new(
                            clock_kalshi(),
                            int_from_i64(i64::try_from(record.at.wall_ns).expect("fits i64")),
                            precision_seconds(),
                        )),
                        row_id: format!("{}.settle", opened.origin),
                        row_version: "v5".to_owned(),
                        stratum: ProvenanceStratum::RecordObs,
                        lineage: vec![opened.origin.clone()],
                        party: None,
                    },
                    view: ViewAttribution {
                        force,
                        usable_from_cut: usable,
                        releases_condition: rel,
                    },
                    entity: ek(slug),
                    payload: AssertionPayload::DeskReader(DeskReaderRecord::Scalar(
                        AnswerValue::Boolean(yes),
                    )),
                    occurrence_id: Some(OpaqueScopedKey::from_bytes(
                        b"kalshi",
                        format!("settle-{slug}-{}", record.seq.0).into_bytes(),
                    )),
                    revises: None,
                    arrival: None,
                }]))
            }
            // `forecast:<posing_id>:<forecast_id>:<scope>:<prob_num>/<prob_den>:<bundle_hex>`
            "forecast" => {
                let pid = PosingId(parts[1].parse::<u64>().expect("pid"));
                let fid = ForecastId(parts[2].parse::<u64>().expect("fid"));
                let scope = parts[3].to_owned();
                let prob = parse_q_ratio(parts[4])?;
                let dig = parse_hex_digest(parts[5]);
                Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    origin: EntryOrigin {
                        valid_time: None,
                        row_id: "desk.forecast".to_owned(),
                        row_version: "v5".to_owned(),
                        stratum: ProvenanceStratum::NormConseq,
                        lineage: vec!["desk".to_owned()],
                        party: None,
                    },
                    view: ViewAttribution {
                        force: AssertionForce::Constitutive,
                        usable_from_cut: usable,
                        releases_condition: None,
                    },
                    entity: EntityKey::opaque(EntityKind::Desk, b"desk", b"forecast"),
                    payload: AssertionPayload::DeskReader(DeskReaderRecord::ForecastIssuance {
                        posing_id: pid,
                        forecast_id: fid,
                        model_bundle_digest: dig,
                        scope_id: scope,
                        predicted_answer: AnswerValue::GradedRational {
                            value: prob,
                            unit: "prob".to_owned(),
                        },
                        credal_family_digest: Digest::of(b"credal-v5"),
                        lineage_digest: Digest::of(b"lineage-v5"),
                    }),
                    occurrence_id: None,
                    revises: None,
                    arrival: None,
                }]))
            }
            // `verdict:<slug>:<est|ref>:<lo>:<hi>`
            "verdict" => {
                let slug = parts[1];
                let established = parts[2] == "est";
                let lo = parse_q_ratio(parts[3])?;
                let hi = parse_q_ratio(parts[4])?;
                Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    origin: EntryOrigin {
                        valid_time: Some(ClockInstant::new(
                            clock_kalshi(),
                            int_from_i64(i64::try_from(record.at.wall_ns).expect("fits i64")),
                            precision_ns(),
                        )),
                        row_id: "exact.verdict".to_owned(),
                        row_version: "v5".to_owned(),
                        stratum: ProvenanceStratum::NormConseq,
                        lineage: vec!["exact".to_owned()],
                        party: None,
                    },
                    view: ViewAttribution {
                        force: AssertionForce::Constitutive,
                        usable_from_cut: usable,
                        releases_condition: None,
                    },
                    entity: ek(slug),
                    payload: AssertionPayload::DeskReader(DeskReaderRecord::ExactCoreVerdict {
                        proposal_digest: Digest::of(slug.as_bytes()),
                        scope_id: format!("scope:{slug}"),
                        established,
                        verified_lower_bound: Some(lo),
                        verified_upper_bound: Some(hi),
                        witness_world_id: if established {
                            None
                        } else {
                            Some("w_void".to_owned())
                        },
                        witness_payout_vector: if established {
                            Vec::new()
                        } else {
                            vec![Q::zero(), Q::one()]
                        },
                    }),
                    occurrence_id: None,
                    revises: None,
                    arrival: None,
                }]))
            }
            // `law_atom:<atom_id>:<num>/<den>`
            "law_atom" => {
                let atom_id = parts[1].to_owned();
                let bound = parse_q_ratio(parts[2])?;
                Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    origin: EntryOrigin {
                        valid_time: None,
                        row_id: "law.atom".to_owned(),
                        row_version: "v5".to_owned(),
                        stratum: ProvenanceStratum::NormConseq,
                        lineage: vec!["law_family".to_owned()],
                        party: None,
                    },
                    view: ViewAttribution {
                        force: AssertionForce::Constitutive,
                        usable_from_cut: usable,
                        releases_condition: None,
                    },
                    entity: EntityKey::opaque(EntityKind::Reader, b"s1", atom_id.as_bytes()),
                    payload: AssertionPayload::DeskReader(DeskReaderRecord::LawFamilyAtomBound {
                        atom_id,
                        law_family_digest: Digest::of(b"family-v5"),
                        max_prob_in_admitted_family: bound,
                    }),
                    occurrence_id: None,
                    revises: None,
                    arrival: None,
                }]))
            }
            // `auth:<scope>:<bundle_hex>:<force>`
            "auth" => {
                let scope = parts[1].to_owned();
                let dig = parse_hex_digest(parts[2]);
                let force = if parts.get(3).copied() == Some("rep") {
                    AssertionForce::Reportive
                } else {
                    AssertionForce::Constitutive
                };
                Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                    record_seq: record.seq,
                    origin: EntryOrigin {
                        valid_time: None,
                        row_id: "desk.auth".to_owned(),
                        row_version: "v5".to_owned(),
                        stratum: ProvenanceStratum::CorpusDecl,
                        lineage: vec!["desk".to_owned()],
                        party: None,
                    },
                    view: ViewAttribution {
                        force,
                        usable_from_cut: usable,
                        releases_condition: None,
                    },
                    entity: EntityKey::opaque(EntityKind::Desk, b"desk", b"auth"),
                    payload: AssertionPayload::DeskReader(
                        DeskReaderRecord::WeightActivationAuthorization {
                            bundle_digest: dig,
                            authorized_scope: scope,
                            authorization_digest: Digest::of(b"auth-sig-v5"),
                        },
                    ),
                    occurrence_id: None,
                    revises: None,
                    arrival: None,
                }]))
            }
            // `notice:<code>:<detail>`
            "notice" => Ok(RecordEvaluation::What(vec![EstablishedAssertion {
                record_seq: record.seq,
                origin: EntryOrigin {
                    valid_time: None,
                    row_id: "proto.notice".to_owned(),
                    row_version: "v5".to_owned(),
                    stratum: ProvenanceStratum::RecordObs,
                    lineage: vec![opened.origin.clone()],
                    party: None,
                },
                view: ViewAttribution {
                    force: AssertionForce::Constitutive,
                    usable_from_cut: usable,
                    releases_condition: None,
                },
                entity: EntityKey::opaque(EntityKind::Desk, b"proto", b"ws"),
                payload: AssertionPayload::Protocol(ProtocolObservation::TransportNotice {
                    code: parts[1].to_owned(),
                    detail: parts[2].to_owned(),
                }),
                occurrence_id: None,
                revises: None,
                arrival: None,
            }])),
            "undescribed" => Ok(RecordEvaluation::NotAsDescribed {
                of: parts[1].to_owned(),
                place: parts[2].to_owned(),
            }),
            _ => Ok(RecordEvaluation::What(Vec::new())),
        }
    }
}

fn parse_hex_digest(hex_str: &str) -> Digest {
    let mut dig = [0u8; 32];
    for (i, slot) in dig.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex_str[2 * i..2 * i + 2], 16).expect("hex");
    }
    Digest(dig)
}

fn digest_to_hex(d: Digest) -> String {
    let mut out = String::with_capacity(64);
    for b in d.0 {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

struct FirstPxPosingRule;

impl PosingRule for FirstPxPosingRule {
    fn rule_id(&self) -> &str {
        "first_px_settlement"
    }

    fn rule_version(&self) -> &str {
        "v5"
    }

    fn rule_digest(&self) -> Digest {
        Digest::of(b"first-px-posing-v5")
    }

    fn propose_posings(
        &self,
        permitted_view: &PermittedAssertionView<'_>,
        next_posing_id: &mut u64,
    ) -> Result<Vec<PosingProposal>, DatasetError> {
        let prior_entities: BTreeSet<&EntityKey> = permitted_view
            .entries()
            .iter()
            .take(permitted_view.entries().len() - permitted_view.newly_visible().len())
            .filter(|a| {
                matches!(
                    a.payload(),
                    AssertionPayload::DeskReader(DeskReaderRecord::Scalar(
                        AnswerValue::GradedRational { .. }
                    ))
                )
            })
            .map(|a| a.entity())
            .collect();
        let mut seen_this_step: BTreeSet<EntityKey> = BTreeSet::new();
        let mut out = Vec::new();
        for a in permitted_view.newly_visible() {
            if let AssertionPayload::DeskReader(DeskReaderRecord::Scalar(
                AnswerValue::GradedRational { .. },
            )) = a.payload()
            {
                if prior_entities.contains(a.entity()) || !seen_this_step.insert(a.entity().clone())
                {
                    continue;
                }
                let pid = *next_posing_id;
                *next_posing_id += 1;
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

struct ConstitutiveBooleanAssessor;

impl RestrictedAssessor for ConstitutiveBooleanAssessor {
    fn assessor_digest(&self) -> Digest {
        Digest::of(b"constitutive-bool-assessor-v5")
    }

    fn assess_posing(
        &self,
        posing: &PosingProposal,
        _posing_permitted_step: u64,
        permitted_view: &PermittedAssertionView<'_>,
        _permitted_coverage: &PermittedCoverageSummary,
    ) -> Result<EvaluatedPermittedQuery, DatasetError> {
        let target = &posing.query.entities[0];
        let mut seen: Vec<(bool, u64)> = Vec::new();
        for a in permitted_view.entries() {
            if a.entity() != target || a.force() != AssertionForce::Constitutive {
                continue;
            }
            if let AssertionPayload::DeskReader(DeskReaderRecord::Scalar(AnswerValue::Boolean(b))) =
                a.payload()
            {
                seen.push((*b, a.projected_index()));
            }
        }
        let has_true = seen.iter().any(|(b, _)| *b);
        let has_false = seen.iter().any(|(b, _)| !*b);
        if has_true && has_false {
            return Ok(EvaluatedPermittedQuery {
                support: PermittedSupport::Conflict {
                    conflicting_projected_indices: seen.iter().map(|(_, idx)| *idx).collect(),
                    readback_job: "readback_conflicting_settlements".to_owned(),
                },
                censoring: PermittedCensoring::Uncensored,
                coverage_refs: Vec::new(),
                evidence_projected_indices: seen.iter().map(|(_, idx)| *idx).collect(),
                authority_lineage: vec!["kalshi".to_owned()],
            });
        }
        if let Some(&(val, idx)) = seen.first() {
            return Ok(EvaluatedPermittedQuery {
                support: PermittedSupport::Established {
                    value: AnswerValue::Boolean(val),
                    finality: PermittedFinality::Final {
                        authority_rule: "kalshi.constitutive_settlement".to_owned(),
                        finality_projected_indices: vec![idx],
                    },
                },
                censoring: PermittedCensoring::Uncensored,
                coverage_refs: Vec::new(),
                evidence_projected_indices: vec![idx],
                authority_lineage: vec!["kalshi".to_owned()],
            });
        }
        Ok(EvaluatedPermittedQuery {
            support: PermittedSupport::Enclosure {
                lower: Some(Q::zero()),
                upper: Some(Q::one()),
                compatible_values: Some(vec![
                    AnswerValue::Boolean(false),
                    AnswerValue::Boolean(true),
                ]),
                open_premises: vec![OpenPremise {
                    premise: "no constitutive settlement visible at cut".to_owned(),
                    job: "await_constitutive_settlement".to_owned(),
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

#[test]
fn arbitrary_precision_512bit_q_hashing_and_zero_overflow() {
    let wide_num = Mag::from_limbs(vec![
        0xDEAD_BEEF_CAFE_BABE,
        0x1234_5678_9ABC_DEF0,
        0xFEDC_BA98_7654_3210,
        0x0000_0000_0000_0007,
    ]);
    let wide_den = PosMag::from_mag(Mag::from_limbs(vec![
        0x0000_0000_0000_0003,
        0x0000_0000_0000_0005,
        0x0000_0000_0000_0009,
    ]))
    .expect("wide den > 0");
    let big_q = Q::from_ratio(Sign::Neg, wide_num, wide_den);
    let ratio_s = q_to_ratio_string(&big_q);
    assert!(ratio_s.starts_with('-'));
    let parsed = parse_q_ratio(&ratio_s).expect("round-trip parse");
    assert_q_eq(&parsed, &big_q);

    // Canonical reduction invariance (`2/4 == 1/2` hash identically) & collision resistance.
    let mut h1 = Sha256::new();
    let mut h2 = Sha256::new();
    hash_q(&mut h1, &q(2, 4));
    hash_q(&mut h2, &q(1, 2));
    assert_eq!(h1.finalize(), h2.finalize());

    let mut h3 = Sha256::new();
    hash_q(&mut h3, &big_q);
    assert_ne!(h3.finalize(), Sha256::digest(b""));
}

#[test]
fn fold_causality_atomic_rollback_revises_chain_and_zero_forged_force() {
    let eval = KernelTestEvaluator::new();
    let assessor = ConstitutiveBooleanAssessor;
    let posing_rule = FirstPxPosingRule;

    let r0 = make_began(0, 100, 1001);
    let r1 = make_opened(1, 101, RunId(Seq(0)), "kalshi", "ws/v2:trade");
    let r2 = make_frame_rec(2, 102, StreamId(Seq(1)), "px:BTC-1:50/100:const:occ-1");
    let r3 = make_frame_rec(
        3,
        103,
        StreamId(Seq(1)),
        "px:BTC-1:60/100:const:occ-2:occ-1",
    );
    // Reportive settlement MUST NOT establish constitutive finality!
    let r4 = make_frame_rec(4, 104, StreamId(Seq(1)), "settle:BTC-1:yes:rep");
    // Constitutive settlement, ExactCoreVerdict, LawFamilyAtomBound, Authorization, TransportNotice.
    let r5 = make_frame_rec(5, 105, StreamId(Seq(1)), "settle:BTC-1:yes:const");
    let r6 = make_frame_rec(6, 106, StreamId(Seq(1)), "verdict:BTC-1:ref:0/1:1/1");
    let r7 = make_frame_rec(7, 107, StreamId(Seq(1)), "law_atom:atom-x:1/20");
    let bhex = digest_to_hex(Digest::of(b"bundle-v5"));
    let r8_bad = make_frame_rec(8, 108, StreamId(Seq(1)), &format!("auth:prod:{bhex}:rep"));
    let r8 = make_frame_rec(8, 108, StreamId(Seq(1)), &format!("auth:prod:{bhex}:const"));
    let r9 = make_frame_rec(9, 109, StreamId(Seq(1)), "notice:ws_gap:resynced");

    let mut fold = Fold::unrestricted(&eval, &assessor, &posing_rule);
    fold.step_record(&r0).expect("r0");
    fold.step_record(&r1).expect("r1");
    let b2 = fold.step_record_transition(&r2).expect("r2");
    assert_eq!(b2.new_posings.len(), 1);
    let pid = b2.new_posings[0].id;

    // Injected evaluator error -> atomic rollback leaves cut & dataset untouched!
    eval.fail_once.store(true, Ordering::SeqCst);
    let cut_before_fail = fold.cut();
    assert!(fold.step_record(&r3).is_err());
    assert_eq!(fold.cut(), cut_before_fail);

    // Step r3 cleanly -> verify explicit `revises` chain tracked!
    fold.step_record(&r3).expect("r3");
    let occ1 = OpaqueScopedKey::from_bytes(b"kalshi", b"occ-1");
    let occ2 = OpaqueScopedKey::from_bytes(b"kalshi", b"occ-2");
    assert_eq!(fold.dataset().revisions_of(&occ1).len(), 1);
    assert_eq!(fold.dataset().revisions_of(&occ1)[0].revising_id, occ2);

    // Step reportive settlement r4 -> remains Enclosure / RightCensored (zero forged force!).
    fold.step_record(&r4).expect("r4");
    let assmt_r4 = fold
        .assess_at_current_cut(pid, None, None)
        .expect("assess r4");
    assert!(matches!(assmt_r4.support, AnswerSupport::Enclosure { .. }));
    assert!(matches!(
        assmt_r4.censoring,
        Censoring::RightCensored { .. }
    ));

    // Step constitutive settlement r5 -> new immutable assessment establishes Boolean(true)!
    fold.step_record(&r5).expect("r5");
    let assmt_r5 = fold
        .assess_at_current_cut(pid, None, None)
        .expect("assess r5");
    assert!(matches!(
        assmt_r5.support,
        AnswerSupport::Established {
            value: AnswerValue::Boolean(true),
            finality: Finality::Final { .. },
        }
    ));
    // Earlier cut assessment remains intact & immutable!
    assert_eq!(fold.dataset().assessments_for(pid).len(), 2);

    fold.step_record(&r6).expect("r6");
    fold.step_record(&r7).expect("r7");
    // Failing control: reportive WeightActivationAuthorization MUST be rejected by Fold!
    let cut_before_bad_auth = fold.cut();
    assert!(
        fold.step_record(&r8_bad).is_err(),
        "non-constitutive WeightActivationAuthorization MUST fail closed!"
    );
    assert_eq!(fold.cut(), cut_before_bad_auth);

    fold.step_record(&r8).expect("r8");
    fold.step_record(&r9).expect("r9");
    assert!(fold.dataset().recorded_law_atom(Seq(7)).is_some());
    assert!(fold.dataset().recorded_authorization(Seq(8)).is_some());

    // Prefix agreement & no posing erased against cold replay up to r2!
    let mut prefix_fold = Fold::unrestricted(&eval, &assessor, &posing_rule);
    for r in [&r0, &r1, &r2] {
        prefix_fold.step_record(r).expect("prefix");
    }
    verify_prefix_agreement(prefix_fold.dataset(), fold.dataset(), prefix_fold.cut())
        .expect("prefix agreement");
    assert_no_posing_erased(
        prefix_fold.dataset(),
        fold.dataset(),
        prefix_fold.cut().next,
    )
    .expect("no posing erased");
}

#[test]
fn permitted_release_cut_factoring_existence_leak_and_zstd_streaming_roundtrip() {
    let eval = KernelTestEvaluator::new();
    let assessor = ConstitutiveBooleanAssessor;
    let posing_rule = FirstPxPosingRule;

    let r0 = make_began(0, 200, 2002);
    let r1 = make_opened(1, 201, RunId(Seq(0)), "pmus", "ws/private:rfq");
    let r2 = make_frame_rec(2, 202, StreamId(Seq(1)), "px:PM-RFQ-1:45/100:const:pm-1");
    let r3 = make_frame_rec(
        3,
        203,
        StreamId(Seq(1)),
        "settle:PM-RFQ-1:yes:const:rfq_closed_1",
    );

    let term = InformationTerm::pmus_rule_5_3_n_vii("general_pricing");
    let records = vec![r0.clone(), r1.clone(), r2.clone(), r3.clone()];

    let classify = |rec: &Record| {
        if rec.seq == Seq(2) {
            RecordClearance::BarredUntilReleased {
                release_key: "rfq_closed_1".to_owned(),
            }
        } else {
            RecordClearance::Permitted
        }
    };
    let mut fold = Fold::restricted(&eval, &assessor, &posing_rule, term.clone(), classify)
        .expect("restricted fold");

    let mut zst_buf: Vec<u8> = Vec::new();
    let mut writer = ZstdBatchWriter::new(Cursor::new(&mut zst_buf), 3).expect("zstd writer");
    for rec in &records {
        let batch = fold.step_record_transition(rec).expect("step");
        if rec.seq == Seq(2) {
            assert!(
                batch.newly_visible.is_empty(),
                "barred RFQ record MUST stay withheld before release cut!"
            );
        }
        if rec.seq == Seq(3) {
            assert_eq!(
                batch.newly_visible.len(),
                2,
                "both releasing event and unlocked barred record become visible at release cut!"
            );
        }
        writer
            .write_batch(&batch, &term, &[], &[])
            .expect("write zstd batch");
    }
    assert_eq!(writer.lines_written(), 4);
    let _ = writer.finish().expect("finish zstd");

    // Decompress framed `.jsonl.zst` and verify every line carries canonical `semarb-permitted-v5`!
    let decoded = zstd::stream::decode_all(Cursor::new(&zst_buf)).expect("decode zstd");
    let text = String::from_utf8(decoded).expect("utf8 jsonl");
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 4);
    for line in &lines {
        assert!(line.contains("\"schema\":\"semarb-permitted-v5\""));
    }

    // Existence-leak invariance control: tape with ONLY [r0, r1] vs tape with [r0, r1, r2(barred)]
    // MUST have BIT-IDENTICAL `PermittedPrefix` projection_digest before release!
    let cut_2 = Cut::empty()
        .after(r0.at, &r0.what)
        .unwrap()
        .after(r1.at, &r1.what)
        .unwrap();
    let cut_3 = cut_2.after(r2.at, &r2.what).unwrap();
    let (pref_no_barred, cust_no_barred) = project_permitted_prefix(
        term.clone(),
        cut_2,
        &[r0.clone(), r1.clone()],
        false,
        classify,
        |_| Vec::new(),
    )
    .expect("proj no barred");
    let (pref_with_barred, cust_with_barred) = project_permitted_prefix(
        term.clone(),
        cut_3,
        &[r0.clone(), r1.clone(), r2.clone()],
        false,
        classify,
        |_| Vec::new(),
    )
    .expect("proj with barred");
    assert_eq!(
        pref_no_barred.projection_digest(),
        pref_with_barred.projection_digest(),
        "unreleased barred RFQ leaked existence into PermittedPrefix!"
    );
    assert_eq!(cust_no_barred.barred_count_redacted, 0);
    assert_eq!(cust_with_barred.barred_count_redacted, 1);

    // 7-axis full-composition factoring positive check + failing control on divergent output!
    let lineage = CompositionLineage {
        term: term.clone(),
        query_family_digest: Digest::of(b"qf-v5"),
        posing_schedule_and_eligibility_digest: posing_rule.rule_digest(),
        admitted_target_evidence_digest: eval.version_digest(),
        init_and_loaded_state_digest: Digest::of(b"init-v5"),
        fitting_and_selection_digest: Digest::of(b"fit-v5"),
        scope_selection_digest: Digest::of(b"scope-v5"),
        randomness_seed_digest: Digest::of(b"seed-v5"),
        decision_read_digest: Digest::of(b"read-v5"),
    };
    verify_factored_composition(
        &pref_no_barred,
        &pref_with_barred,
        &lineage,
        &lineage,
        &42u64,
        &42u64,
    )
    .expect("factored ok");
    assert!(
        verify_factored_composition(
            &pref_no_barred,
            &pref_with_barred,
            &lineage,
            &lineage,
            &42u64,
            &99u64,
        )
        .is_err(),
        "divergent output under identical PermittedPrefix MUST fail factoring check!"
    );

    // Physical re-encoding semantic equivalence check!
    let mut fold_b = Fold::restricted(&eval, &assessor, &posing_rule, term, classify)
        .expect("restricted fold b");
    for rec in &records {
        fold_b.step_record(rec).expect("step b");
    }
    let pids: Vec<PosingId> = fold.dataset().posings().keys().copied().collect();
    verify_reencoding_semantic_equivalence(fold.dataset(), fold_b.dataset(), &pids)
        .expect("reencoding equivalent");
}

#[test]
fn clocks_native_5hz_precision_multihop_bridges_and_coverage_contracts() {
    // 1. Native 5Hz (`200ms`) Precision via `exact::instant::Precision::of`!
    let p_5hz = Precision::of(PosMag::from_u64(200_000_000).expect("200ms"));
    let t_k_sec = ClockInstant::new(
        clock_kalshi(),
        int_from_i64(10_000_000_000),
        precision_seconds(),
    );
    let t_k_5hz = ClockInstant::new(clock_kalshi(), int_from_i64(10_400_000_000), p_5hz);
    assert!(matches!(
        compare_instants(&t_k_sec, &t_k_5hz, &[]),
        TemporalOrder::BoundedOverlap { .. }
    ));

    // Coarse 1s bucket straddling window boundary stays `BoundaryOverlap` (never silently included!).
    let win = TimeWindow {
        clock: clock_kalshi(),
        start_ns: int_from_i64(10_500_000_000),
        end_ns: int_from_i64(20_000_000_000),
    };
    assert_eq!(
        win.classify_instant(&t_k_sec),
        WindowMembership::BoundaryOverlap
    );
    assert!(!win.certainly_contains(&t_k_sec));

    // 2. Multi-hop clock bridge (`kalshi -> host -> coinbase`) with unbounded `Int` offsets!
    let host = ClockId::HostWallUtc {
        host: "desk-host".to_owned(),
    };
    let bridges = vec![
        ClockBridge {
            from_clock: clock_kalshi(),
            to_clock: host.clone(),
            min_offset_ns: int_from_i64(100_000_000),
            max_offset_ns: int_from_i64(100_000_000),
            evidence_seqs: vec![Seq(1)],
        },
        ClockBridge {
            from_clock: host,
            to_clock: clock_cb(),
            min_offset_ns: int_from_i64(-50_000_000),
            max_offset_ns: int_from_i64(-50_000_000),
            evidence_seqs: vec![Seq(2)],
        },
    ];
    let t_a = ClockInstant::new(clock_kalshi(), int_from_i64(1_000_000_000), precision_ns());
    let t_b = ClockInstant::new(clock_cb(), int_from_i64(2_000_000_000), precision_ns());
    assert!(matches!(
        compare_instants(&t_a, &t_b, &bridges),
        TemporalOrder::StrictlyBefore { .. }
    ));

    // 3. Coverage: `AtReceipt` vs `tape/held` hole preservation + PID 33610 unverified breaks!
    let mut cov = CoverageState::new();
    let r0 = make_began(0, 300, 3003);
    let r1 = make_opened(1, 301, RunId(Seq(0)), "kalshi", "ws/v2:trade");
    let r2 = make_opened(2, 302, RunId(Seq(0)), "kalshi", "ws/v2:book");
    let r3 = Record {
        seq: Seq(3),
        at: stamp(303, 3_300),
        what: What::Stated {
            run: RunId(Seq(0)),
            channel: TAPE_HELD_CHANNEL.to_owned(),
            bytes: b"disk_floor".to_vec(),
        },
    };
    let mut cut = Cut::empty();
    for rec in [&r0, &r1, &r2, &r3] {
        cut = cut.after(rec.at, &rec.what).unwrap();
        cov.take_record(rec, cut);
    }
    let s_trade = StreamId(Seq(1));
    let s_book = StreamId(Seq(2));
    assert!(matches!(
        cov.streams[&s_trade].basis,
        WriterCoverageBasis::NativeAtReceipt { .. }
    ));

    // PID 33610 witness: missing `breaks` counter yields `UnverifiedBreaks`, NOT `ContiguousSequence`!
    let span_unverified = SequenceSpanReport {
        subscription_id: 1,
        first_seq: 1,
        last_seq: 10,
        frames_observed: 10,
        breaks: None,
        unsequenced_frames: 0,
        covered_from_seq: Seq(1),
        covered_to_seq: Seq(4),
    };
    assert!(matches!(
        classify_sequence_span(span_unverified, "kalshi_ws_v2"),
        ContinuityProof::UnverifiedBreaks { .. }
    ));

    // Even attaching a clean ContiguousSequence over `[1..4)` MUST NOT erase `tape/held` at seq 3!
    let span_clean = SequenceSpanReport {
        subscription_id: 1,
        first_seq: 1,
        last_seq: 10,
        frames_observed: 10,
        breaks: Some(0),
        unsequenced_frames: 0,
        covered_from_seq: Seq(1),
        covered_to_seq: Seq(4),
    };
    let clean_proof = classify_sequence_span(span_clean, "kalshi_ws_v2");
    assert!(matches!(
        clean_proof,
        ContinuityProof::ContiguousSequence { .. }
    ));
    cov.set_stream_attestation(s_trade, KeepClass::Whole, clean_proof.clone());
    cov.set_stream_attestation(s_book, KeepClass::Whole, clean_proof);
    assert!(
        !cov.stream_covers_unbroken(s_trade, Seq(1), Seq(4)),
        "tape/held at seq 3 MUST break unbroken coverage over [1..4)!"
    );
    // Interval `[1..3)` strictly before `tape/held` IS unbroken!
    assert!(cov.stream_covers_unbroken(s_trade, Seq(1), Seq(3)));

    // Join completeness: Whole passes, KeyedHashMod excluding a required key fails honestly!
    let keys = BTreeSet::from(["MKT-A".to_owned(), "MKT-B".to_owned()]);
    let scope = JoinScope {
        left: s_trade,
        right: s_book,
        from_seq: Seq(2),
        to_seq: Seq(3),
        required_keys: &keys,
    };
    let join_ok = check_join_completeness(
        &cov,
        scope,
        |kc, _| matches!(kc, KeepClass::Whole),
        |kc, _| matches!(kc, KeepClass::Whole),
    );
    assert!(matches!(join_ok, JoinCompleteness::Complete { .. }));
    let join_filtered = check_join_completeness(
        &cov,
        scope,
        |_, k| k == "MKT-A",
        |kc, _| matches!(kc, KeepClass::Whole),
    );
    assert!(matches!(join_filtered, JoinCompleteness::Incomplete { .. }));

    // CatalogSnapshotCoverage: authenticates on folded dataset, refuses future seq!
    let eval = KernelTestEvaluator::new();
    let mut fold = Fold::unrestricted(&eval, &ConstitutiveBooleanAssessor, &FirstPxPosingRule);
    for rec in [&r0, &r1, &r2] {
        fold.step_record(rec).expect("step");
    }
    let cat_ok = CatalogSnapshotCoverage {
        authority: "kalshi".to_owned(),
        scope_description: "active_universe".to_owned(),
        snapshot_digest: Digest::of(b"snap-v5"),
        observed_at_cut: fold.cut(),
        observed_instant: t_a.clone(),
        pagination_complete: true,
        record_seqs: vec![Seq(1), Seq(2)],
        missing_premise: None,
    };
    assert!(cat_ok
        .licenses_whole_snapshot_on(fold.dataset())
        .expect("cat ok"));
    let cat_future = CatalogSnapshotCoverage {
        record_seqs: vec![Seq(99)],
        ..cat_ok
    };
    assert!(cat_future
        .licenses_whole_snapshot_on(fold.dataset())
        .is_err());

    // Optional live check on `data/slice/tape/` if present in workspace!
    let slice_tape = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("rust/")
        .parent()
        .expect("repo/")
        .join("data/slice/tape");
    if slice_tape.exists() {
        let mut reader = tape::directory::Reader::open(&slice_tape);
        let mut cov_live = CoverageState::new();
        let mut cut_live = Cut::empty();
        let mut n = 0usize;
        while let tape::directory::Next::Record(rec) = reader.next_item().expect("read slice") {
            cut_live = cut_live.after(rec.at, &rec.what).expect("cut live");
            cov_live.take_record(&rec, cut_live);
            n += 1;
            if n >= 50 {
                break;
            }
        }
        assert!(n > 0);
    }
}

#[test]
fn three_claim_scoring_exact_q_censoring_escrow_kl_pinsker_and_kr_transport() {
    // 1. Claim A: exact `[s/n, (s+m)/n]` censoring bracket on arbitrary-precision `exact::num::Q`!
    let units = vec![
        ScoredUnit {
            posing_id: PosingId(1),
            forecast_id: ForecastId(1),
            dependence_cluster: "EV-1".to_owned(),
            issued_prob: q(8, 10),
            revealed_outcome: Some(Q::one()),
        },
        ScoredUnit {
            posing_id: PosingId(2),
            forecast_id: ForecastId(2),
            dependence_cluster: "EV-2".to_owned(),
            issued_prob: q(2, 10),
            revealed_outcome: Some(Q::zero()),
        },
        ScoredUnit {
            posing_id: PosingId(3),
            forecast_id: ForecastId(3),
            dependence_cluster: "EV-3".to_owned(),
            issued_prob: q(6, 10),
            revealed_outcome: None,
        },
    ];
    let rep = score_proper_population(Cut::empty(), &units).expect("score");
    assert_eq!(rep.eligible_n, 3);
    assert_eq!(rep.revealed_n, 2);
    assert_eq!(rep.missing_n, 1);
    assert_q_eq(rep.revealed_brier.as_ref().expect("brier"), &q(4, 100));
    // Worst-case Brier for p=0.6 is max(0.36, 0.16) = 0.36; sum = 0.04 + 0.04 + 0.36 = 0.44 / 3!
    assert_q_eq(&rep.population_brier_bracket.0, &q(8, 300));
    assert_q_eq(&rep.population_brier_bracket.1, &q(44, 300));

    // 2. Claim B: schedule-bound `EscrowEProcess` + Ville supermartingale positive & failing control!
    let mut outcomes_map = BTreeMap::new();
    outcomes_map.insert(
        "yes".to_owned(),
        OutcomePayoffRule {
            settled_factor: q(3, 2),
            unrevealed_factor: Q::one(),
        },
    );
    outcomes_map.insert(
        "no".to_owned(),
        OutcomePayoffRule {
            settled_factor: q(1, 2),
            unrevealed_factor: Q::one(),
        },
    );
    let sched = PayoffSchedule::new(outcomes_map).expect("sched");
    let fair_null = ScheduleNullLaw {
        null_law_name: "fair_coin".to_owned(),
        atoms: vec![
            ScheduleNullAtom {
                outcome_key: "yes".to_owned(),
                revealed: true,
                probability: q(1, 2),
            },
            ScheduleNullAtom {
                outcome_key: "no".to_owned(),
                revealed: true,
                probability: q(1, 2),
            },
        ],
    };
    verify_schedule_under_null_laws(&sched, std::slice::from_ref(&fair_null))
        .expect("valid supermartingale");
    // Failing control: biased null where E[factor] = 0.8*1.5 + 0.2*0.5 = 1.3 > 1 MUST be rejected!
    let violating_null = ScheduleNullLaw {
        null_law_name: "supermartingale_violation".to_owned(),
        atoms: vec![
            ScheduleNullAtom {
                outcome_key: "yes".to_owned(),
                revealed: true,
                probability: q(4, 5),
            },
            ScheduleNullAtom {
                outcome_key: "no".to_owned(),
                revealed: true,
                probability: q(1, 5),
            },
        ],
    };
    assert!(verify_schedule_under_null_laws(&sched, &[violating_null]).is_err());

    let mut proc = EscrowEProcess::new(q(10, 1)).expect("proc");
    proc.open_ticket(
        TicketOpening {
            id: TicketId(1),
            posing_id: PosingId(1),
            opened_cut: Cut::empty(),
            stake: q(4, 1),
            schedule: sched,
        },
        &[fair_null],
        None,
    )
    .expect("open");
    proc.settle_ticket(TicketId(1), Cut::empty(), "yes")
        .expect("settle");
    assert_q_eq(&proc.total_wealth().expect("wealth"), &q(12, 1));

    // 3. Observation-verified `LikelihoodKlBallCertificate` + Pinsker radius + KL enclosure!
    let mut obs_y = Vec::new();
    let mut obs_p = Vec::new();
    for i in 0..20 {
        obs_y.push(i < 14);
        obs_p.push(q(7, 10));
    }
    let cert = LikelihoodKlBallCertificate::verified_from_observations(
        &obs_y,
        &obs_p,
        q(7, 10),
        q(1, 10), // generous regret upper bound (> exact empirical regret ~0)
        q(1, 20), // alpha = 0.05 -> ln(20) ~ 2.996 -> (2.996 + 0.1) / 20 ~ 0.155
        q(1, 5),  // rho = 0.20 >= required_rho
        "scope-v5",
        "pop-v5",
    )
    .expect("hom kl cert");
    assert!(cert.is_observation_verified());
    assert!(verify_pinsker_outer_radius(&Q::one(), cert.kl_radius_upper_rho()).expect("pinsker"));
    // Failing control: claiming rho = 1/1000 < (ln(20)+R)/20 MUST fail!
    assert!(LikelihoodKlBallCertificate::verified_from_observations(
        &obs_y,
        &obs_p,
        q(7, 10),
        q(1, 10),
        q(1, 20),
        q(1, 1000),
        "scope-v5",
        "pop-v5",
    )
    .is_err());

    let enc = certify_binary_kl_enclosure(
        cert.empirical_yes_rate().clone(),
        cert.kl_radius_upper_rho().clone(),
        24,
    )
    .expect("kl enclosure");
    assert!(matches!(
        q_cmp(&enc.lo_outer, &enc.hi_outer),
        std::cmp::Ordering::Less
    ));

    // 4. Claim C: keeper-tied economics + Dataset-sealed `TrajectoryLawTransportCertificate`!
    let econ = EconomicAssessment {
        policy_id: "pol-v5".to_owned(),
        grade: EvidenceGrade::RealizedKeeperCash {
            keeper_reconciliation_cut: Cut::empty(),
            reconciliation_residual: Q::zero(),
        },
        deduplicated_executable_depth_usd: q(500, 1),
        gross_trading_pnl_usd: q(25, 1),
        venue_fees_usd: q(3, 1),
        incomplete_trade_losses_usd: q(2, 1),
        peak_funding_and_maintenance_usd: q(100, 1),
        capital_recovery: CapitalRecovery::Observed {
            completed_round_trips: 3,
            median_recovery_ns: 120_000_000_000,
            max_recovery_ns: 240_000_000_000,
        },
        baseline: Some(PublishedPriceBaseline {
            baseline_name: "kalshi_touch".to_owned(),
            payoff_spec: "binary_yes".to_owned(),
            price_basis: "mid".to_owned(),
            probability_interpretation: "risk_neutral".to_owned(),
            baseline_brier: Some(q(25, 100)),
        }),
    };
    assert_q_eq(&econ.net_cash_usd().expect("net"), &q(20, 1));

    // Build a real Fold with pre-determination RecordedForecastIssuance & settlement!
    let eval = KernelTestEvaluator::new();
    let assessor = ConstitutiveBooleanAssessor;
    let posing_rule = FirstPxPosingRule;
    let bundle_dig = Digest::of(b"bundle-v5-kr");
    let bhex = digest_to_hex(bundle_dig);
    let mut fold = Fold::unrestricted(&eval, &assessor, &posing_rule);
    fold.step_record(&make_began(0, 500, 5005)).expect("r0");
    fold.step_record(&make_opened(1, 501, RunId(Seq(0)), "kalshi", "ws/v2:trade"))
        .expect("r1");
    let b_pose = fold
        .step_record_transition(&make_frame_rec(
            2,
            502,
            StreamId(Seq(1)),
            "px:KR-1:55/100:const:kr-occ-1",
        ))
        .expect("r2");
    let pid = b_pose.new_posings[0].id;
    let selected_cut = fold.cut();
    // Seq 3: constitutive pre-determination forecast issuance!
    fold.step_record(&make_frame_rec(
        3,
        503,
        StreamId(Seq(1)),
        &format!("forecast:{}:1:scope-v5:7/10:{bhex}", pid.0),
    ))
    .expect("r3");
    // Seq 4: constitutive settlement + assessment!
    fold.step_record(&make_frame_rec(
        4,
        504,
        StreamId(Seq(1)),
        "settle:KR-1:yes:const",
    ))
    .expect("r4");
    let _ = fold.assess_at_current_cut(pid, None, None).expect("assess");
    let issued_cut = fold.cut();

    let issuance =
        RecordedForecastIssuance::verified_on(fold.dataset(), pid, ForecastId(1), Seq(3))
            .expect("verified issuance");
    let t_outcomes = vec![
        TrajectoryOutcome::new("both_fill", q(1, 1), Q::zero(), 10_000_000_000).expect("o1"),
        TrajectoryOutcome::new("miss", q(-2, 1), q(10, 1), 30_000_000_000).expect("o2"),
    ];
    let t_laws = vec![TrajectoryCredalLaw::new("L1", vec![q(4, 5), q(1, 5)]).expect("l1")];
    let kr = TrajectoryLawTransportCertificate::verified_on(
        fold.dataset(),
        bundle_dig,
        "scope-v5",
        "pop-v5",
        selected_cut,
        issued_cut,
        TrajectoryConditioningPredicate::verified(
            "pred-v5",
            "kalshi_crypto_15m",
            Digest::of(b"pred-v5"),
        )
        .expect("pred"),
        t_outcomes,
        t_laws,
        q_ratio_u64(1, 20).expect("tv"),
        (q(0, 1), q(1, 1)),
        Digest::of(b"transport-proof-v5"),
        &[issuance],
    )
    .expect("kr cert");
    let (net_lo, net_hi) = kr.net_cash_expectation_bracket().expect("bracket");
    assert!(matches!(q_cmp(&net_lo, &net_hi), std::cmp::Ordering::Less));
    assert_q_eq(&kr.worst_prefix_downside_upper_bound(), &q(10, 1));
    assert_eq!(kr.resolved_issuance_count(), 1);
}

// =================================================================================================
// 6. LIVE Kernel-Minted `exact::history::Occurrence` End-to-End Integration Across All 6 Templated
//    Mechanisms (`compile` -> `fit` -> `establish` -> `Fold` -> `ZstdBatchWriter`) + 2-Valued
//    `RecordEvaluation::NotAsDescribed` Coverage Break (ZERO feature flags, ZERO manual Cut!)
// =================================================================================================

fn ex_text(s: &str) -> ExactText {
    ExactText::from_bytes(s.as_bytes())
}

fn tn_text(s: &str) -> TreeNode {
    TreeNode::Text { bytes: ex_text(s) }
}

fn tn_num(s: &str) -> TreeNode {
    TreeNode::Number { bytes: ex_text(s) }
}

fn tn_obj(members: Vec<(&str, TreeNode)>) -> TreeNode {
    TreeNode::Object {
        members: members
            .into_iter()
            .map(|(k, v)| TreeMember {
                key: ex_text(k),
                value: v,
            })
            .collect(),
    }
}

fn tn_arr(items: Vec<TreeNode>) -> TreeNode {
    TreeNode::Array { items }
}

fn sh_obj(members: Vec<Part>) -> Shape {
    Shape::Object {
        members,
        additional: Additional::Absent,
    }
}

fn sh_always(k: &str, shape: Shape) -> Part {
    Part::Of {
        key: ex_text(k),
        presence: Presence::Always,
        shape,
    }
}

fn sh_tok(read: Binding) -> Shape {
    Shape::Token {
        read,
        also: Vec::new(),
        unsaid: Opt::None,
    }
}

fn sh_key(reg: &str) -> Shape {
    sh_tok(Binding::Key {
        registry: ex_text(reg),
        written: DescWritten::Text,
    })
}

fn sh_num(measure: Measure) -> Shape {
    sh_tok(Binding::Number {
        written: DescWritten::Text,
        exponents: Exponents::None,
        scale: PosQ::one(),
        measure,
    })
}

fn sh_num_count() -> Shape {
    sh_tok(Binding::Number {
        written: DescWritten::Number,
        exponents: Exponents::None,
        scale: PosQ::one(),
        measure: Measure::Stated {
            numerator: StatedDimension::Count,
            denominator: Opt::None,
        },
    })
}

fn sh_code(reg: &str, code: &str) -> Code {
    Code {
        registry: ex_text(reg),
        code: ex_text(code),
    }
}

fn sh_stated(reg: &str, code: &str) -> NameSlot {
    NameSlot::Stated {
        code: sh_code(reg, code),
    }
}

fn sh_the_num(out: usize, at: usize) -> NumberSlot {
    NumberSlot {
        inputs: vec![NumberAt { out, at }],
        expr: ScalarExpr::Input { name: 0 },
    }
}

fn sh_usd_unit() -> UnitSlot {
    UnitSlot {
        numerator: StatedDimension::Asset {
            asset: AssetFrom::Stated {
                asset: sh_code("asset", "USD"),
            },
        },
        denominator: Opt::None,
    }
}

fn sh_sec_instant(clock_code: &str, num_at: usize) -> DescInstant {
    let sec = Precision::of(PosMag::from_u64(1_000_000_000).expect("1s > 0"));
    DescInstant {
        clock: sh_code("clock", clock_code),
        precision: sec.clone(),
        made: Made::Count {
            count: NumberAt { out: 0, at: num_at },
            step: sec,
        },
    }
}

fn mint_from_kernel(desc: Description, frame: &TreeNode) -> Result<Vec<Given>, String> {
    let row = compile_row(desc).expect("test description MUST compile cleanly as an exact::Row");
    match fit(&row, frame) {
        Fitted::As { scope } => Ok(establish(&row, &scope).entries),
        Fitted::Not { place } => Err(format!("not_as_described_at_depth_{}", place.len())),
    }
}

fn mint_six_mechanism_occurrences() -> Vec<(String, Given)> {
    let mut out: Vec<(String, Given)> = Vec::new();
    let root_key = |reg: &str, at: usize| Key {
        registry: ex_text(reg),
        first: KeyAt { out: 0, at },
        more: Vec::new(),
        at: Opt::None,
        seq: Opt::None,
    };

    // 1. Publisher: Number + Code + Instant in ONE kernel-verified frame!
    let pub_desc = Description {
        message: Group {
            shape: sh_obj(vec![
                sh_always("id", sh_key("pub.id")),
                sh_always("px", sh_num(Measure::SubjectPrice)),
                sh_always("status", sh_key("pub.status")),
                sh_always("ts", sh_num_count()),
            ]),
            instants: vec![sh_sec_instant("pub.utc", 1)],
        },
        outputs: vec![
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("pub.num", 0),
                valid: Opt::Some {
                    value: InstantAt { out: 0, at: 0 },
                },
                written: Template::Publisher {
                    party: sh_stated("party", "coinbase"),
                    quantity: sh_stated("quantity", "BTC-USD"),
                    entry: ReportTemplate::Number {
                        value: sh_the_num(0, 0),
                        in_unit: sh_usd_unit(),
                        revises: Opt::None,
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("pub.code", 0),
                valid: Opt::Some {
                    value: InstantAt { out: 0, at: 0 },
                },
                written: Template::Publisher {
                    party: sh_stated("party", "milestone"),
                    quantity: sh_stated("quantity", "status"),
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
                key: root_key("pub.inst", 0),
                valid: Opt::Some {
                    value: InstantAt { out: 0, at: 0 },
                },
                written: Template::Publisher {
                    party: sh_stated("party", "schedule"),
                    quantity: sh_stated("quantity", "expiry"),
                    entry: ReportTemplate::Instant {
                        at: InstantAt { out: 0, at: 0 },
                        revises: Opt::None,
                    },
                },
            },
        ],
    };
    let pub_frame = tn_obj(vec![
        ("id", tn_text("p1")),
        ("px", tn_text("90135.25")),
        ("status", tn_text("scheduled")),
        ("ts", tn_num("1798070400")),
    ]);
    for g in mint_from_kernel(pub_desc, &pub_frame).expect("publisher mint") {
        out.push(("kernel.publisher".to_owned(), g));
    }

    // 2. Power: Fix + Halt + Amend (with ParamValue::Flag!)
    let power_desc = Description {
        message: Group {
            shape: sh_obj(vec![
                sh_always("mkt", sh_key("kalshi.mkt")),
                sh_always("val", sh_num(Measure::SubjectPrice)),
                sh_always("halted", sh_tok(Binding::Flag)),
            ]),
            instants: Vec::new(),
        },
        outputs: vec![
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("power.fix", 0),
                valid: Opt::None,
                written: Template::Power {
                    agreement: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    provision: ProvisionSlot {
                        source: sh_stated("source", "kalshi.rules"),
                        locator: TextSlot::Stated {
                            stated: ex_text("rule 7.1"),
                        },
                    },
                    entry: ExerciseTemplate::Fix {
                        value: sh_the_num(0, 0),
                        in_unit: sh_usd_unit(),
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
                key: root_key("power.halt", 0),
                valid: Opt::None,
                written: Template::Power {
                    agreement: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    provision: ProvisionSlot {
                        source: sh_stated("source", "kalshi.rules"),
                        locator: TextSlot::Stated {
                            stated: ex_text("rule 8.0"),
                        },
                    },
                    entry: ExerciseTemplate::Halt {
                        halted: FlagSlot::At {
                            flag: FlagAt { out: 0, at: 0 },
                        },
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("power.amend", 0),
                valid: Opt::None,
                written: Template::Power {
                    agreement: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    provision: ProvisionSlot {
                        source: sh_stated("source", "kalshi.rules"),
                        locator: TextSlot::Stated {
                            stated: ex_text("rule 9.2"),
                        },
                    },
                    entry: ExerciseTemplate::Amend {
                        updated_params: vec![ParamSlot {
                            quantity: sh_stated("term", "exclusive"),
                            value: ValueSlot::Flag {
                                flag: FlagSlot::At {
                                    flag: FlagAt { out: 0, at: 0 },
                                },
                            },
                        }],
                    },
                },
            },
        ],
    };
    let power_frame = tn_obj(vec![
        ("mkt", tn_text("KXBTC-15M")),
        ("val", tn_text("1.00")),
        ("halted", TreeNode::Flag { value: true }),
    ]);
    for g in mint_from_kernel(power_desc, &power_frame).expect("power mint") {
        out.push(("kernel.power".to_owned(), g));
    }

    // 3. Venue: BookSnapshot + LevelNow + LevelChange + RowInserted + RowDeleted + Trade(legs) +
    //           Fill + InterestStep + ListingTerms(ParamValue::Flag) + VenueEntry::Attestation!
    let lvl_group = Group {
        shape: Shape::Tuple {
            parts: vec![
                sh_num(Measure::SubjectPrice),
                sh_num(Measure::SubjectQuantity),
            ],
        },
        instants: Vec::new(),
    };
    let leg_group = Group {
        shape: sh_obj(vec![
            sh_always("inst", sh_key("asset")),
            sh_always("sq", sh_num(Measure::SubjectQuantity)),
        ]),
        instants: Vec::new(),
    };
    let venue_desc = Description {
        message: Group {
            shape: sh_obj(vec![
                sh_always("mkt", sh_key("kalshi.mkt")),
                sh_always("tid", sh_key("kalshi.trade")),
                sh_always("px", sh_num(Measure::SubjectPrice)),
                sh_always("qty", sh_num(Measure::SubjectQuantity)),
                sh_always("delta", sh_num(Measure::SubjectQuantity)),
                sh_always(
                    "pos",
                    sh_tok(Binding::Count {
                        written: DescWritten::Number,
                        exponents: Exponents::None,
                    }),
                ),
                sh_always("excl", sh_tok(Binding::Flag)),
                sh_always(
                    "bids",
                    Shape::List {
                        element: Box::new(lvl_group.clone()),
                    },
                ),
                sh_always(
                    "asks",
                    Shape::List {
                        element: Box::new(lvl_group),
                    },
                ),
                sh_always(
                    "legs",
                    Shape::List {
                        element: Box::new(leg_group),
                    },
                ),
            ]),
            instants: Vec::new(),
        },
        outputs: vec![
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.snap", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::BookSnapshot {
                        protocol: sh_stated("protocol", "clob"),
                        bids: Levels {
                            list: 0,
                            when: Condition::Always,
                            each: LevelSlots {
                                price: sh_the_num(0, 0),
                                qty: sh_the_num(0, 1),
                            },
                        },
                        asks: Levels {
                            list: 1,
                            when: Condition::Always,
                            each: LevelSlots {
                                price: sh_the_num(0, 0),
                                qty: sh_the_num(0, 1),
                            },
                        },
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.lnow", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::LevelNow {
                        protocol: sh_stated("protocol", "clob"),
                        side: SideSlot::Stated { side: Side::Buy },
                        price: sh_the_num(0, 0),
                        qty: sh_the_num(0, 1),
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.lchg", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::LevelChange {
                        protocol: sh_stated("protocol", "clob"),
                        side: SideSlot::Stated { side: Side::Sell },
                        price: sh_the_num(0, 0),
                        by: sh_the_num(0, 2),
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.rins", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::RowInserted {
                        protocol: sh_stated("protocol", "ibkr.l2"),
                        side: SideSlot::Stated { side: Side::Buy },
                        position: CountSlot::At {
                            count: CountAt { out: 0, at: 0 },
                        },
                        price: sh_the_num(0, 0),
                        qty: sh_the_num(0, 1),
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.rdel", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::RowDeleted {
                        protocol: sh_stated("protocol", "ibkr.l2"),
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
                key: root_key("v.trade", 1),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::Trade {
                        protocol: sh_stated("protocol", "clob"),
                        trade_id: CodeSlot::At {
                            key: KeyAt { out: 0, at: 1 },
                        },
                        aggressor_side: SideSlot::Stated { side: Side::Buy },
                        price: sh_the_num(0, 0),
                        qty: sh_the_num(0, 1),
                        legs: Opt::Some {
                            value: Legs {
                                list: 2,
                                each: LegSlots {
                                    instrument: NameSlot::At {
                                        key: KeyAt { out: 0, at: 0 },
                                    },
                                    signed_qty: sh_the_num(0, 0),
                                    price: Opt::None,
                                },
                            },
                        },
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.fill", 1),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::Fill {
                        interest: sh_stated("order", "ord-1"),
                        account: sh_stated("account", "acct-1"),
                        liquidity_role: Opt::Some {
                            value: sh_stated("role", "maker"),
                        },
                        trade_id: CodeSlot::At {
                            key: KeyAt { out: 0, at: 1 },
                        },
                        price: sh_the_num(0, 0),
                        qty: sh_the_num(0, 1),
                        delivered_legs: Opt::None,
                        spawned_interest: Opt::None,
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.step", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::InterestStep {
                        interest: sh_stated("rfq", "rfq-1"),
                        protocol: sh_stated("protocol", "rfq"),
                        step: sh_stated("step", "created"),
                        account: Opt::None,
                        fields: vec![NamedSlot {
                            quantity: sh_stated("quantity", "price"),
                            value: sh_the_num(0, 0),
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
                key: root_key("v.terms", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::ListingTerms {
                        params: vec![ParamSlot {
                            quantity: sh_stated("term", "exclusive"),
                            value: ValueSlot::Flag {
                                flag: FlagSlot::At {
                                    flag: FlagAt { out: 0, at: 0 },
                                },
                            },
                        }],
                        trading_state: Opt::Some {
                            value: sh_stated("status", "online"),
                        },
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("v.att", 0),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::Attestation {
                        projection: sh_stated("stat", "volume"),
                        value: sh_the_num(0, 1),
                    },
                },
            },
        ],
    };
    let venue_frame = tn_obj(vec![
        ("mkt", tn_text("KXBTC-15M")),
        ("tid", tn_text("tr-99")),
        ("px", tn_text("0.55")),
        ("qty", tn_text("25")),
        ("delta", tn_text("-10")),
        ("pos", tn_num("0")),
        ("excl", TreeNode::Flag { value: true }),
        ("bids", tn_arr(vec![tn_arr(vec![tn_text("0.54"), tn_text("100")])])),
        ("asks", tn_arr(vec![tn_arr(vec![tn_text("0.56"), tn_text("120")])])),
        (
            "legs",
            tn_arr(vec![tn_obj(vec![
                ("inst", tn_text("KXBTC-YES")),
                ("sq", tn_text("25")),
            ])]),
        ),
    ]);
    for g in mint_from_kernel(venue_desc, &venue_frame).expect("venue mint") {
        out.push(("kernel.venue".to_owned(), g));
    }

    // 4. Keeper: Posting + Attestation!
    let keeper_desc = Description {
        message: Group {
            shape: sh_obj(vec![
                sh_always("acct", sh_key("account")),
                sh_always("cause", sh_key("cause")),
                sh_always("amt", sh_num(Measure::SubjectQuantity)),
                sh_always("bal", sh_num(Measure::SubjectQuantity)),
            ]),
            instants: Vec::new(),
        },
        outputs: vec![
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("k.post", 1),
                valid: Opt::None,
                written: Template::Keeper {
                    account: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: KeeperTemplate::Posting {
                        term: ProvisionSlot {
                            source: sh_stated("source", "fee.sched"),
                            locator: TextSlot::Stated {
                                stated: ex_text("sec 2"),
                            },
                        },
                        cause: CodeSlot::At {
                            key: KeyAt { out: 0, at: 1 },
                        },
                        asset: sh_stated("asset", "USD"),
                        target: TargetSlot::Balance,
                        posted: sh_the_num(0, 0),
                        resulting_balance: Opt::Some {
                            value: sh_the_num(0, 1),
                        },
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("k.att", 0),
                valid: Opt::None,
                written: Template::Keeper {
                    account: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: KeeperTemplate::Attestation {
                        projection: sh_stated("quantity", "balance"),
                        asset: sh_stated("asset", "USD"),
                        valuation_basis: sh_stated("quantity", "cash"),
                        value: sh_the_num(0, 1),
                        in_unit: sh_usd_unit(),
                        prospective_act: Opt::None,
                    },
                },
            },
        ],
    };
    let keeper_frame = tn_obj(vec![
        ("acct", tn_text("ACCT-MAIN")),
        ("cause", tn_text("fill-99")),
        ("amt", tn_text("-0.55")),
        ("bal", tn_text("154.90")),
    ]);
    for g in mint_from_kernel(keeper_desc, &keeper_frame).expect("keeper mint") {
        out.push(("kernel.keeper".to_owned(), g));
    }

    // 5. Issuer: VersionIssued + Withdrawn!
    let issuer_desc = Description {
        message: Group {
            shape: sh_obj(vec![
                sh_always("src", sh_key("source")),
                sh_always("dig", sh_tok(Binding::Digest)),
                sh_always("ts", sh_num_count()),
            ]),
            instants: vec![sh_sec_instant("issuer.utc", 0)],
        },
        outputs: vec![
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("iss.issued", 0),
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
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("iss.withdrawn", 0),
                valid: Opt::Some {
                    value: InstantAt { out: 0, at: 0 },
                },
                written: Template::Issuer {
                    source: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: IssuerTemplate::Withdrawn {
                        version: VersionSlot {
                            source: NameSlot::At {
                                key: KeyAt { out: 0, at: 0 },
                            },
                            digest: DigestAt { out: 0, at: 0 },
                        },
                        effective_at: InstantAt { out: 0, at: 0 },
                    },
                },
            },
        ],
    };
    let issuer_frame = tn_obj(vec![
        ("src", tn_text("kalshi.rules")),
        (
            "dig",
            TreeNode::Text {
                bytes: ExactText::from_bytes(&[0x3cu8; 32]),
            },
        ),
        ("ts", tn_num("1798070500")),
    ]);
    for g in mint_from_kernel(issuer_desc, &issuer_frame).expect("issuer mint") {
        out.push(("kernel.issuer".to_owned(), g));
    }

    // 6. Parties: RoleAssigned + Ended!
    let parties_desc = Description {
        message: Group {
            shape: sh_obj(vec![
                sh_always("ag", sh_key("agreement")),
                sh_always("ts", sh_num_count()),
            ]),
            instants: vec![sh_sec_instant("parties.utc", 0)],
        },
        outputs: vec![
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("par.role", 0),
                valid: Opt::Some {
                    value: InstantAt { out: 0, at: 0 },
                },
                written: Template::Parties {
                    agreement: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: PartiesTemplate::RoleAssigned {
                        role: sh_stated("role", "clearing_house"),
                        party: sh_stated("party", "OCC"),
                        effective_at: InstantAt { out: 0, at: 0 },
                    },
                },
            },
            Output {
                scope: Vec::new(),
                condition: Condition::Always,
                key: root_key("par.ended", 0),
                valid: Opt::Some {
                    value: InstantAt { out: 0, at: 0 },
                },
                written: Template::Parties {
                    agreement: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: PartiesTemplate::Ended {
                        effective_at: InstantAt { out: 0, at: 0 },
                    },
                },
            },
        ],
    };
    let parties_frame = tn_obj(vec![
        ("ag", tn_text("KXBTC-15M")),
        ("ts", tn_num("1798070600")),
    ]);
    for g in mint_from_kernel(parties_desc, &parties_frame).expect("parties mint") {
        out.push(("kernel.parties".to_owned(), g));
    }

    out
}

struct LiveKernelEvaluator {
    by_seq: BTreeMap<u64, Result<(String, Given), (String, String)>>,
}

impl RawRecordEvaluator for LiveKernelEvaluator {
    fn version_digest(&self) -> Digest {
        Digest::of(b"live-kernel-occurrence-evaluator-v5")
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        stream: Option<&Opened>,
        cut_after: Cut,
    ) -> Result<RecordEvaluation, DatasetError> {
        let Some(entry) = self.by_seq.get(&record.seq.0) else {
            return Ok(RecordEvaluation::What(Vec::new()));
        };
        match entry {
            Ok((row_id, given)) => {
                let valid_time = match &given.valid {
                    Opt::Some { value } => Some(ClockInstant::from_utc(value)),
                    Opt::None => None,
                };
                let lineage = match stream {
                    Some(o) => vec![o.origin.clone(), o.channel.clone()],
                    None => vec!["kernel".to_owned()],
                };
                let ea = EstablishedAssertion::from_world_occurrence(
                    record.seq,
                    EntryOrigin {
                        valid_time,
                        row_id: row_id.clone(),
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
                );
                Ok(RecordEvaluation::What(vec![ea]))
            }
            Err((of, place)) => Ok(RecordEvaluation::NotAsDescribed {
                of: of.clone(),
                place: place.clone(),
            }),
        }
    }
}

#[test]
fn live_kernel_minted_occurrences_across_all_six_mechanisms_and_not_as_described_coverage_break() {
    let minted = mint_six_mechanism_occurrences();
    assert_eq!(
        minted.len(),
        20,
        "expected 20 genuine kernel-minted Occurrences across all 6 templated mechanisms"
    );

    // Verify all 6 distinct templated mechanisms are genuinely represented!
    let mut seen_mechs: BTreeSet<&'static str> = BTreeSet::new();
    for (_, g) in &minted {
        let m = match &g.occurrence.written {
            HistoryWritten::Publisher { .. } => "Publisher",
            HistoryWritten::Power { .. } => "Power",
            HistoryWritten::Venue { .. } => "Venue",
            HistoryWritten::Rail { .. } => "Rail",
            HistoryWritten::Keeper { .. } => "Keeper",
            HistoryWritten::Issuer { .. } => "Issuer",
            HistoryWritten::Parties { .. } => "Parties",
        };
        seen_mechs.insert(m);
    }
    assert_eq!(seen_mechs.len(), 6);

    // Also mint a genuine `Fitted::Not` from `exact::fit::fit` to drive `NotAsDescribed`!
    let strict_desc = Description {
        message: Group {
            shape: sh_obj(vec![sh_always("price", sh_num(Measure::SubjectPrice))]),
            instants: Vec::new(),
        },
        outputs: Vec::new(),
    };
    let bad_frame = tn_obj(vec![("price", TreeNode::Flag { value: false })]);
    let fit_err = mint_from_kernel(strict_desc, &bad_frame)
        .expect_err("type-mismatched frame MUST fail exact::fit::fit");

    // Write a REAL tape via `tape::directory::Appender` (ZERO manual Cut literals!).
    let tape_dir = std::env::temp_dir().join(format!(
        "semarb_dataset_live_kernel_6mech_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tape_dir);
    std::fs::create_dir_all(&tape_dir).expect("mkdir");
    let mut app = Appender::open(&tape_dir, 3, 1 << 20).expect("open appender");
    let s0 = app
        .append(stamp(100, 100), &What::Began(at_receipt_run(777)))
        .expect("began");
    let s1 = app
        .append(
            stamp(101, 200),
            &What::Opened(Opened {
                run: RunId(s0),
                origin: "kalshi".to_owned(),
                channel: "ws/v2:kernel".to_owned(),
                carried: Carried::Connection {
                    transport: "wss".to_owned(),
                    endpoint: "wss://kalshi.test/v2".to_owned(),
                },
            }),
        )
        .expect("opened");
    let mut by_seq: BTreeMap<u64, Result<(String, Given), (String, String)>> = BTreeMap::new();
    let mut seq_cursor = 102u64;
    for (row_id, g) in minted {
        let s = app
            .append(
                stamp(seq_cursor, seq_cursor * 10),
                &What::Received {
                    stream: StreamId(s1),
                    frame: Frame {
                        kind: 1,
                        bytes: row_id.as_bytes().to_vec(),
                    },
                },
            )
            .expect("append world");
        by_seq.insert(s.0, Ok((row_id, g)));
        seq_cursor += 1;
    }
    let bad_seq = app
        .append(
            stamp(seq_cursor, seq_cursor * 10),
            &What::Received {
                stream: StreamId(s1),
                frame: Frame {
                    kind: 1,
                    bytes: b"bad_frame".to_vec(),
                },
            },
        )
        .expect("append bad");
    by_seq.insert(bad_seq.0, Err(("Row(0)".to_owned(), fit_err)));
    seq_cursor += 1;
    let tail_seq = app
        .append(
            stamp(seq_cursor, seq_cursor * 10),
            &What::Received {
                stream: StreamId(s1),
                frame: Frame {
                    kind: 1,
                    bytes: b"noop_after_bad".to_vec(),
                },
            },
        )
        .expect("append tail");
    let _ = app.mark(stamp(seq_cursor + 1, 9999)).expect("mark");
    drop(app);

    let eval = LiveKernelEvaluator { by_seq };
    let assessor = ConstitutiveBooleanAssessor;
    let posing_rule = FirstPxPosingRule;
    let fold = Fold::unrestricted(&eval, &assessor, &posing_rule);
    let mut exporter = PermittedTapeExporter::open(fold, &tape_dir);

    let mut zst_buf = Vec::new();
    let mut writer = ZstdBatchWriter::new(Cursor::new(&mut zst_buf), 3).expect("zst");
    let mut total_world_emitted = 0usize;
    let mut saw_undescribed = false;

    while let Some(batch) = exporter.next_transition().expect("step") {
        for a in &batch.newly_visible {
            match a.payload() {
                AssertionPayload::World(_) => total_world_emitted += 1,
                AssertionPayload::Protocol(ProtocolObservation::UndescribedFrame { .. }) => {
                    saw_undescribed = true;
                }
                AssertionPayload::Protocol(_) | AssertionPayload::DeskReader(_) => {}
            }
        }
        writer
            .write_batch(&batch, &InformationTerm::Unrestricted, &[], &[])
            .expect("write zst");
    }
    let _ = writer.finish().expect("finish zst");
    let mut fold = exporter.into_fold();

    assert_eq!(total_world_emitted, 20);
    assert!(saw_undescribed);
    assert_eq!(
        fold.coverage()
            .undescribed_counts_by_channel
            .get(&("kalshi".to_owned(), "ws/v2:kernel".to_owned())),
        Some(&1)
    );

    // Even if a contiguous sequence attestation claims to span the whole stream, `NotAsDescribed`
    // at `bad_seq` MUST keep earlier prefix `[s1..bad_seq)` valid while BREAKING every interval
    // ending after `bad_seq`!
    let full_end = Seq(tail_seq.0 + 1);
    fold.coverage_mut().set_stream_attestation(
        StreamId(s1),
        KeepClass::Whole,
        classify_sequence_span(
            SequenceSpanReport {
                subscription_id: 1,
                first_seq: 1,
                last_seq: full_end.0 - s1.0,
                frames_observed: full_end.0 - s1.0,
                breaks: Some(0),
                unsequenced_frames: 0,
                covered_from_seq: s1,
                covered_to_seq: full_end,
            },
            "kalshi.seq.v2",
        ),
    );
    assert!(
        fold.coverage()
            .stream_covers_unbroken(StreamId(s1), s1, bad_seq),
        "clean prefix strictly before NotAsDescribed MUST stay covered"
    );
    assert!(
        !fold
            .coverage()
            .stream_covers_unbroken(StreamId(s1), s1, full_end),
        "NotAsDescribed MUST break stream coverage across any interval reaching it"
    );
    assert!(
        !fold
            .coverage()
            .stream_covers_unbroken(StreamId(s1), Seq(bad_seq.0 + 1), full_end),
        "NotAsDescribed MUST break stream coverage from that record onward"
    );

    // Decompress `.jsonl.zst` and verify every new 7e873af variant serialized losslessly!
    let raw_jsonl = zstd::stream::decode_all(Cursor::new(&zst_buf)).expect("decode zst");
    let jsonl_str = std::str::from_utf8(&raw_jsonl).expect("utf8");
    for needle in [
        "\"mechanism\":\"Publisher\"",
        "\"reported\":{\"kind\":\"Number\"",
        "\"reported\":{\"kind\":\"Code\"",
        "\"reported\":{\"kind\":\"Instant\"",
        "\"mechanism\":\"Power\"",
        "\"kind\":\"Fix\"",
        "\"kind\":\"Halt\"",
        "\"kind\":\"Amend\"",
        "\"kind\":\"Flag\",\"value\":true",
        "\"mechanism\":\"Venue\"",
        "\"kind\":\"BookSnapshot\"",
        "\"kind\":\"LevelNow\"",
        "\"kind\":\"LevelChange\"",
        "\"kind\":\"RowInserted\"",
        "\"kind\":\"RowDeleted\"",
        "\"kind\":\"Trade\"",
        "\"kind\":\"Fill\"",
        "\"kind\":\"InterestStep\"",
        "\"kind\":\"ListingTerms\"",
        "\"kind\":\"Attestation\"",
        "\"mechanism\":\"Keeper\"",
        "\"kind\":\"Posting\"",
        "\"mechanism\":\"Issuer\"",
        "\"kind\":\"VersionIssued\"",
        "\"kind\":\"Withdrawn\"",
        "\"mechanism\":\"Parties\"",
        "\"kind\":\"RoleAssigned\"",
        "\"kind\":\"Ended\"",
        "\"kind\":\"UndescribedFrame\"",
    ] {
        assert!(
            jsonl_str.contains(needle),
            "decompressed .jsonl.zst missing expected 7e873af payload token: {needle}"
        );
    }

    let _ = std::fs::remove_dir_all(&tape_dir);
}
