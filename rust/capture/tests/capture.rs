//! Acceptance and negative-control witness suite for `desk record`
//! (`2026-12-07-capture.md` §4 & `2026-12-07-capture-review.md` §8).

use std::collections::{BTreeMap, BTreeSet};
use std::io::{Read as _, Write as _};
use std::net::{TcpListener, UdpSocket};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use aws_lc_rs::digest::{self as aws_digest};
use aws_lc_rs::rand::SystemRandom;
use aws_lc_rs::signature::Ed25519KeyPair;
use base64::engine::general_purpose::STANDARD;
use base64::Engine as _;
use capture::graph::{
    hash_key_u64, in_hash_class, ChosenLegSetTracker, EdgeKey, GraphDelta, GraphDiscrepancy,
    GraphSnapshot, ObservationEvidence, ReleasedObservation, SlotRotator, VersionedGraph,
};
use capture::host_disk::{available_bytes, check_disk_guard};
use capture::plan::{
    AllowanceSpec, AuthSpec, CapturePlan, ChosenSetSignal, DiskGuard, EntryAuthority, PlanEntry,
    PlanTapeSettings, RootRule, StreamForm, SubscriptionMode, TransportConfig, TransportKind,
};
use capture::statements::{
    ActIntent, ActStatement, CursorStatement, EncodedGraphDelta, FrontierStatement,
    GovernanceRuleStatement, GraphDeltaStatement, HandoffResult, HandoffStatement,
    HostDiskDecision, HostReadingStatement, IssuedAuthority, MissingDependency, OutcomeKind,
    OutcomeStatement, PassedOverStatement, PlanStatement, RotationStatement, SeqSpan, TraceEntry,
    TraceReply, Trigger, CHANNEL_ACT, CHANNEL_GRAPH_DELTA, CHANNEL_HANDOFF, CHANNEL_HOST,
    CHANNEL_OUTCOME, CHANNEL_PASSED_OVER, CHANNEL_PLAN,
};
use capture::stream_runner::{
    run_http1_read_pooled, FrameProjection, FrameProjector, OutboundPayload, PreFilterTracker,
    SeqField,
};
use capture::supervisor::{
    check_trace_against_state, replay_verify, AcquisitionPolicy, IssueOutcome, RecordingView,
    ReplayMismatch, StateView, Supervisor, SupervisorError, SyncMode, TraceValidity,
};
use capture::{run_record_session, CaptureEngine, PlanPolicy, RecordRuntime};
use codec::rows_description::LoadedCatalog;

/// The compiled catalog the recorder is built from.
fn catalog() -> &'static LoadedCatalog {
    static CATALOG: std::sync::OnceLock<LoadedCatalog> = std::sync::OnceLock::new();
    CATALOG.get_or_init(|| {
        capture::load_catalog(
            &PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows/compiled/pure.json"),
        )
        .expect("the compiled catalog")
    })
}

/// The plan the recorder is run on: the file `plans/default.json`, the one copy of it.
fn default_plan() -> CapturePlan {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("plans/default.json");
    let bytes = std::fs::read(&path).expect("plans/default.json is in the tree");
    CapturePlan::parse_json(&bytes).expect("the plan").0
}
use rustls::ServerConnection;
use rustls_pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use tape::directory::{self, Next};
use tape::encoding::Fault;
use tape::this_run;
use tape::receipt::{self, Clock, Settings};
use tape::record::{Cut, Digest, Frame, Seq, Stamp, StreamId, What, Why};
use wire::tls::TrustStore;
use wire::ws;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::SeqCst);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("semarb-desk-capture-{tag}-{pid}-{n}"));
    if dir.exists() {
        std::fs::remove_dir_all(&dir).expect("clean prior test dir");
    }
    std::fs::create_dir_all(&dir).expect("create test dir");
    dir
}

fn fixed_clock(start_ns: u64) -> Clock {
    let counter = Arc::new(AtomicU64::new(start_ns));
    Arc::new(move || {
        let t = counter.fetch_add(1_000_000, Ordering::SeqCst);
        Stamp {
            wall_ns: 1_796_600_000_000_000_000 + t,
            monotonic_ns: t,
        }
    })
}

fn sample_plan(mark_every_ms: u64) -> CapturePlan {
    CapturePlan {
        plan_version: 1,
        rows_version: "2026-12-07-test".to_owned(),
        divisibility_chain: vec![1, 2, 4, 20],
        tape: PlanTapeSettings {
            level: 3,
            segment_bytes: 8 * 1024 * 1024,
            mark_every_ms,
            hold_bytes: 8 * 1024 * 1024,
        },
        disk_guard: DiskGuard {
            free_floor_bytes: 1_024,
            margin_bytes: 1_024,
            check_every_ms: 25,
        },
        transport_config: TransportConfig::default(),
        allowances: vec![AllowanceSpec {
            key: "test_ws".to_owned(),
            max_concurrent: 2,
            max_per_window: 10,
            window_ms: 60_000,
        }],
        entries: vec![PlanEntry {
            id: "stream_a".to_owned(),
            origin: "loopback".to_owned(),
            channel: "loopback/ws:test".to_owned(),
            form: StreamForm::NumberedPerSubscription,
            transport: TransportKind::WebSocketTls,
            endpoint: "wss://localhost/ws".to_owned(),
            connect_addr: "127.0.0.1:0".to_owned(),
            server_name: "localhost".to_owned(),
            allowance_key: "test_ws".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "DUR416015".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 5_000,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: None,
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        }],
    }
}

// =================================================================================================
// 1. Plan grammar, divisibility chain validation, unknown-field rejection & statement codecs
// =================================================================================================

#[test]
fn plan_grammar_divisibility_chain_and_statements_roundtrip() {
    let default_plan = default_plan();
    let (bytes, digest) = default_plan
        .canonical_bytes_and_digest()
        .expect("default plan is valid");
    let (reparsed, reparsed_digest) = CapturePlan::parse_json(&bytes).expect("round-trip JSON");
    assert_eq!(reparsed, default_plan);
    assert_eq!(reparsed_digest, digest);
    assert_eq!(
        default_plan.divisibility_chain,
        vec![1, 20, 40, 200, 2_000, 10_000]
    );

    // Negative control 1: broken divisibility chain (40 does not divide 100).
    let mut bad_chain = default_plan.clone();
    bad_chain.divisibility_chain = vec![1, 20, 40, 100];
    assert!(bad_chain.validate().is_err());

    // Negative control 2: HashMod modulus not on divisibility chain.
    let mut off_chain = sample_plan(1_000);
    off_chain.entries[0].root_rule = RootRule::HashMod {
        key_domain: "sym".to_owned(),
        modulus: 3,
        remainder: 0,
    };
    assert!(off_chain.validate().is_err());

    // Negative control 3: unknown JSON field rejected (`deny_unknown_fields`).
    let mut json_val: serde_json::Value =
        serde_json::from_slice(&bytes).expect("parse valid json value");
    json_val
        .as_object_mut()
        .expect("object")
        .insert("surprise_field".to_owned(), serde_json::json!(true));
    let tampered_bytes = serde_json::to_vec(&json_val).expect("serialize tampered");
    assert!(CapturePlan::parse_json(&tampered_bytes).is_err());

    // Lossless round-trip of all 9 capture/* statements + trailing-byte rejection.
    let plan_stmt = PlanStatement {
        plan_digest: digest,
        plan_bytes: bytes,
    };
    let enc = plan_stmt.encode();
    assert_eq!(PlanStatement::decode(&enc), Ok(plan_stmt));
    let mut trailing = enc.clone();
    trailing.push(0);
    assert_eq!(PlanStatement::decode(&trailing), Err(Fault::Long));

    let act_stmt = ActStatement {
        attempt_id: 42,
        plan_digest: digest,
        rows_version: "v1".to_owned(),
        applied_cut: Seq(17),
        clock_at_choice: Stamp {
            wall_ns: 100,
            monotonic_ns: 200,
        },
        trigger: Trigger::Record(Seq(16)),
        authority: IssuedAuthority {
            route: "wss://example/ws".to_owned(),
            account: "DUR416015".to_owned(),
            operation: "subscribe".to_owned(),
            max_cash_effect_micros: 0,
            allowance_key: "test_ws".to_owned(),
            allowance_cost: 1,
            read_only_enforced: true,
        },
        trace: vec![
            TraceEntry {
                accessor: "governance_rule".to_owned(),
                argument: "stream_a".to_owned(),
                reply: TraceReply::Empty,
            },
            TraceEntry {
                accessor: "plan_digest".to_owned(),
                argument: String::new(),
                reply: TraceReply::Digest(digest),
            },
            TraceEntry {
                accessor: "desired_scope".to_owned(),
                argument: "stream_a".to_owned(),
                reply: TraceReply::List(vec!["M1".to_owned(), "M2".to_owned()]),
            },
        ],
        intent: ActIntent::Subscribe {
            entry_id: "stream_a".to_owned(),
            subjects: vec!["M1".to_owned(), "M2".to_owned()],
        },
    };
    assert_eq!(ActStatement::decode(&act_stmt.encode()), Ok(act_stmt));

    let handoff = HandoffStatement {
        attempt_id: 42,
        stream: Some(StreamId(Seq(9))),
        result: HandoffResult::AcceptedByTransport { sent_seq: Seq(18) },
    };
    assert_eq!(HandoffStatement::decode(&handoff.encode()), Ok(handoff));

    let outcome = OutcomeStatement {
        attempt_id: 42,
        outcome: OutcomeKind::TimedOut { after_ms: 5_000 },
    };
    assert_eq!(OutcomeStatement::decode(&outcome.encode()), Ok(outcome));

    let passed = PassedOverStatement {
        stream: StreamId(Seq(9)),
        spans: vec![
            SeqSpan {
                subscription_id: "sid-1".to_owned(),
                first_seq: Some(1),
                last_seq: Some(10),
                frames_read: 10,
                non_unit_steps: 0,
                unreadable_seq_count: 0,
            },
            SeqSpan {
                subscription_id: "sid-bad".to_owned(),
                first_seq: None,
                last_seq: None,
                frames_read: 2,
                non_unit_steps: 0,
                unreadable_seq_count: 2,
            },
        ],
        unsequenced_frames: 3,
        frames_written: 4,
        frames_passed_over: 8,
        bytes_passed_over: 12_345,
        used_field_dependencies: vec!["market_ticker".to_owned(), "seq".to_owned()],
    };
    assert_eq!(PassedOverStatement::decode(&passed.encode()), Ok(passed));

    let host = HostReadingStatement {
        volume_path: "/tmp".to_owned(),
        free_bytes: 5_000_000_000,
        floor_bytes: 600_000_000,
        margin_bytes: 200_000_000,
        decision: HostDiskDecision::Continue,
    };
    assert_eq!(HostReadingStatement::decode(&host.encode()), Ok(host));

    let rot = RotationStatement {
        entry_id: "ibkr_l2".to_owned(),
        population_version: Digest::of(b"pop"),
        population_size: 7,
        draw_law: "sha256_wor_permutation_epoch_0".to_owned(),
        slot_index: 2,
        step_in_epoch: 5,
        subject: "CFBTC".to_owned(),
        observation_status: "dwelling".to_owned(),
        evidence_seq: Some(Seq(88)),
    };
    assert_eq!(RotationStatement::decode(&rot.encode()), Ok(rot));

    let cur = CursorStatement {
        entry_id: "kalshi_rest_catalog".to_owned(),
        source_seq: Seq(77),
        next_target: Some("/trade-api/v2/markets?cursor=abc".to_owned()),
    };
    assert_eq!(CursorStatement::decode(&cur.encode()), Ok(cur));

    let frontier = FrontierStatement {
        applied_cut: Seq(55),
        desired_scope_digest: Digest::of(b"desired"),
        active_scope_digest: Digest::of(b"active"),
        known_missing: vec![MissingDependency {
            subject: "ruleDoc".to_owned(),
            relation: "governs".to_owned(),
            why_open: "not yet fetched".to_owned(),
        }],
        open_push_scopes: vec!["legB: external notice stream open".to_owned()],
    };
    assert_eq!(FrontierStatement::decode(&frontier.encode()), Ok(frontier));

    let gov = GovernanceRuleStatement {
        scope_key: "stream_a".to_owned(),
        rule_body: Some("halt".to_owned()),
    };
    assert_eq!(GovernanceRuleStatement::decode(&gov.encode()), Ok(gov));
}

// =================================================================================================
// 2. DBSP graph reconciliation, bidirectional pull+push closure, ChosenLegSet & SlotRotator
// =================================================================================================

#[test]
fn dbsp_graph_reconciliation_bidirectional_closure_chosen_leg_set_and_rotator() {
    // --- DBSP I(D(S)) = S and snapshot reconciliation ---
    let mut snap1 = GraphSnapshot::default();
    snap1.nodes.insert("C1".to_owned());
    snap1.nodes.insert("legA".to_owned());
    snap1.nodes.insert("legB".to_owned());
    snap1.nodes.insert("OVR1".to_owned());
    snap1.pull_edges.insert(EdgeKey {
        from: "C1".to_owned(),
        relation: "combo_leg".to_owned(),
        to: "legA".to_owned(),
    });
    snap1.pull_edges.insert(EdgeKey {
        from: "C1".to_owned(),
        relation: "combo_leg".to_owned(),
        to: "legB".to_owned(),
    });
    // OVR1 pulls an absent ruleDoc (missing dependency frontier!) and pushes onto legA.
    snap1.pull_edges.insert(EdgeKey {
        from: "OVR1".to_owned(),
        relation: "cites_rule".to_owned(),
        to: "ruleDoc".to_owned(),
    });
    snap1.push_deps.insert(EdgeKey {
        from: "OVR1".to_owned(),
        relation: "governs".to_owned(),
        to: "legA".to_owned(),
    });

    let mut graph = VersionedGraph::new();
    let deltas1 = graph.deltas_to_match(&snap1);
    graph.apply_batch(Seq(10), &deltas1).expect("apply snap1");
    assert!(graph.reconcile_snapshot(&snap1).is_empty());

    // Negative control: withhold one signed removal against a new snapshot S2.
    let mut snap2 = snap1.clone();
    snap2.nodes.remove("legB");
    snap2.nodes.insert("legC".to_owned());
    let deltas2 = graph.deltas_to_match(&snap2);
    assert_eq!(deltas2.len(), 2);
    // Apply only the insert, withholding the removal of legB.
    let only_insert: Vec<GraphDelta> = deltas2
        .iter()
        .filter(|d| matches!(d, GraphDelta::Node { weight: 1, .. }))
        .cloned()
        .collect();
    graph
        .apply_batch(Seq(11), &only_insert)
        .expect("apply partial");
    let diffs = graph.reconcile_snapshot(&snap2);
    assert_eq!(
        diffs,
        vec![GraphDiscrepancy::NodeMultiplicity {
            id: "legB".to_owned(),
            integrated: 1,
            snapshot: 0,
        }]
    );

    // Restore graph to snap1 and test bidirectional pull+push closure.
    let restore = graph.deltas_to_match(&snap1);
    graph.apply_batch(Seq(12), &restore).expect("restore snap1");
    graph
        .apply_delta(&GraphDelta::MarkPushScopeOpen {
            scope: "legB".to_owned(),
            reason: "external clarification push stream open".to_owned(),
        })
        .expect("mark open scope");

    let roots: BTreeSet<String> = ["C1".to_owned()].into_iter().collect();
    let cl = graph.closure_of(&roots);

    // Witness `pullOnlyUnsoundUnderPush`: pull-only misses incoming push override OVR1!
    assert!(!cl.pull_only_reached.contains("OVR1"));
    assert!(cl.reached.contains("OVR1"));
    assert!(cl.reached.contains("ruleDoc"));
    assert_eq!(cl.frontier_missing.len(), 1);
    assert_eq!(cl.frontier_missing[0].subject, "ruleDoc");
    assert_eq!(cl.open_push_scopes.len(), 1);
    assert!(cl.open_push_scopes[0].starts_with("legB:"));

    // Grothendieck closure operator axioms: extensive, monotone, idempotent.
    assert!(roots.is_subset(&cl.reached));
    let cl2 = graph.closure_of(&cl.reached);
    assert_eq!(cl2.reached, cl.reached);

    // Negative control (`cutoffViolatesClosureExactness`): removing the push edge changes closure.
    graph
        .apply_delta(&GraphDelta::remove_push_dep("OVR1", "governs", "legA"))
        .expect("remove push edge");
    let cl_without_push = graph.closure_of(&roots);
    assert!(!cl_without_push.reached.contains("OVR1"));

    // --- Rule 5.3(n)(vii)-clean ChosenLegSetTracker ---
    let mut tracker = ChosenLegSetTracker::new(2, 3_600, 900, ChosenSetSignal::PrintsOnly);
    // Closed requests alone add 0 weight under PrintsOnly.
    tracker.observe(ReleasedObservation::ClosedRequest {
        legs: vec!["L_CLOSED".to_owned()],
        observed_at_secs: 1_000,
    });
    tracker.observe(ReleasedObservation::ExecutedPrint {
        combo_symbol: "C_AB".to_owned(),
        legs: vec!["L_A".to_owned(), "L_B".to_owned()],
        observed_at_secs: 1_010,
    });
    tracker.observe(ReleasedObservation::ExecutedPrint {
        combo_symbol: "C_AC".to_owned(),
        legs: vec!["L_A".to_owned(), "L_C".to_owned()],
        observed_at_secs: 1_020,
    });
    // Scores: L_A = 2, L_B = 1, L_C = 1. Lexical tie-break picks L_A, L_B!
    let upd1 = tracker.maybe_update(1_050, false).expect("initial update");
    assert_eq!(
        upd1.chosen_legs,
        ["L_A".to_owned(), "L_B".to_owned()].into_iter().collect()
    );
    assert!(tracker.admits_combo(&["L_A".to_owned(), "L_B".to_owned()]));
    assert!(!tracker.admits_combo(&["L_A".to_owned(), "L_C".to_owned()]));
    // Cadence gate suppresses update before 900s elapse.
    assert!(tracker.maybe_update(1_500, false).is_none());

    // Advance past lookback window so old prints expire and L_C + L_D take over.
    tracker.observe(ReleasedObservation::ExecutedPrint {
        combo_symbol: "C_CD".to_owned(),
        legs: vec!["L_C".to_owned(), "L_D".to_owned()],
        observed_at_secs: 5_000,
    });
    let upd2 = tracker.maybe_update(5_100, false).expect("cadence update");
    assert_eq!(upd2.added, vec!["L_C".to_owned(), "L_D".to_owned()]);
    assert_eq!(upd2.removed, vec!["L_A".to_owned(), "L_B".to_owned()]);

    // --- Hash predicate stability ---
    let h = hash_key_u64("KXBTC15M-26DEC07");
    assert!(in_hash_class("KXBTC15M-26DEC07", 20, h % 20));
    assert!(!in_hash_class("KXBTC15M-26DEC07", 20, (h % 20 + 1) % 20));

    // --- Bounded-slot permutation without replacement (`worZeroHitDepletion`) ---
    let pop: BTreeSet<String> = (0..7).map(|i| format!("FORECASTX_{i}")).collect();
    let mut rotator = SlotRotator::new("ibkr_l2", 3, &pop);
    let mut requested = BTreeSet::new();
    let mut requested_slots: Vec<(usize, String)> = Vec::new();
    for step in 0..7usize {
        let slot = step % 3;
        let turn = rotator
            .rotate_slot(slot, "dwelling")
            .expect("valid rotation step");
        if step < 3 {
            assert!(turn.cancel_subject.is_none());
        } else {
            assert!(turn.cancel_subject.is_some());
        }
        assert!(requested.insert(turn.request_subject.clone()));
        requested_slots.push((slot, turn.request_subject.clone()));
        assert_eq!(turn.statement.population_size, 7);
        assert_eq!(
            turn.statement.step_in_epoch,
            u64::try_from(step).expect("fits")
        );
        // Requesting alone MUST NOT establish observation or complete the epoch!
        assert!(!rotator.epoch_complete());
    }
    assert!(rotator.all_requested_in_epoch());
    assert!(!rotator.epoch_complete());
    assert_eq!(requested, pop);
    assert_eq!(rotator.completed_epochs(), 0);

    // Record source-evidenced observations for all 7 distinct members bound to their requested slots.
    for (idx, (slot, subject)) in requested_slots.iter().enumerate() {
        let ev_seq = Seq(100 + u64::try_from(idx).expect("fits"));
        let evidence = ObservationEvidence::new(
            ev_seq,
            StreamId(Seq(10)),
            "ibkr_l2",
            *slot,
            0,
            subject.as_str(),
            Seq(200),
        )
        .expect("valid observation evidence");
        let obs_stmt = rotator
            .record_observation(&evidence, "l2_book_received")
            .expect("record observation");
        assert!(obs_stmt.observation_status.starts_with("observed_at_seq_"));
        assert_eq!(obs_stmt.evidence_seq, Some(ev_seq));
    }
    assert!(rotator.epoch_complete());
    assert_eq!(rotator.completed_epochs(), 1);
    assert_eq!(rotator.epoch(), 0);
    // 8th step cleanly rolls to epoch 1 without replacement.
    let turn8 = rotator.rotate_slot(1, "dwelling").expect("epoch 1 step");
    assert_eq!(rotator.epoch(), 1);
    assert_eq!(turn8.statement.step_in_epoch, 0);
    assert!(!rotator.epoch_complete());
}

// =================================================================================================
// 3. Act-before-bytes (`receipt.sync()`), blocked periodic marks negative control & crash recovery
// =================================================================================================

#[test]
fn act_before_bytes_with_blocked_periodic_mark_negative_control_and_crash_recovery() {
    let dir_sync = fresh_temp_dir("act-sync");
    let dir_unsync = fresh_temp_dir("act-unsync");

    // Block periodic durability (`mark_every_ms = 3_600_000` = 1 hour!) per review §8 so ONLY
    // explicit `receipt.sync()` makes a record visible on disk before Tape::close().
    let plan = sample_plan(3_600_000);
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let run_id = this_run::run().expect("host identity");
    let clock = fixed_clock(10_000);
    let settings = Settings {
        level: 3,
        segment_bytes: 8 * 1024 * 1024,
        mark_every: Duration::from_secs(3_600),
        hold_bytes: 8 * 1024 * 1024,
        feeds: 0,
    };

    // --- POSITIVE WITNESS: SyncMode::DurableBeforeBytes ---
    let (_tape_keep_open, _) =
        receipt::open(&dir_sync, &settings, run_id.clone(), clock.clone()).expect("open tape");
    let receipt = _tape_keep_open.receipt();
    let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
    sup.state_plan(&receipt, plan_bytes.clone(), clock())
        .expect("state plan");

    let issued = sup
        .issue_act(
            &receipt,
            Some("stream_a"),
            Trigger::Startup,
            clock(),
            IssuedAuthority {
                route: "wss://localhost/ws".to_owned(),
                account: "DUR416015".to_owned(),
                operation: "open_stream".to_owned(),
                max_cash_effect_micros: 0,
                allowance_key: "test_ws".to_owned(),
                allowance_cost: 1,
                read_only_enforced: true,
            },
            vec![TraceEntry {
                accessor: "governance_rule".to_owned(),
                argument: "stream_a".to_owned(),
                reply: TraceReply::Empty,
            }],
            ActIntent::OpenStream {
                entry_id: "stream_a".to_owned(),
                origin: "loopback".to_owned(),
                channel: "loopback/ws:test".to_owned(),
                endpoint: "wss://localhost/ws".to_owned(),
            },
        )
        .expect("issue act");
    let attempt_id = match issued {
        IssueOutcome::Issued {
            attempt_id,
            synced_cut,
            ..
        } => {
            assert!(synced_cut.is_some());
            attempt_id
        }
        IssueOutcome::RefusedLocalCapability { reason, .. } => {
            panic!("unexpected refusal: {reason}");
        }
    };

    // Simulate crash BEFORE `Tape::close()` by reading directly from disk right now!
    let recovered =
        Supervisor::recover_from_tape(&dir_sync).expect("durable act visible on disk before close");
    assert_eq!(recovered.attempts().len(), 1);
    assert_eq!(recovered.unresolved_attempts().len(), 1);
    assert_eq!(recovered.allowances().in_flight_count("test_ws"), 1);

    // Open a real stream, record real sent + TimedOut: local concurrency releases while external
    // effect stays unresolved until a real subsequent origin reply arrives!
    let stream = receipt
        .open(
            "loopback",
            "loopback/ws:test",
            "ws",
            "wss://localhost/ws",
            clock(),
        )
        .expect("open stream");
    let stream_id = stream.name();
    let sent_seq = stream
        .sent(
            Frame {
                kind: 0,
                bytes: b"{\"cmd\":\"subscribe\"}".to_vec(),
            },
            clock(),
        )
        .expect("sent frame");
    sup.register_opened_stream(stream_id, "loopback", "loopback/ws:test");
    sup.register_sent_evidence(sent_seq, stream_id)
        .expect("register sent");
    sup.record_handoff(
        &receipt,
        attempt_id,
        Some(stream_id),
        HandoffResult::AcceptedByTransport { sent_seq },
        clock(),
    )
    .expect("handoff");
    sup.record_outcome(
        &receipt,
        attempt_id,
        OutcomeKind::TimedOut { after_ms: 5_000 },
        clock(),
    )
    .expect("timeout");
    receipt.sync().expect("sync outcome");

    let recovered_after_timeout =
        Supervisor::recover_from_tape(&dir_sync).expect("recover after timeout");
    assert_eq!(
        recovered_after_timeout
            .allowances()
            .in_flight_count("test_ws"),
        0
    );
    assert_eq!(recovered_after_timeout.unresolved_attempts().len(), 1);

    // Correlated origin reply finally clears the unresolved external effect!
    let ack_seq = stream
        .received(
            Frame {
                kind: 0,
                bytes: b"{\"type\":\"subscribed\"}".to_vec(),
            },
            clock(),
        )
        .expect("received ack");
    stream.end(Why::Desk, clock()).expect("end stream");
    sup.register_received_evidence(ack_seq, stream_id)
        .expect("register ack");
    sup.record_outcome(
        &receipt,
        attempt_id,
        OutcomeKind::SettledByOrigin { ack_seq },
        clock(),
    )
    .expect("settled");
    receipt.sync().expect("sync settled");
    let recovered_settled = Supervisor::recover_from_tape(&dir_sync).expect("recover after settle");
    assert_eq!(recovered_settled.unresolved_attempts().len(), 0);
    drop(_tape_keep_open);

    // --- NEGATIVE CONTROL: SyncMode::UnsyncedNegativeControl with periodic mark blocked ---
    let (_tape_unsync, _) =
        receipt::open(&dir_unsync, &settings, run_id, clock.clone()).expect("open unsync tape");
    let receipt_u = _tape_unsync.receipt();
    let mut sup_u = Supervisor::new(plan, plan_digest).expect("sup unsync");
    // Sync ONLY the plan, then turn off explicit act sync while periodic mark is 1 hour away!
    sup_u
        .state_plan(&receipt_u, plan_bytes, clock())
        .expect("state plan");
    sup_u.set_sync_mode(SyncMode::UnsyncedNegativeControl);
    let _ = sup_u
        .issue_act(
            &receipt_u,
            Some("stream_a"),
            Trigger::Startup,
            clock(),
            IssuedAuthority {
                route: "wss://localhost/ws".to_owned(),
                account: "DUR416015".to_owned(),
                operation: "open_stream".to_owned(),
                max_cash_effect_micros: 0,
                allowance_key: "test_ws".to_owned(),
                allowance_cost: 1,
                read_only_enforced: true,
            },
            Vec::new(),
            ActIntent::OpenStream {
                entry_id: "stream_a".to_owned(),
                origin: "loopback".to_owned(),
                channel: "loopback/ws:test".to_owned(),
                endpoint: "wss://localhost/ws".to_owned(),
            },
        )
        .expect("issue unsynced act");

    // Because explicit sync was removed AND periodic marks are blocked, the durable tape on disk
    // MUST NOT see the act yet — proving our test genuinely catches missing output commit!
    let recovered_u = Supervisor::recover_from_tape(&dir_unsync).expect("plan is durable");
    assert_eq!(
        recovered_u.attempts().len(),
        0,
        "negative control: unsynced act must not be durable when periodic mark is blocked"
    );
    drop(_tape_unsync);

    let _ = std::fs::remove_dir_all(&dir_sync);
    let _ = std::fs::remove_dir_all(&dir_unsync);
}

// =================================================================================================
// 4. Local capability gate refuses unauthorized effects BEFORE transport handoff
// =================================================================================================

#[test]
fn local_capability_gate_refuses_unauthorized_effects_before_transport_handoff() {
    let dir = fresh_temp_dir("cap-gate");
    let plan = sample_plan(2_000);
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let clock = fixed_clock(50_000);
    let (tape, _) = receipt::open(
        &dir,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open tape");
    let receipt = tape.receipt();
    let mut sup = Supervisor::new(plan, plan_digest).expect("sup");
    sup.state_plan(&receipt, plan_bytes, clock())
        .expect("state plan");

    let open_intent = ActIntent::OpenStream {
        entry_id: "stream_a".to_owned(),
        origin: "loopback".to_owned(),
        channel: "loopback/ws:test".to_owned(),
        endpoint: "wss://localhost/ws".to_owned(),
    };

    // Refusal 1: non-zero cash effect on ReadOnly entry.
    let r1 = sup
        .issue_act(
            &receipt,
            Some("stream_a"),
            Trigger::Startup,
            clock(),
            IssuedAuthority {
                route: "wss://localhost/ws".to_owned(),
                account: "DUR416015".to_owned(),
                operation: "open_stream".to_owned(),
                max_cash_effect_micros: 1_000_000,
                allowance_key: "test_ws".to_owned(),
                allowance_cost: 1,
                read_only_enforced: true,
            },
            Vec::new(),
            open_intent.clone(),
        )
        .expect("refuse cash effect");
    assert!(matches!(r1, IssueOutcome::RefusedLocalCapability { .. }));

    // Refusal 2: read_only_enforced = false.
    let r2 = sup
        .issue_act(
            &receipt,
            Some("stream_a"),
            Trigger::Startup,
            clock(),
            IssuedAuthority {
                route: "wss://localhost/ws".to_owned(),
                account: "DUR416015".to_owned(),
                operation: "open_stream".to_owned(),
                max_cash_effect_micros: 0,
                allowance_key: "test_ws".to_owned(),
                allowance_cost: 1,
                read_only_enforced: false,
            },
            Vec::new(),
            open_intent.clone(),
        )
        .expect("refuse read_only=false");
    assert!(matches!(r2, IssueOutcome::RefusedLocalCapability { .. }));

    // Refusal 3: unauthorized operation (`place_order`) mismatched with intent.
    let r3 = sup
        .issue_act(
            &receipt,
            Some("stream_a"),
            Trigger::Startup,
            clock(),
            IssuedAuthority {
                route: "wss://localhost/ws".to_owned(),
                account: "DUR416015".to_owned(),
                operation: "place_order".to_owned(),
                max_cash_effect_micros: 0,
                allowance_key: "test_ws".to_owned(),
                allowance_cost: 1,
                read_only_enforced: true,
            },
            Vec::new(),
            open_intent.clone(),
        )
        .expect("refuse place_order");
    assert!(matches!(r3, IssueOutcome::RefusedLocalCapability { .. }));

    // Refusal 4: wrong account (`LIVE_59` instead of paper `DUR416015`).
    let r4 = sup
        .issue_act(
            &receipt,
            Some("stream_a"),
            Trigger::Startup,
            clock(),
            IssuedAuthority {
                route: "wss://localhost/ws".to_owned(),
                account: "LIVE_59".to_owned(),
                operation: "open_stream".to_owned(),
                max_cash_effect_micros: 0,
                allowance_key: "test_ws".to_owned(),
                allowance_cost: 1,
                read_only_enforced: true,
            },
            Vec::new(),
            open_intent,
        )
        .expect("refuse wrong account");
    assert!(matches!(r4, IssueOutcome::RefusedLocalCapability { .. }));

    // Zero allowances consumed by locally refused acts, and zero unresolved external effects!
    assert_eq!(sup.allowances().in_flight_count("test_ws"), 0);
    assert_eq!(sup.allowances().window_used("test_ws"), 0);
    assert!(sup.unresolved_attempts().is_empty());

    tape.close().expect("close tape");
    let _ = std::fs::remove_dir_all(&dir);
}

// =================================================================================================
// 5. Read-trace replay & `emptyGovernanceReadDetectsNewRule`
// =================================================================================================

#[test]
fn replay_verification_and_empty_governance_read_invalidates_reuse() {
    let dir = fresh_temp_dir("replay-gov");
    let plan = sample_plan(2_000);
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let clock = fixed_clock(70_000);
    let (tape, _) = receipt::open(
        &dir,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open");
    let receipt = tape.receipt();
    let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
    sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

    let policy = PlanPolicy::new(plan.clone());
    // Snapshot the exact pre-issue supervisor state (`pending_attempts == 0`, no governance rule)
    // to isolate `emptyGovernanceReadDetectsNewRule` with zero confounding state changes.
    let mut sup_at_original_cut = sup.clone();

    let issued = sup
        .evaluate_and_issue(&receipt, &policy, Trigger::Startup, clock())
        .expect("eval")
        .expect("startup issues open_stream");
    let first_attempt_id = match issued {
        IssueOutcome::Issued { attempt_id, .. } => attempt_id,
        IssueOutcome::RefusedLocalCapability { reason, .. } => panic!("refused: {reason}"),
    };
    let recorded_trace = sup
        .attempts()
        .get(&first_attempt_id)
        .expect("attempt")
        .act
        .trace
        .clone();

    // Must explicitly contain the empty governance read (`TraceReply::Empty`).
    assert!(recorded_trace.contains(&TraceEntry {
        accessor: "governance_rule".to_owned(),
        argument: "stream_a".to_owned(),
        reply: TraceReply::Empty,
    }));

    // At the original cut (no governance rule), trace certificate is still valid.
    assert_eq!(
        check_trace_against_state(&recorded_trace, &sup_at_original_cut),
        TraceValidity::StillValid
    );

    // Now add ONLY the governance rule `"stream_a" -> "halt"` at a later cut.
    sup_at_original_cut
        .state_governance_rule(&receipt, "stream_a", Some("halt".to_owned()), clock())
        .expect("state gov rule");

    // Witness `emptyGovernanceReadDetectsNewRule`: the previously recorded empty read is NOW
    // invalidated purely by the new governance rule!
    let validity = check_trace_against_state(&recorded_trace, &sup_at_original_cut);
    assert!(matches!(
        validity,
        TraceValidity::Invalidated {
            ref accessor,
            ref argument,
            recorded_reply: TraceReply::Empty,
            reply_now: TraceReply::Text(ref body),
            ..
        } if accessor == "governance_rule" && argument == "stream_a" && body == "halt"
    ));

    // Re-evaluating the policy with `pending_attempts == 0` and governance `"halt"` skips `"stream_a"`.
    let after_halt = sup_at_original_cut
        .evaluate_and_issue(&receipt, &policy, Trigger::Startup, clock())
        .expect("eval after halt");
    assert!(after_halt.is_none());

    tape.close().expect("close tape");

    // Full replay of the recorded tape succeeds with 0 mismatches!
    let report = replay_verify(&dir, &policy).expect("replay verify");
    assert_eq!(report.acts_checked, 1);
    assert!(report.mismatches.is_empty());

    // Negative control: a tape carrying an act whose trace OMITTED the exercised empty governance
    // read MUST fail `replay_verify` with `ReplayMismatch::TraceDiff`!
    let dir_bad = fresh_temp_dir("replay-dropped-empty");
    let (plan_bytes_2, plan_digest_2) = plan.canonical_bytes_and_digest().expect("plan");
    let (tape2, _) = receipt::open(
        &dir_bad,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open bad tape");
    let receipt2 = tape2.receipt();
    let mut sup2 = Supervisor::new(plan.clone(), plan_digest_2).expect("sup2");
    sup2.state_plan(&receipt2, plan_bytes_2, clock())
        .expect("plan2");
    let truncated_trace: Vec<TraceEntry> = recorded_trace
        .into_iter()
        .filter(|e| e.accessor != "governance_rule")
        .collect();
    let _ = sup2
        .issue_act(
            &receipt2,
            Some("stream_a"),
            Trigger::Startup,
            clock(),
            IssuedAuthority {
                route: "wss://localhost/ws".to_owned(),
                account: "DUR416015".to_owned(),
                operation: "open_stream".to_owned(),
                max_cash_effect_micros: 0,
                allowance_key: "test_ws".to_owned(),
                allowance_cost: 1,
                read_only_enforced: true,
            },
            truncated_trace,
            ActIntent::OpenStream {
                entry_id: "stream_a".to_owned(),
                origin: "loopback".to_owned(),
                channel: "loopback/ws:test".to_owned(),
                endpoint: "wss://localhost/ws".to_owned(),
            },
        )
        .expect("issue truncated trace act");
    tape2.close().expect("close bad tape");

    let bad_report = replay_verify(&dir_bad, &policy).expect("replay bad");
    assert_eq!(bad_report.acts_checked, 1);
    assert_eq!(bad_report.mismatches.len(), 1);
    assert!(matches!(
        bad_report.mismatches[0],
        ReplayMismatch::TraceDiff { .. }
    ));

    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir_bad);
}

// =================================================================================================
// 6. Pre-filter continuity catches duplicate + drop balance (`§4 Coverage`, review §8)
// =================================================================================================

#[test]
fn prefilter_continuity_catches_duplicate_plus_drop_balance() {
    let rule = RootRule::HashMod {
        key_domain: "sym".to_owned(),
        modulus: 2,
        remainder: 0,
    };

    // Contiguous stream 1..=5 under 1-in-2 filter.
    let mut ok_tracker = PreFilterTracker::new();
    for seq in 1u64..=5 {
        let proj = FrameProjection {
            subscription_id: Some("sub-1".to_owned()),
            seq: SeqField::Number(seq),
            subject_key: Some(format!("MKT_{seq}")),
            used_field_dependencies: vec!["market_ticker".to_owned()],
            next_cursor: None,
            graph_deltas: Vec::new(),
            ack_correlation_id: None,
        };
        let _ = ok_tracker.observe_and_decide(&proj, 100, &rule, None);
    }
    assert!(ok_tracker.is_strictly_contiguous());
    let stmt = ok_tracker.snapshot_statement(StreamId(Seq(1)));
    assert_eq!(stmt.frames_written + stmt.frames_passed_over, 5);
    assert_eq!(stmt.spans[0].first_seq, Some(1));
    assert_eq!(stmt.spans[0].last_seq, Some(5));
    assert_eq!(stmt.spans[0].non_unit_steps, 0);

    // Negative control (review §8): duplicate `2` balances dropped `3` in naive count
    // (`first=1, last=4, frames_read=4`), yet `non_unit_steps == 2` catches it immediately!
    let mut bad_tracker = PreFilterTracker::new();
    for seq in [1u64, 2, 2, 4] {
        let proj = FrameProjection {
            subscription_id: Some("sub-1".to_owned()),
            seq: SeqField::Number(seq),
            subject_key: Some(format!("MKT_{seq}")),
            used_field_dependencies: vec!["market_ticker".to_owned()],
            next_cursor: None,
            graph_deltas: Vec::new(),
            ack_correlation_id: None,
        };
        let _ = bad_tracker.observe_and_decide(&proj, 100, &rule, None);
    }
    let bad_stmt = bad_tracker.snapshot_statement(StreamId(Seq(2)));
    assert_eq!(bad_stmt.spans[0].first_seq, Some(1));
    assert_eq!(bad_stmt.spans[0].last_seq, Some(4));
    assert_eq!(bad_stmt.spans[0].frames_read, 4);
    assert_eq!(bad_stmt.spans[0].non_unit_steps, 2);
    assert!(!bad_tracker.is_strictly_contiguous());

    // Negative control: unreadable sequence number flagged cleanly.
    let mut unreadable_tracker = PreFilterTracker::new();
    let proj_unreadable = FrameProjection {
        subscription_id: Some("sub-u".to_owned()),
        seq: SeqField::Unreadable,
        subject_key: None,
        used_field_dependencies: Vec::new(),
        next_cursor: None,
        graph_deltas: Vec::new(),
        ack_correlation_id: None,
    };
    let _ = unreadable_tracker.observe_and_decide(&proj_unreadable, 32, &rule, None);
    assert!(!unreadable_tracker.is_strictly_contiguous());
    let u_stmt = unreadable_tracker.snapshot_statement(StreamId(Seq(3)));
    assert_eq!(u_stmt.spans[0].unreadable_seq_count, 1);
    assert_eq!(u_stmt.spans[0].first_seq, None);
}

// =================================================================================================
// 7. End-to-end live loopback TLS WS `desk record` + pre-filter + disk-floor stop + replay_verify
// =================================================================================================

struct JsonTestProjector;

impl FrameProjector for JsonTestProjector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        let Ok(val) = serde_json::from_slice::<serde_json::Value>(bytes) else {
            return FrameProjection::unsequenced_whole();
        };
        let sid = val
            .get("sid")
            .and_then(|v| v.as_str())
            .map(ToOwned::to_owned);
        let seq = match val.get("seq") {
            Some(v) => match v.as_u64() {
                Some(n) => SeqField::Number(n),
                None => SeqField::Unreadable,
            },
            None => SeqField::Unsequenced,
        };
        let sym = val
            .get("sym")
            .and_then(|v| v.as_str())
            .map(ToOwned::to_owned);
        let deps = match val.get("dep").and_then(|v| v.as_str()) {
            Some(d) => vec![d.to_owned()],
            None => Vec::new(),
        };
        FrameProjection {
            subscription_id: sid,
            seq,
            subject_key: sym,
            used_field_dependencies: deps,
            next_cursor: None,
            graph_deltas: Vec::new(),
            ack_correlation_id: None,
        }
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}

fn generate_self_signed_tls() -> (Arc<rustls::ServerConfig>, TrustStore) {
    let cert = rcgen::generate_simple_self_signed(vec!["localhost".to_owned()])
        .expect("generate self-signed cert");
    let cert_der = cert.cert.der().to_vec();
    let key_der = cert.signing_key.serialize_der();
    let trust = TrustStore::from_der_roots("test-self-signed", std::slice::from_ref(&cert_der))
        .expect("trust store");
    let provider = Arc::new(rustls::crypto::aws_lc_rs::default_provider());
    let server_cfg = rustls::ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .expect("tls versions")
        .with_no_client_auth()
        .with_single_cert(
            vec![CertificateDer::from(cert_der)],
            PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key_der)),
        )
        .expect("server config");
    (Arc::new(server_cfg), trust)
}

fn ws_server_frame(fin: bool, opcode: u8, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(10 + payload.len());
    out.push((if fin { 0x80 } else { 0x00 }) | (opcode & 0x0F));
    if payload.len() < 126 {
        out.push(u8::try_from(payload.len()).expect("len < 126"));
    } else {
        out.push(126);
        let len16 = u16::try_from(payload.len()).expect("len fits u16");
        out.extend_from_slice(&len16.to_be_bytes());
    }
    out.extend_from_slice(payload);
    out
}

fn compute_ws_accept(sec_key: &str) -> String {
    let mut input = Vec::new();
    input.extend_from_slice(sec_key.as_bytes());
    input.extend_from_slice(b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11");
    let digest = aws_digest::digest(&aws_digest::SHA1_FOR_LEGACY_USE_ONLY, &input);
    base64::engine::general_purpose::STANDARD.encode(digest.as_ref())
}

#[test]
fn end_to_end_desk_record_loopback_ws_prefilter_and_disk_floor_stop() {
    let dir = fresh_temp_dir("e2e-loopback");
    let (server_cfg, trust) = generate_self_signed_tls();
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
    let addr = listener.local_addr().expect("local addr");

    let all_frames_sent = Arc::new(AtomicBool::new(false));
    let pong_received = Arc::new(AtomicBool::new(false));
    let all_frames_sent_s = all_frames_sent.clone();
    let pong_received_s = pong_received.clone();

    // Pick 6 symbols spanning BOTH hash classes (mod 2 == 0 and mod 2 == 1) deterministically.
    let mut syms_in_class = Vec::new();
    let mut syms_out_class = Vec::new();
    for idx in 0..50u32 {
        let s = format!("SYM_{idx}");
        if in_hash_class(&s, 2, 0) && syms_in_class.len() < 3 {
            syms_in_class.push(s);
        } else if !in_hash_class(&s, 2, 0) && syms_out_class.len() < 3 {
            syms_out_class.push(s);
        }
        if syms_in_class.len() == 3 && syms_out_class.len() == 3 {
            break;
        }
    }
    assert_eq!(syms_in_class.len(), 3);
    assert_eq!(syms_out_class.len(), 3);
    let ordered_syms = vec![
        syms_in_class[0].clone(),
        syms_out_class[0].clone(),
        syms_in_class[1].clone(),
        syms_out_class[1].clone(),
        syms_in_class[2].clone(),
        syms_out_class[2].clone(),
    ];

    let server_syms = ordered_syms.clone();
    let server_handle = thread::spawn(move || {
        let (tcp, _) = listener.accept().expect("accept client");
        tcp.set_read_timeout(Some(Duration::from_secs(5)))
            .expect("read timeout");
        let conn = ServerConnection::new(server_cfg).expect("server tls");
        let mut tls = rustls::StreamOwned::new(conn, tcp);

        // Read HTTP/1.1 WebSocket upgrade request.
        let mut req_buf = Vec::new();
        let mut tmp = [0u8; 2048];
        while !req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
            let n = tls.read(&mut tmp).expect("read upgrade");
            assert!(n > 0);
            req_buf.extend_from_slice(&tmp[..n]);
        }
        let req_str = String::from_utf8(req_buf).expect("utf8 upgrade");
        let key = req_str
            .lines()
            .find_map(|line| {
                let (k, v) = line.split_once(':')?;
                if k.eq_ignore_ascii_case("sec-websocket-key") {
                    Some(v.trim().to_owned())
                } else {
                    None
                }
            })
            .expect("sec-websocket-key");
        let accept = compute_ws_accept(&key);
        let resp = format!(
            "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {accept}\r\n\r\n"
        );
        tls.write_all(resp.as_bytes()).expect("write 101");
        tls.flush().expect("flush 101");

        // Send 3 frames, an interleaved Ping, and 3 more frames.
        for (idx, sym) in server_syms.iter().enumerate() {
            let seq = idx + 1;
            let payload = format!(r#"{{"sid":"s1","seq":{seq},"sym":"{sym}","dep":"d1"}}"#);
            tls.write_all(&ws_server_frame(true, 0x1, payload.as_bytes()))
                .expect("write text frame");
            if idx == 2 {
                tls.write_all(&ws_server_frame(true, 0x9, b"hb"))
                    .expect("write ping");
            }
        }
        tls.flush().expect("flush frames");

        // Wait for the client's procedural Pong reply (`0x8A`, masked) before signalling disk floor!
        let mut cbuf = [0u8; 128];
        let deadline = Instant::now() + Duration::from_secs(3);
        while Instant::now() < deadline {
            match tls.read(&mut cbuf) {
                Ok(n) if n >= 2 => {
                    if (cbuf[0] & 0x0F) == 0xA {
                        pong_received_s.store(true, Ordering::SeqCst);
                        break;
                    }
                }
                Ok(_) => break,
                Err(_) => break,
            }
        }
        all_frames_sent_s.store(true, Ordering::SeqCst);

        // Keep connection open briefly until client initiates Why::Desk Close.
        let _ = tls.read(&mut cbuf);
    });

    // Configure capture plan pointing at the loopback TLS WS server with 1-in-2 HashMod retention.
    let mut plan = sample_plan(2_000);
    plan.entries[0].connect_addr = addr.to_string();
    plan.entries[0].endpoint = format!("wss://localhost:{}/ws", addr.port());
    plan.entries[0].root_rule = RootRule::HashMod {
        key_domain: "sym".to_owned(),
        modulus: 2,
        remainder: 0,
    };
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");

    // Disk probe returns Continue until server finishes all 6 frames + Pong, then triggers StopNearFloor!
    let trigger_flag = all_frames_sent.clone();
    let runtime = RecordRuntime {
        trust,
        clock: Arc::new(this_run::now),
        max_duration: Some(Duration::from_secs(10)),
        disk_probe: Box::new(move |path, guard| {
            let near_floor = trigger_flag.load(Ordering::SeqCst);
            Ok(HostReadingStatement {
                volume_path: path.display().to_string(),
                free_bytes: if near_floor {
                    guard.free_floor_bytes
                } else {
                    10_000_000_000
                },
                floor_bytes: guard.free_floor_bytes,
                margin_bytes: guard.margin_bytes,
                decision: if near_floor {
                    HostDiskDecision::StopNearFloor
                } else {
                    HostDiskDecision::Continue
                },
            })
        }),
        projector_factory: Box::new(|_| Ok(Box::new(JsonTestProjector))),
    };

    let summary = run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime)
        .expect("run record session");
    server_handle.join().expect("server thread joined");

    assert!(
        pong_received.load(Ordering::SeqCst),
        "client answered server Ping with Pong"
    );
    assert!(summary.stopped_on_disk_floor);
    assert_eq!(summary.stop_reason, "host_disk_near_floor");
    assert!(!summary.tape_shut_seen);

    // Inspect the durable tape strictly through `tape::directory::Reader`.
    let mut reader = directory::Reader::open(&dir);
    let mut plans = 0usize;
    let mut hosts = Vec::new();
    let mut acts = Vec::new();
    let mut handoffs = 0usize;
    let mut passed_overs = Vec::new();
    let mut received_text_frames = Vec::new();
    let mut ended_why_desk = false;

    loop {
        match reader.next_item().expect("read tape item") {
            Next::Record(rec) => match &rec.what {
                What::Stated { channel, bytes, .. } => match channel.as_str() {
                    CHANNEL_PLAN => {
                        let _ = PlanStatement::decode(bytes).expect("decode plan");
                        plans += 1;
                    }
                    CHANNEL_HOST => {
                        hosts.push(HostReadingStatement::decode(bytes).expect("decode host"));
                    }
                    CHANNEL_ACT => {
                        acts.push(ActStatement::decode(bytes).expect("decode act"));
                    }
                    CHANNEL_HANDOFF => {
                        let _ = HandoffStatement::decode(bytes).expect("decode handoff");
                        handoffs += 1;
                    }
                    CHANNEL_PASSED_OVER => {
                        passed_overs
                            .push(PassedOverStatement::decode(bytes).expect("decode passed_over"));
                    }
                    _ => {}
                },
                What::Received { frame, .. } if frame.kind == ws::KIND_TEXT => {
                    received_text_frames
                        .push(String::from_utf8(frame.bytes.clone()).expect("utf8 text"));
                }
                What::Ended { why: Why::Desk, .. } => {
                    ended_why_desk = true;
                }
                What::Began(_)
                | What::Stopped { .. }
                | What::Opened(_)
                | What::Received { .. }
                | What::Sent { .. }
                | What::Ended { .. } => {}
            },
            Next::Marked { .. } => {}
            Next::End(_) => break,
        }
    }

    assert_eq!(plans, 1);
    assert!(hosts.len() >= 2);
    assert_eq!(hosts[0].decision, HostDiskDecision::Continue);
    assert_eq!(
        hosts.last().expect("last host").decision,
        HostDiskDecision::StopNearFloor
    );
    assert_eq!(acts.len(), 2, "startup OpenStream + disk-floor StopDesk");
    assert!(matches!(acts[0].intent, ActIntent::OpenStream { .. }));
    assert!(matches!(acts[1].intent, ActIntent::StopDesk { .. }));
    assert!(handoffs >= 1);
    assert!(ended_why_desk, "stream ended cleanly with Why::Desk");

    // Retention exactness: ONLY the 3 in-class frames were written to tape; the 3 out-of-class
    // frames were passed over with exact pre-filter continuity 1..=6 and zero non-unit steps!
    assert_eq!(received_text_frames.len(), 3);
    assert_eq!(passed_overs.len(), 1);
    let po = &passed_overs[0];
    assert_eq!(po.frames_written, 3);
    assert_eq!(po.frames_passed_over, 3);
    assert!(po.bytes_passed_over > 0);
    assert_eq!(po.used_field_dependencies, vec!["d1".to_owned()]);
    assert_eq!(po.spans.len(), 1);
    assert_eq!(po.spans[0].subscription_id, "s1");
    assert_eq!(po.spans[0].first_seq, Some(1));
    assert_eq!(po.spans[0].last_seq, Some(6));
    assert_eq!(po.spans[0].frames_read, 6);
    assert_eq!(po.spans[0].non_unit_steps, 0);

    // Replay the LIVE-RECORDED tape through `PlanPolicy`: ZERO mismatches!
    let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay live tape");
    assert_eq!(replay.acts_checked, 2);
    assert!(
        replay.mismatches.is_empty(),
        "live tape replay mismatches: {:?}",
        replay.mismatches
    );

    let _ = std::fs::remove_dir_all(&dir);
}

// =================================================================================================
// 8. Live host volume `statvfs` disk-guard check
// =================================================================================================

#[test]
fn host_disk_statvfs_live_volume_check() {
    let dir = fresh_temp_dir("disk-statvfs");
    let free = available_bytes(&dir).expect("statvfs free bytes");
    assert!(free > 0);

    let ok_guard = DiskGuard {
        free_floor_bytes: 1,
        margin_bytes: 1,
        check_every_ms: 1_000,
    };
    let ok_reading = check_disk_guard(&dir, &ok_guard).expect("ok disk guard");
    assert_eq!(ok_reading.decision, HostDiskDecision::Continue);

    let stop_guard = DiskGuard {
        free_floor_bytes: u64::MAX / 2,
        margin_bytes: 1,
        check_every_ms: 1_000,
    };
    let stop_reading = check_disk_guard(&dir, &stop_guard).expect("stop disk guard");
    assert_eq!(stop_reading.decision, HostDiskDecision::StopNearFloor);

    let _ = std::fs::remove_dir_all(&dir);
}

// =================================================================================================
// 9. Sierra control 1: omitted required StopDesk & omitted Startup caught by `replay_verify`
// =================================================================================================

#[test]
fn sierra_control_replay_catches_omitted_stop_and_omitted_startup() {
    // Control A: exact closed 4-record tape (`Began`, `Plan`, `Host(StopNearFloor)`, `Stopped`)
    // omitting the required `StopDesk` act -> MUST fail with `MissingRequiredAct(DiskCheck)`.
    let dir_stop = fresh_temp_dir("sierra-omitted-stop");
    let plan = sample_plan(2_000);
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let clock = fixed_clock(100_000);
    let (tape, _) = receipt::open(
        &dir_stop,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open tape");
    let receipt = tape.receipt();
    let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
    sup.state_plan(&receipt, plan_bytes.clone(), clock())
        .expect("plan");
    sup.state_host_reading(
        &receipt,
        HostReadingStatement {
            volume_path: dir_stop.display().to_string(),
            free_bytes: 512,
            floor_bytes: 1_024,
            margin_bytes: 1_024,
            decision: HostDiskDecision::StopNearFloor,
        },
        clock(),
    )
    .expect("host stop reading");
    tape.close().expect("close tape");

    let report_stop = replay_verify(&dir_stop, &PlanPolicy::new(plan.clone())).expect("replay");
    assert_eq!(report_stop.records_read, 4);
    assert_eq!(report_stop.acts_checked, 0);
    assert!(report_stop.required_triggers_checked >= 1);
    assert_eq!(report_stop.mismatches.len(), 1);
    assert!(matches!(
        &report_stop.mismatches[0],
        ReplayMismatch::MissingRequiredAct {
            trigger: Trigger::DiskCheck,
            expected_intent: ActIntent::StopDesk { .. },
            ..
        }
    ));

    // Control B: closed 4-record tape with `Host(Continue)` and ZERO `Startup` acts -> MUST fail
    // with `MissingRequiredAct(Startup)`.
    let dir_start = fresh_temp_dir("sierra-omitted-startup");
    let (tape2, _) = receipt::open(
        &dir_start,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open tape2");
    let receipt2 = tape2.receipt();
    let mut sup2 = Supervisor::new(plan.clone(), plan_digest).expect("sup2");
    sup2.state_plan(&receipt2, plan_bytes, clock())
        .expect("plan2");
    sup2.state_host_reading(
        &receipt2,
        HostReadingStatement {
            volume_path: dir_start.display().to_string(),
            free_bytes: 10_000_000_000,
            floor_bytes: 1_024,
            margin_bytes: 1_024,
            decision: HostDiskDecision::Continue,
        },
        clock(),
    )
    .expect("host continue");
    tape2.close().expect("close tape2");

    let report_start = replay_verify(&dir_start, &PlanPolicy::new(plan)).expect("replay2");
    assert_eq!(report_start.mismatches.len(), 1);
    assert!(matches!(
        &report_start.mismatches[0],
        ReplayMismatch::MissingRequiredAct {
            trigger: Trigger::Startup,
            expected_intent: ActIntent::OpenStream { .. },
            ..
        }
    ));

    let _ = std::fs::remove_dir_all(&dir_stop);
    let _ = std::fs::remove_dir_all(&dir_start);
}

// =================================================================================================
// 10. Sierra control 2: atomic graph batch on overflow, evidenced graph deltas & 1-subject rotator
// =================================================================================================

#[test]
fn sierra_control_atomic_graph_batch_and_rotator_observation_separation() {
    // --- Atomic 2-delta batch overflow leaves ZERO partial mutations ---
    let mut graph = VersionedGraph::new();
    graph
        .apply_batch(Seq(1), &[GraphDelta::insert_node("B")])
        .expect("seed B");
    assert_eq!(graph.version(), 1);
    assert_eq!(graph.applied_cut(), Seq(1));

    let overflowing_batch = vec![
        GraphDelta::insert_node("A"),
        GraphDelta::Node {
            id: "B".to_owned(),
            weight: i64::MAX,
        },
    ];
    assert!(graph.apply_batch(Seq(2), &overflowing_batch).is_err());
    assert!(
        !graph.has_node("A"),
        "node A from failed batch must NOT survive"
    );
    assert!(graph.has_node("B"));
    assert_eq!(graph.version(), 1);
    assert_eq!(graph.applied_cut(), Seq(1));

    // --- Evidenced graph deltas written to `capture/graph_delta` and replayed on recovery ---
    let dir = fresh_temp_dir("sierra-graph-tape");
    let plan = sample_plan(2_000);
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let clock = fixed_clock(200_000);
    let (tape, _) = receipt::open(
        &dir,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open");
    let receipt = tape.receipt();
    let mut sup = Supervisor::new(plan, plan_digest).expect("sup");
    sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");
    // Open a real authority-matching stream and record a real `What::Received` wire occurrence.
    let stream = receipt
        .open(
            "loopback",
            "loopback/ws:test",
            "ws",
            "wss://localhost/ws",
            clock(),
        )
        .expect("open stream");
    let stream_id = stream.name();
    let wire_seq = stream
        .received(
            Frame {
                kind: 0,
                bytes: b"{\"m\":\"M1\"}".to_vec(),
            },
            clock(),
        )
        .expect("wire received");
    stream.end(Why::Desk, clock()).expect("end stream");
    sup.register_opened_stream(stream_id, "loopback", "loopback/ws:test");
    sup.register_received_evidence(wire_seq, stream_id)
        .expect("register wire evidence");

    sup.state_graph_deltas(
        &receipt,
        "stream_a",
        wire_seq,
        &[
            GraphDelta::insert_node("M1"),
            GraphDelta::insert_node("E1"),
            GraphDelta::insert_pull_edge("M1", "in_event", "E1"),
        ],
        clock(),
    )
    .expect("state graph deltas");
    // Overflowing batch rejected BEFORE touching tape or memory!
    assert!(sup
        .state_graph_deltas(
            &receipt,
            "stream_a",
            wire_seq,
            &[
                GraphDelta::insert_node("GHOST"),
                GraphDelta::Node {
                    id: "M1".to_owned(),
                    weight: i64::MAX,
                },
            ],
            clock(),
        )
        .is_err());
    assert!(!sup.graph().has_node("GHOST"));
    tape.close().expect("close");

    let recovered = Supervisor::recover_from_tape(&dir).expect("recover");
    assert!(recovered.graph().has_node("M1"));
    assert!(recovered.graph().has_node("E1"));
    assert!(!recovered.graph().has_node("GHOST"));
    let roots: BTreeSet<String> = ["M1".to_owned()].into_iter().collect();
    assert!(recovered.graph().closure_of(&roots).reached.contains("E1"));

    // --- 1-subject SlotRotator: request != observation ---
    let pop1: BTreeSet<String> = ["ONLY_ONE".to_owned()].into_iter().collect();
    let mut rot = SlotRotator::new("stream_a", 1, &pop1);
    let turn = rot.rotate_slot(0, "sent_req_mkt_depth").expect("request 1");
    assert_eq!(turn.request_subject, "ONLY_ONE");
    assert!(rot.all_requested_in_epoch());
    assert!(
        !rot.epoch_complete(),
        "requesting a turn with zero delivered observations must NOT complete the epoch"
    );
    assert!(rot.observed_in_epoch().is_empty());
    assert_eq!(rot.completed_epochs(), 0);

    let ev = recovered
        .verify_observation_evidence("stream_a", 0, 0, wire_seq, "ONLY_ONE")
        .expect("verified observation evidence");
    let obs = rot
        .record_observation(&ev, "depth_snapshot_delivered")
        .expect("record obs");
    assert_eq!(obs.subject, "ONLY_ONE");
    assert_eq!(obs.evidence_seq, Some(wire_seq));
    assert!(rot.epoch_complete());
    assert_eq!(rot.completed_epochs(), 1);
    assert_eq!(rot.observed_in_epoch().get("ONLY_ONE"), Some(&wire_seq));

    let _ = std::fs::remove_dir_all(&dir);
}

// =================================================================================================
// 11. Sierra control 3: indeterminate transport failure keeps unresolved external effect open
// =================================================================================================

#[test]
fn sierra_control_indeterminate_transport_preserves_unresolved_effect() {
    let dir = fresh_temp_dir("sierra-indeterminate");
    let plan = sample_plan(2_000);
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let clock = fixed_clock(300_000);
    let (tape, _) = receipt::open(
        &dir,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open");
    let receipt = tape.receipt();
    let mut sup = Supervisor::new(plan, plan_digest).expect("sup");
    sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

    let auth = IssuedAuthority {
        route: "wss://localhost/ws".to_owned(),
        account: "DUR416015".to_owned(),
        operation: "subscribe".to_owned(),
        max_cash_effect_micros: 0,
        allowance_key: "test_ws".to_owned(),
        allowance_cost: 1,
        read_only_enforced: true,
    };
    let intent = ActIntent::Subscribe {
        entry_id: "stream_a".to_owned(),
        subjects: vec!["M1".to_owned()],
    };

    // Attempt 1: transport write/flush fails after bytes may have left (`IndeterminateTransport`).
    let a1 = match sup
        .issue_act(
            &receipt,
            Some("stream_a"),
            Trigger::Startup,
            clock(),
            auth.clone(),
            Vec::new(),
            intent.clone(),
        )
        .expect("issue a1")
    {
        IssueOutcome::Issued { attempt_id, .. } => attempt_id,
        IssueOutcome::RefusedLocalCapability { reason, .. } => panic!("refused: {reason}"),
    };
    sup.record_handoff(
        &receipt,
        a1,
        Some(StreamId(Seq(10))),
        HandoffResult::IndeterminateTransport {
            reason: "tls flush broken pipe after bytes may have left".to_owned(),
        },
        clock(),
    )
    .expect("indeterminate handoff");
    assert_eq!(sup.unresolved_attempts().len(), 1);
    assert!(
        sup.attempts()
            .get(&a1)
            .expect("a1")
            .unresolved_external_effect
    );

    // Even a local timeout MUST NOT clear the unresolved external effect!
    sup.record_outcome(
        &receipt,
        a1,
        OutcomeKind::TimedOut { after_ms: 5_000 },
        clock(),
    )
    .expect("timeout a1");
    assert!(
        sup.attempts()
            .get(&a1)
            .expect("a1")
            .unresolved_external_effect
    );

    // Attempt 2: strict pre-wire encoder refusal (`FailedBeforeWire`) DOES clear external effect.
    let a2 = match sup
        .issue_act(
            &receipt,
            Some("stream_a"),
            Trigger::Startup,
            clock(),
            auth,
            Vec::new(),
            intent,
        )
        .expect("issue a2")
    {
        IssueOutcome::Issued { attempt_id, .. } => attempt_id,
        IssueOutcome::RefusedLocalCapability { reason, .. } => panic!("refused: {reason}"),
    };
    sup.record_handoff(
        &receipt,
        a2,
        Some(StreamId(Seq(10))),
        HandoffResult::FailedBeforeWire {
            reason: "codec refused invalid subscription".to_owned(),
        },
        clock(),
    )
    .expect("before-wire handoff");
    assert!(
        !sup.attempts()
            .get(&a2)
            .expect("a2")
            .unresolved_external_effect
    );

    tape.close().expect("close");

    // Crash recovery preserves `a1` unresolved and `a2` resolved!
    let recovered = Supervisor::recover_from_tape(&dir).expect("recover");
    assert!(
        recovered
            .attempts()
            .get(&a1)
            .expect("rec a1")
            .unresolved_external_effect
    );
    assert!(
        !recovered
            .attempts()
            .get(&a2)
            .expect("rec a2")
            .unresolved_external_effect
    );

    let _ = std::fs::remove_dir_all(&dir);
}

// =================================================================================================
// 12. Sierra control 4: end-to-end TLS HTTP/1.1 `PagedRead` cursor chain + evidenced graph deltas
// =================================================================================================

struct PagedCatalogProjector;

impl FrameProjector for PagedCatalogProjector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        let Ok(val) = serde_json::from_slice::<serde_json::Value>(bytes) else {
            return FrameProjection::unsequenced_whole();
        };
        let mut deltas = Vec::new();
        if let Some(node) = val.get("node").and_then(|v| v.as_str()) {
            deltas.push(GraphDelta::insert_node(node));
        }
        let next_cursor = val
            .get("next")
            .and_then(|v| v.as_str())
            .map(ToOwned::to_owned);
        FrameProjection {
            subscription_id: None,
            seq: SeqField::Unsequenced,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor,
            graph_deltas: deltas,
            ack_correlation_id: None,
        }
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}

#[test]
fn end_to_end_http1_paged_read_and_graph_delta_replay() {
    let dir = fresh_temp_dir("e2e-http1-paged");
    let (server_cfg, trust) = generate_self_signed_tls();
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind http loopback");
    let addr = listener.local_addr().expect("addr");

    let pages_served = Arc::new(AtomicU64::new(0));
    let pages_served_s = pages_served.clone();

    let server_handle = thread::spawn(move || {
        // Serve 2 sequential TLS HTTP/1.1 connections (`/page1`, then `/page2`).
        for _ in 0..2 {
            let (tcp, _) = listener.accept().expect("accept http");
            let conn = ServerConnection::new(server_cfg.clone()).expect("tls");
            let mut tls = rustls::StreamOwned::new(conn, tcp);
            let mut req_buf = Vec::new();
            let mut tmp = [0u8; 2048];
            while !req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("read http req");
                assert!(n > 0);
                req_buf.extend_from_slice(&tmp[..n]);
            }
            let req_str = String::from_utf8(req_buf).expect("utf8 req");
            let first_line = req_str.lines().next().expect("request line");
            let body = if first_line.contains("/page1") {
                r#"{"node":"MKT_PAGE_1","next":"/page2"}"#
            } else {
                r#"{"node":"MKT_PAGE_2","next":null}"#
            };
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            tls.write_all(resp.as_bytes()).expect("write resp");
            tls.flush().expect("flush resp");
            tls.conn.send_close_notify();
            let _ = tls.flush();
            pages_served_s.fetch_add(1, Ordering::SeqCst);
        }
    });

    let mut plan = sample_plan(2_000);
    plan.entries = vec![PlanEntry {
        id: "catalog_paged".to_owned(),
        origin: "loopback".to_owned(),
        channel: "loopback/rest:markets".to_owned(),
        form: StreamForm::PagedRead,
        transport: TransportKind::Http1Tls,
        endpoint: format!("https://localhost:{}/page1", addr.port()),
        connect_addr: addr.to_string(),
        server_name: "localhost".to_owned(),
        allowance_key: "test_ws".to_owned(),
        authority: EntryAuthority::ReadOnly {
            account: "public".to_owned(),
        },
        root_rule: RootRule::Whole,
        silence_timeout_ms: 5_000,
        refresh_every_secs: None,
        max_subjects_per_connection: None,
        auth: None,
        feed: None,
        initial_subjects: Vec::new(),
        subscription_mode: SubscriptionMode::WholeChannel,
        subprotocol: None,
        request_headers: BTreeMap::new(),
        grammar_params: BTreeMap::new(),
    }];
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");

    let runtime = RecordRuntime {
        trust,
        clock: Arc::new(this_run::now),
        max_duration: Some(Duration::from_millis(500)),
        disk_probe: Box::new(|path, guard| {
            Ok(HostReadingStatement {
                volume_path: path.display().to_string(),
                free_bytes: 10_000_000_000,
                floor_bytes: guard.free_floor_bytes,
                margin_bytes: guard.margin_bytes,
                decision: HostDiskDecision::Continue,
            })
        }),
        projector_factory: Box::new(|_| Ok(Box::new(PagedCatalogProjector))),
    };

    let summary =
        run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
    server_handle.join().expect("server joined");

    assert_eq!(pages_served.load(Ordering::SeqCst), 2);
    assert!(!summary.tape_shut_seen);

    // Recovered graph from tape holds BOTH paged nodes via `capture/graph_delta`!
    let recovered = Supervisor::recover_from_tape(&dir).expect("recover paged tape");
    assert!(recovered.graph().has_node("MKT_PAGE_1"));
    assert!(recovered.graph().has_node("MKT_PAGE_2"));
    assert!(recovered.unresolved_attempts().is_empty());

    // Full replay of the paged session passes with ZERO mismatches!
    let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay paged");
    assert!(
        replay.mismatches.is_empty(),
        "paged replay mismatches: {:?}",
        replay.mismatches
    );

    let _ = std::fs::remove_dir_all(&dir);
}

// =================================================================================================
// 13. Sierra 296 control 1: cursor continuation respects StopDesk & window allowance boundary
// =================================================================================================

fn tape_contains_stop_desk(tape_dir: &std::path::Path) -> bool {
    let mut reader = directory::Reader::open(tape_dir);
    loop {
        match reader.next_item() {
            Ok(Next::Record(rec)) => {
                if let What::Stated { channel, bytes, .. } = &rec.what {
                    if channel == CHANNEL_ACT {
                        if let Ok(act) = ActStatement::decode(bytes) {
                            if matches!(act.intent, ActIntent::StopDesk { .. }) {
                                return true;
                            }
                        }
                    }
                }
            }
            Ok(Next::Marked { .. }) => {}
            Ok(Next::End(_)) | Err(_) => return false,
        }
    }
}

#[test]
fn sierra_296_paged_cursor_respects_stop_desk_and_window_allowance() {
    // --- Subtest A: peer holds Page 1 until StopDesk hits disk -> ZERO 2nd GET, Page 1 kept! ---
    {
        let dir = fresh_temp_dir("sierra296-stop-before-page2");
        let (server_cfg, trust) = generate_self_signed_tls();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let addr = listener.local_addr().expect("addr");
        listener
            .set_nonblocking(false)
            .expect("blocking accept for page 1");

        let gets_received = Arc::new(AtomicU64::new(0));
        let gets_s = gets_received.clone();
        let dir_s = dir.clone();

        let server = thread::spawn(move || {
            let (tcp, _) = listener.accept().expect("accept page 1");
            let conn = ServerConnection::new(server_cfg.clone()).expect("tls");
            let mut tls = rustls::StreamOwned::new(conn, tcp);
            let mut req_buf = Vec::new();
            let mut tmp = [0u8; 2048];
            while !req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("read page 1 req");
                assert!(n > 0);
                req_buf.extend_from_slice(&tmp[..n]);
            }
            gets_s.fetch_add(1, Ordering::SeqCst);

            // Hold response until the disk-floor StopDesk is synced on tape!
            let deadline = Instant::now() + Duration::from_secs(5);
            while !tape_contains_stop_desk(&dir_s) && Instant::now() < deadline {
                thread::sleep(Duration::from_millis(10));
            }
            assert!(
                tape_contains_stop_desk(&dir_s),
                "expected StopDesk to be durable on tape before releasing page 1"
            );

            let body = r#"{"node":"ESTABLISHED_PAGE_1","next":"/page2"}"#;
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            tls.write_all(resp.as_bytes()).expect("write page 1 resp");
            tls.flush().expect("flush page 1 resp");
            tls.conn.send_close_notify();
            let _ = tls.flush();

            // Briefly watch for any illegal 2nd GET after StopDesk!
            listener.set_nonblocking(true).expect("nonblocking");
            let watch_until = Instant::now() + Duration::from_millis(150);
            while Instant::now() < watch_until {
                if let Ok((_tcp2, _)) = listener.accept() {
                    gets_s.fetch_add(1, Ordering::SeqCst);
                    break;
                }
                thread::sleep(Duration::from_millis(10));
            }
        });

        let mut plan = sample_plan(2_000);
        plan.disk_guard.check_every_ms = 25;
        plan.allowances = vec![AllowanceSpec {
            key: "paged_one".to_owned(),
            max_concurrent: 1,
            max_per_window: 1,
            window_ms: 60_000,
        }];
        plan.entries = vec![PlanEntry {
            id: "catalog_paged".to_owned(),
            origin: "loopback".to_owned(),
            channel: "loopback/rest:markets".to_owned(),
            form: StreamForm::PagedRead,
            transport: TransportKind::Http1Tls,
            endpoint: format!("https://localhost:{}/page1", addr.port()),
            connect_addr: addr.to_string(),
            server_name: "localhost".to_owned(),
            allowance_key: "paged_one".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "public".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 5_000,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: None,
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        }];
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");

        let probe_calls = Arc::new(AtomicU64::new(0));
        let probe_calls_c = probe_calls.clone();
        let runtime = RecordRuntime {
            trust,
            clock: Arc::new(this_run::now),
            max_duration: Some(Duration::from_secs(5)),
            disk_probe: Box::new(move |path, guard| {
                let n = probe_calls_c.fetch_add(1, Ordering::SeqCst);
                let (free_bytes, decision) = if n == 0 {
                    (10_000_000_000, HostDiskDecision::Continue)
                } else {
                    (100_000, HostDiskDecision::StopNearFloor)
                };
                Ok(HostReadingStatement {
                    volume_path: path.display().to_string(),
                    free_bytes,
                    floor_bytes: guard.free_floor_bytes,
                    margin_bytes: guard.margin_bytes,
                    decision,
                })
            }),
            projector_factory: Box::new(|_| Ok(Box::new(PagedCatalogProjector))),
        };

        let summary =
            run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
        server.join().expect("server joined");

        assert!(summary.stopped_on_disk_floor);
        assert_eq!(
            gets_received.load(Ordering::SeqCst),
            1,
            "ZERO continuation GETs may be sent after StopDesk!"
        );

        let recovered = Supervisor::recover_from_tape(&dir).expect("recover");
        assert!(
            recovered.graph().has_node("ESTABLISHED_PAGE_1"),
            "traversal established by Page 1 response MUST be preserved"
        );
        assert_eq!(recovered.pending_cursor("catalog_paged"), Some("/page2"));

        let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay");
        assert!(
            replay.mismatches.is_empty(),
            "stop-before-page2 replay mismatches: {:?}",
            replay.mismatches
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    // --- Subtest B: max_per_window = 1 without stop -> supervisor refuses page 2 cleanly ---
    {
        let dir = fresh_temp_dir("sierra296-allowance-page1-only");
        let (server_cfg, trust) = generate_self_signed_tls();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let addr = listener.local_addr().expect("addr");

        let gets_received = Arc::new(AtomicU64::new(0));
        let gets_s = gets_received.clone();
        let server = thread::spawn(move || {
            let (tcp, _) = listener.accept().expect("accept page 1");
            let conn = ServerConnection::new(server_cfg.clone()).expect("tls");
            let mut tls = rustls::StreamOwned::new(conn, tcp);
            let mut req_buf = Vec::new();
            let mut tmp = [0u8; 2048];
            while !req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("read req");
                assert!(n > 0);
                req_buf.extend_from_slice(&tmp[..n]);
            }
            gets_s.fetch_add(1, Ordering::SeqCst);
            let body = r#"{"node":"ALLOWANCE_PAGE_1","next":"/page2"}"#;
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            tls.write_all(resp.as_bytes()).expect("write resp");
            tls.flush().expect("flush resp");
            tls.conn.send_close_notify();
            let _ = tls.flush();

            listener.set_nonblocking(true).expect("nonblocking");
            let watch_until = Instant::now() + Duration::from_millis(200);
            while Instant::now() < watch_until {
                if let Ok((_tcp2, _)) = listener.accept() {
                    gets_s.fetch_add(1, Ordering::SeqCst);
                    break;
                }
                thread::sleep(Duration::from_millis(10));
            }
        });

        let mut plan = sample_plan(2_000);
        plan.allowances = vec![AllowanceSpec {
            key: "paged_one".to_owned(),
            max_concurrent: 1,
            max_per_window: 1,
            window_ms: 60_000,
        }];
        plan.entries = vec![PlanEntry {
            id: "catalog_paged".to_owned(),
            origin: "loopback".to_owned(),
            channel: "loopback/rest:markets".to_owned(),
            form: StreamForm::PagedRead,
            transport: TransportKind::Http1Tls,
            endpoint: format!("https://localhost:{}/page1", addr.port()),
            connect_addr: addr.to_string(),
            server_name: "localhost".to_owned(),
            allowance_key: "paged_one".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "public".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 5_000,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: None,
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        }];
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");

        let runtime = RecordRuntime {
            trust,
            clock: Arc::new(this_run::now),
            max_duration: Some(Duration::from_millis(300)),
            disk_probe: Box::new(|path, guard| {
                Ok(HostReadingStatement {
                    volume_path: path.display().to_string(),
                    free_bytes: 10_000_000_000,
                    floor_bytes: guard.free_floor_bytes,
                    margin_bytes: guard.margin_bytes,
                    decision: HostDiskDecision::Continue,
                })
            }),
            projector_factory: Box::new(|_| Ok(Box::new(PagedCatalogProjector))),
        };

        let summary =
            run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
        server.join().expect("server joined");

        assert_eq!(
            gets_received.load(Ordering::SeqCst),
            1,
            "max_per_window=1 MUST block page 2 continuation!"
        );
        // Only Startup (page 1) + Shutdown (StopDesk) acts were issued.
        assert_eq!(summary.acts_issued, 2);

        let recovered = Supervisor::recover_from_tape(&dir).expect("recover");
        assert!(recovered.graph().has_node("ALLOWANCE_PAGE_1"));
        assert_eq!(recovered.pending_cursor("catalog_paged"), Some("/page2"));

        let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay");
        assert!(
            replay.mismatches.is_empty(),
            "allowance-bounded replay mismatches: {:?}",
            replay.mismatches
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}

// =================================================================================================
// 14. Sierra 296 control 2: two-entry plan catches unissued 2nd entry & window-bound DiskCheck
// =================================================================================================

#[test]
fn sierra_296_two_entry_plan_replay_catches_unissued_second_entry_and_unbound_disk() {
    // --- Subtest A: 2-entry plan issues only entry_1 + ConnectFailed -> replay catches entry_2 ---
    {
        let dir = fresh_temp_dir("sierra296-two-entry");
        let mut plan = sample_plan(2_000);
        let mut entry2 = plan.entries[0].clone();
        entry2.id = "stream_b".to_owned();
        entry2.endpoint = "wss://localhost/ws2".to_owned();
        plan.entries.push(entry2);

        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let clock = fixed_clock(500_000);
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            clock.clone(),
        )
        .expect("open");
        let receipt = tape.receipt();
        let policy = PlanPolicy::new(plan.clone());
        let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
        sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

        // Issue ONLY entry_1 (`stream_a`), record ConnectFailed, and NEVER issue `stream_b`!
        let a1 = match sup
            .evaluate_and_issue(&receipt, &policy, Trigger::Startup, clock())
            .expect("eval")
            .expect("issued")
        {
            IssueOutcome::Issued { attempt_id, .. } => attempt_id,
            IssueOutcome::RefusedLocalCapability { reason, .. } => panic!("refused: {reason}"),
        };
        sup.record_outcome(
            &receipt,
            a1,
            OutcomeKind::ConnectFailed("connection refused".to_owned()),
            clock(),
        )
        .expect("connect failed");
        tape.close().expect("close");

        let report = replay_verify(&dir, &policy).expect("replay");
        assert!(
            report.mismatches.iter().any(|m| matches!(
                m,
                ReplayMismatch::MissingRequiredAct {
                    trigger: Trigger::Startup,
                    expected_intent: ActIntent::OpenStream { entry_id, .. },
                    ..
                } if entry_id == "stream_b"
            )),
            "expected MissingRequiredAct for unissued stream_b, got {:?}",
            report.mismatches
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    // --- Subtest B: DiskCheck StopNearFloor followed by another capture/host before StopDesk ---
    {
        let dir = fresh_temp_dir("sierra296-disk-window");
        let plan = sample_plan(2_000);
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let clock = fixed_clock(600_000);
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            clock.clone(),
        )
        .expect("open");
        let receipt = tape.receipt();
        let policy = PlanPolicy::new(plan.clone());
        let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
        sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

        // First StopNearFloor with NO StopDesk issued!
        let first_floor_seq = sup
            .state_host_reading(
                &receipt,
                HostReadingStatement {
                    volume_path: "/tmp".to_owned(),
                    free_bytes: 100_000,
                    floor_bytes: 600_000_000,
                    margin_bytes: 200_000_000,
                    decision: HostDiskDecision::StopNearFloor,
                },
                clock(),
            )
            .expect("host 1");
        // Next capture/host reading closes the first DiskCheck trigger window!
        let second_at = clock();
        sup.state_host_reading(
            &receipt,
            HostReadingStatement {
                volume_path: "/tmp".to_owned(),
                free_bytes: 100_000,
                floor_bytes: 600_000_000,
                margin_bytes: 200_000_000,
                decision: HostDiskDecision::StopNearFloor,
            },
            second_at,
        )
        .expect("host 2");
        // Only the SECOND reading issues StopDesk — MUST NOT excuse the omitted first StopDesk!
        let _ = sup
            .evaluate_and_issue(&receipt, &policy, Trigger::DiskCheck, second_at)
            .expect("stop 2");
        tape.close().expect("close");

        let report = replay_verify(&dir, &policy).expect("replay");
        assert!(
            report.mismatches.iter().any(|m| matches!(
                m,
                ReplayMismatch::MissingRequiredAct {
                    trigger: Trigger::DiskCheck,
                    expected_at_cut,
                    expected_intent: ActIntent::StopDesk { .. },
                    ..
                } if *expected_at_cut == Seq(first_floor_seq.0 + 1)
            )),
            "expected MissingRequiredAct bound to first StopNearFloor cut {}, got {:?}",
            first_floor_seq.0 + 1,
            report.mismatches
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}

// =================================================================================================
// 15. Sierra 296 control 3: rejects future/absent source_seq on graph deltas and rotation
// =================================================================================================

#[test]
fn sierra_296_rejects_future_or_absent_source_seq_on_graph_and_rotation() {
    let dir = fresh_temp_dir("sierra296-future-seq");
    let plan = sample_plan(2_000);
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let clock = fixed_clock(700_000);
    let (tape, _) = receipt::open(
        &dir,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open");
    let receipt = tape.receipt();
    let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
    sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

    // 1. Live state_graph_deltas rejects future/absent Seq(999) with zero mutation!
    let live_err = sup
        .state_graph_deltas(
            &receipt,
            "stream_a",
            Seq(999),
            &[GraphDelta::insert_node("FUTURE_NODE")],
            clock(),
        )
        .expect_err("Seq(999) must fail live");
    assert!(matches!(
        live_err,
        SupervisorError::InvalidEvidenceProvenance { .. }
    ));
    assert!(!sup.graph().has_node("FUTURE_NODE"));

    // 2. SlotRotator + ObservationEvidence reject future Seq(999) & wrong slot!
    let pop1: BTreeSet<String> = ["ONLY_ONE".to_owned()].into_iter().collect();
    let mut rot = SlotRotator::new("stream_a", 2, &pop1);
    let _ = rot.rotate_slot(0, "requested").expect("rotate 0");
    assert!(
        ObservationEvidence::new(
            Seq(999),
            StreamId(Seq(2)),
            "stream_a",
            0,
            0,
            "ONLY_ONE",
            Seq(10)
        )
        .is_err(),
        "ObservationEvidence must reject seq >= applied_cut"
    );
    assert!(
        sup.verify_observation_evidence("stream_a", 0, 0, Seq(999), "ONLY_ONE")
            .is_err(),
        "Supervisor must reject absent/future rotation evidence"
    );
    // Valid evidence on the WRONG slot (slot 1 when requested on slot 0) is also rejected!
    let wrong_slot_ev = ObservationEvidence::new(
        Seq(5),
        StreamId(Seq(2)),
        "stream_a",
        1,
        0,
        "ONLY_ONE",
        Seq(10),
    )
    .expect("constructed");
    assert!(rot
        .record_observation(&wrong_slot_ev, "wrong_slot")
        .is_err());
    assert!(
        !rot.epoch_complete(),
        "rotator must remain incomplete after rejected evidence"
    );

    // 3. Adversarial raw `capture/graph_delta` referring to future Seq(999) fails recovery!
    let forged = GraphDeltaStatement {
        source_entry_id: "stream_a".to_owned(),
        source_seq: Some(Seq(999)),
        deltas: vec![EncodedGraphDelta::Node {
            id: "FORGED_FUTURE".to_owned(),
            weight: 1,
        }],
    };
    receipt
        .state(CHANNEL_GRAPH_DELTA, forged.encode(), clock())
        .expect("write raw forged delta");
    tape.close().expect("close");

    let rec_err = Supervisor::recover_from_tape(&dir)
        .expect_err("recovery MUST reject graph delta citing future Seq(999)");
    assert!(matches!(
        rec_err,
        SupervisorError::InvalidEvidenceProvenance { .. }
    ));

    let _ = std::fs::remove_dir_all(&dir);
}

// =================================================================================================
// 16. Sierra 296 control 4: rejects uncorrelated Seq(0) discharge & incomplete FTP TransferEnd
// =================================================================================================

fn spawn_loopback_ftp_server(
    payload: Vec<u8>,
    completion_reply: &'static str,
) -> (std::net::SocketAddr, thread::JoinHandle<()>) {
    let ctrl_listener = TcpListener::bind("127.0.0.1:0").expect("bind ftp ctrl");
    let ctrl_addr = ctrl_listener.local_addr().expect("ctrl addr");
    let handle = thread::spawn(move || {
        let (mut ctrl, _) = ctrl_listener.accept().expect("accept ftp ctrl");
        ctrl.write_all(b"220 loopback-ftp ready\r\n")
            .expect("greeting");
        let mut buf = [0u8; 1024];
        let mut pending_data: Option<TcpListener> = None;

        loop {
            let n = match ctrl.read(&mut buf) {
                Ok(0) | Err(_) => break,
                Ok(n) => n,
            };
            let cmd = String::from_utf8_lossy(&buf[..n]);
            for line in cmd.lines() {
                let upper = line.trim();
                if upper.starts_with("USER ") {
                    let _ = ctrl.write_all(b"331 password ok\r\n");
                } else if upper.starts_with("PASS ") {
                    let _ = ctrl.write_all(b"230 logged in\r\n");
                } else if upper.starts_with("TYPE ") {
                    let _ = ctrl.write_all(b"200 binary mode\r\n");
                } else if upper == "PASV" {
                    let dl = TcpListener::bind("127.0.0.1:0").expect("bind data");
                    let p = dl.local_addr().expect("data addr").port();
                    let p1 = p / 256;
                    let p2 = p % 256;
                    pending_data = Some(dl);
                    let _ = ctrl.write_all(
                        format!("227 Entering Passive Mode (127,0,0,1,{p1},{p2})\r\n").as_bytes(),
                    );
                } else if upper.starts_with("RETR ") {
                    let _ = ctrl.write_all(b"150 opening binary data connection\r\n");
                    if let Some(dl) = pending_data.take() {
                        if let Ok((mut ds, _)) = dl.accept() {
                            let _ = ds.write_all(&payload);
                            let _ = ds.flush();
                        }
                    }
                    let _ = ctrl.write_all(completion_reply.as_bytes());
                } else if upper == "QUIT" {
                    let _ = ctrl.write_all(b"221 bye\r\n");
                    return;
                }
            }
        }
    });
    (ctrl_addr, handle)
}

struct LineCountDocProjector;

impl FrameProjector for LineCountDocProjector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        let mut deltas = Vec::new();
        if let Ok(text) = std::str::from_utf8(bytes) {
            for line in text.lines().filter(|l| !l.trim().is_empty()) {
                deltas.push(GraphDelta::insert_node(format!("ftp_row:{line}")));
            }
        }
        FrameProjection {
            subscription_id: None,
            seq: SeqField::Unsequenced,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor: None,
            graph_deltas: deltas,
            ack_correlation_id: None,
        }
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}

#[test]
fn sierra_296_rejects_uncorrelated_seq0_discharge_and_incomplete_ftp_transfer() {
    // --- Subtest A: SettledByOrigin { ack_seq: Seq(0) } rejected both live and on recovery ---
    {
        let dir = fresh_temp_dir("sierra296-seq0-live");
        let plan = sample_plan(2_000);
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let clock = fixed_clock(800_000);
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            clock.clone(),
        )
        .expect("open");
        let receipt = tape.receipt();
        let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
        sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

        let auth = IssuedAuthority {
            route: "wss://localhost/ws".to_owned(),
            account: "DUR416015".to_owned(),
            operation: "subscribe".to_owned(),
            max_cash_effect_micros: 0,
            allowance_key: "test_ws".to_owned(),
            allowance_cost: 1,
            read_only_enforced: true,
        };
        let intent = ActIntent::Subscribe {
            entry_id: "stream_a".to_owned(),
            subjects: vec!["M1".to_owned()],
        };
        let a1 = match sup
            .issue_act(
                &receipt,
                Some("stream_a"),
                Trigger::Startup,
                clock(),
                auth,
                Vec::new(),
                intent,
            )
            .expect("issue")
        {
            IssueOutcome::Issued { attempt_id, .. } => attempt_id,
            IssueOutcome::RefusedLocalCapability { reason, .. } => panic!("refused: {reason}"),
        };
        let stream = receipt
            .open(
                "loopback",
                "loopback/ws:test",
                "ws",
                "wss://localhost/ws",
                clock(),
            )
            .expect("open stream");
        let stream_id = stream.name();
        let sent_seq = stream
            .sent(
                Frame {
                    kind: 0,
                    bytes: b"{\"id\":1,\"cmd\":\"subscribe\"}".to_vec(),
                },
                clock(),
            )
            .expect("sent subscribe");
        sup.register_opened_stream(stream_id, "loopback", "loopback/ws:test");
        sup.register_sent_evidence(sent_seq, stream_id)
            .expect("reg sent");
        sup.record_handoff(
            &receipt,
            a1,
            Some(stream_id),
            HandoffResult::IndeterminateTransport {
                reason: "broken pipe after write".to_owned(),
            },
            clock(),
        )
        .expect("indeterminate");

        // Attempting to discharge with Seq(0) (Began) MUST fail live and leave effect unresolved!
        let err = sup
            .record_outcome(
                &receipt,
                a1,
                OutcomeKind::SettledByOrigin { ack_seq: Seq(0) },
                clock(),
            )
            .expect_err("Seq(0) discharge MUST fail");
        assert!(matches!(
            err,
            SupervisorError::InvalidEvidenceProvenance { .. }
        ));
        assert!(
            sup.attempts()
                .get(&a1)
                .expect("a1")
                .unresolved_external_effect
        );

        // Now deliver a genuine subsequent origin reply on the same stream -> cleanly settles!
        let real_ack_seq = stream
            .received(
                Frame {
                    kind: 0,
                    bytes: b"{\"type\":\"subscribed\"}".to_vec(),
                },
                clock(),
            )
            .expect("real ack");
        stream.end(Why::Desk, clock()).expect("end stream");
        sup.register_received_evidence(real_ack_seq, stream_id)
            .expect("reg ack");
        sup.record_outcome(
            &receipt,
            a1,
            OutcomeKind::SettledByOrigin {
                ack_seq: real_ack_seq,
            },
            clock(),
        )
        .expect("correlated discharge succeeds");
        assert!(
            !sup.attempts()
                .get(&a1)
                .expect("a1")
                .unresolved_external_effect
        );
        tape.close().expect("close");

        let recovered = Supervisor::recover_from_tape(&dir).expect("recover correlated");
        assert!(
            !recovered
                .attempts()
                .get(&a1)
                .expect("rec a1")
                .unresolved_external_effect
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    // Raw adversarial `SettledByOrigin { ack_seq: Seq(0) }` written directly on tape fails recovery!
    {
        let dir = fresh_temp_dir("sierra296-seq0-raw-tape");
        let plan = sample_plan(2_000);
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let clock = fixed_clock(850_000);
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            clock.clone(),
        )
        .expect("open");
        let receipt = tape.receipt();
        let mut sup = Supervisor::new(plan, plan_digest).expect("sup");
        sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");
        let a1 = match sup
            .issue_act(
                &receipt,
                Some("stream_a"),
                Trigger::Startup,
                clock(),
                IssuedAuthority {
                    route: "wss://localhost/ws".to_owned(),
                    account: "DUR416015".to_owned(),
                    operation: "subscribe".to_owned(),
                    max_cash_effect_micros: 0,
                    allowance_key: "test_ws".to_owned(),
                    allowance_cost: 1,
                    read_only_enforced: true,
                },
                Vec::new(),
                ActIntent::Subscribe {
                    entry_id: "stream_a".to_owned(),
                    subjects: vec!["M1".to_owned()],
                },
            )
            .expect("issue")
        {
            IssueOutcome::Issued { attempt_id, .. } => attempt_id,
            IssueOutcome::RefusedLocalCapability { reason, .. } => panic!("refused: {reason}"),
        };
        sup.record_handoff(
            &receipt,
            a1,
            None,
            HandoffResult::IndeterminateTransport {
                reason: "reset".to_owned(),
            },
            clock(),
        )
        .expect("handoff");
        let forged_outcome = OutcomeStatement {
            attempt_id: a1,
            outcome: OutcomeKind::SettledByOrigin { ack_seq: Seq(0) },
        };
        receipt
            .state(CHANNEL_OUTCOME, forged_outcome.encode(), clock())
            .expect("write raw outcome");
        tape.close().expect("close");

        let rec_err = Supervisor::recover_from_tape(&dir)
            .expect_err("recovery MUST reject raw Seq(0) discharge");
        assert!(matches!(
            rec_err,
            SupervisorError::InvalidEvidenceProvenance { .. }
        ));
        let _ = std::fs::remove_dir_all(&dir);
    }

    // --- Subtest B: FTP 426 EofWithoutPositiveCompletion vs 226 CompletedWith226 ---
    {
        // Case 1: FTP 426 aborted -> ZERO graph deltas, attempt stays unresolved!
        let dir = fresh_temp_dir("sierra296-ftp-426");
        let (addr, server) = spawn_loopback_ftp_server(
            b"PARTIAL_ROW_DO_NOT_PROJECT\n".to_vec(),
            "426 Connection closed; transfer aborted\r\n",
        );
        let mut plan = sample_plan(2_000);
        plan.entries = vec![PlanEntry {
            id: "cme_ftp".to_owned(),
            origin: "cme".to_owned(),
            channel: "cme/ftp-product-file".to_owned(),
            form: StreamForm::Document,
            transport: TransportKind::FtpPassive,
            endpoint: format!("ftp://127.0.0.1:{}/fprf/csv/ec.csv", addr.port()),
            connect_addr: addr.to_string(),
            server_name: "127.0.0.1".to_owned(),
            allowance_key: "test_ws".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "anonymous".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 5_000,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: None,
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        }];
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let runtime = RecordRuntime {
            trust: TrustStore::webpki_mozilla(),
            clock: Arc::new(this_run::now),
            max_duration: Some(Duration::from_millis(300)),
            disk_probe: Box::new(|path, guard| {
                Ok(HostReadingStatement {
                    volume_path: path.display().to_string(),
                    free_bytes: 10_000_000_000,
                    floor_bytes: guard.free_floor_bytes,
                    margin_bytes: guard.margin_bytes,
                    decision: HostDiskDecision::Continue,
                })
            }),
            projector_factory: Box::new(|_| Ok(Box::new(LineCountDocProjector))),
        };
        let _ =
            run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
        server.join().expect("ftp server");

        let recovered = Supervisor::recover_from_tape(&dir).expect("recover ftp 426");
        assert!(
            !recovered
                .graph()
                .has_node("ftp_row:PARTIAL_ROW_DO_NOT_PROJECT"),
            "incomplete FTP 426 bytes MUST NOT be projected into graph deltas!"
        );
        assert_eq!(
            recovered.unresolved_attempts().len(),
            1,
            "incomplete FTP 426 MUST leave external effect unresolved!"
        );
        let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay ftp 426");
        assert!(replay.mismatches.is_empty(), "{:?}", replay.mismatches);
        let _ = std::fs::remove_dir_all(&dir);
    }

    {
        // Case 2: FTP 226 positive completion -> graph deltas projected & correlated discharge!
        let dir = fresh_temp_dir("sierra296-ftp-226");
        let (addr, server) =
            spawn_loopback_ftp_server(b"COMPLETE_ROW_226\n".to_vec(), "226 Transfer complete\r\n");
        let mut plan = sample_plan(2_000);
        plan.entries = vec![PlanEntry {
            id: "cme_ftp".to_owned(),
            origin: "cme".to_owned(),
            channel: "cme/ftp-product-file".to_owned(),
            form: StreamForm::Document,
            transport: TransportKind::FtpPassive,
            endpoint: format!("ftp://127.0.0.1:{}/fprf/csv/ec.csv", addr.port()),
            connect_addr: addr.to_string(),
            server_name: "127.0.0.1".to_owned(),
            allowance_key: "test_ws".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "anonymous".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 5_000,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: None,
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        }];
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let runtime = RecordRuntime {
            trust: TrustStore::webpki_mozilla(),
            clock: Arc::new(this_run::now),
            max_duration: Some(Duration::from_millis(300)),
            disk_probe: Box::new(|path, guard| {
                Ok(HostReadingStatement {
                    volume_path: path.display().to_string(),
                    free_bytes: 10_000_000_000,
                    floor_bytes: guard.free_floor_bytes,
                    margin_bytes: guard.margin_bytes,
                    decision: HostDiskDecision::Continue,
                })
            }),
            projector_factory: Box::new(|_| Ok(Box::new(LineCountDocProjector))),
        };
        let _ =
            run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
        server.join().expect("ftp server");

        let recovered = Supervisor::recover_from_tape(&dir).expect("recover ftp 226");
        assert!(recovered.graph().has_node("ftp_row:COMPLETE_ROW_226"));
        assert!(
            recovered.unresolved_attempts().is_empty(),
            "FTP 226 MUST settle cleanly with correlated transfer_end_seq!"
        );
        let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay ftp 226");
        assert!(replay.mismatches.is_empty(), "{:?}", replay.mismatches);
        let _ = std::fs::remove_dir_all(&dir);
    }
}

// =================================================================================================
// 17. Stale applied_cut surplus issuance + allowance violation + NTP AfterSend + Timer resume
// =================================================================================================

#[test]
fn sierra_44d_stale_applied_cut_surplus_continuation_and_allowance_violation() {
    let dir = fresh_temp_dir("sierra44d-stale-cut");
    let mut plan = sample_plan(2_000);
    plan.allowances = vec![AllowanceSpec {
        key: "test_ws".to_owned(),
        max_concurrent: 2,
        max_per_window: 2,
        window_ms: 60_000,
    }];
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let clock = fixed_clock(900_000);
    let (tape, _) = receipt::open(
        &dir,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open");
    let receipt = tape.receipt();
    let policy = PlanPolicy::new(plan.clone());
    let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
    sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

    // 1. Valid startup act (`applied_cut = Seq(2)`).
    let _ = sup
        .evaluate_and_issue(&receipt, &policy, Trigger::Startup, clock())
        .expect("startup")
        .expect("issued");
    let valid_startup_act = sup.attempts().get(&1).expect("a1").act.clone();

    // 2. Valid StopDesk (`Shutdown`).
    let _ = sup
        .evaluate_and_issue(&receipt, &policy, Trigger::Shutdown, clock())
        .expect("shutdown")
        .expect("stop");

    // 3. Inject a surplus duplicate act AFTER StopDesk reusing the earlier pre-stop `applied_cut`
    //    and trace! Single-pass replay MUST catch `StaleAppliedCut`!
    let mut surplus = valid_startup_act;
    surplus.attempt_id = 99;
    receipt
        .state(CHANNEL_ACT, surplus.encode(), clock())
        .expect("inject surplus act");
    tape.close().expect("close");

    let report = replay_verify(&dir, &policy).expect("replay");
    assert!(
        report
            .mismatches
            .iter()
            .any(|m| matches!(m, ReplayMismatch::StaleAppliedCut { attempt_id: 99, .. })),
        "expected StaleAppliedCut on surplus post-stop act, got {:?}",
        report.mismatches
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sierra_44d_ntp_after_send_timeout_preserves_unresolved_effect() {
    let dir = fresh_temp_dir("sierra44d-ntp-timeout");
    let silent_udp = UdpSocket::bind("127.0.0.1:0").expect("bind silent udp");
    let udp_addr = silent_udp.local_addr().expect("udp addr");
    silent_udp
        .set_read_timeout(Some(Duration::from_secs(3)))
        .expect("timeout");

    let got_48_bytes = Arc::new(AtomicBool::new(false));
    let got_s = got_48_bytes.clone();
    let peer = thread::spawn(move || {
        let mut buf = [0u8; 64];
        if let Ok((n, _src)) = silent_udp.recv_from(&mut buf) {
            if n == 48 {
                got_s.store(true, Ordering::SeqCst);
            }
        }
        // Intentionally send ZERO reply so NTP times out strictly AFTER witnessed UDP send!
    });

    let mut plan = sample_plan(2_000);
    plan.entries = vec![PlanEntry {
        id: "ntp_silent".to_owned(),
        origin: "cloudflare_ntp".to_owned(),
        channel: "ntp/v4".to_owned(),
        form: StreamForm::Document,
        transport: TransportKind::NtpUdp,
        endpoint: format!("ntp://{udp_addr}"),
        connect_addr: udp_addr.to_string(),
        server_name: "127.0.0.1".to_owned(),
        allowance_key: "test_ws".to_owned(),
        authority: EntryAuthority::ReadOnly {
            account: "public".to_owned(),
        },
        root_rule: RootRule::Whole,
        silence_timeout_ms: 120,
        refresh_every_secs: None,
        max_subjects_per_connection: None,
        auth: None,
        feed: None,
        initial_subjects: Vec::new(),
        subscription_mode: SubscriptionMode::WholeChannel,
        subprotocol: None,
        request_headers: BTreeMap::new(),
        grammar_params: BTreeMap::new(),
    }];
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let runtime = RecordRuntime {
        trust: TrustStore::webpki_mozilla(),
        clock: Arc::new(this_run::now),
        max_duration: Some(Duration::from_millis(320)),
        disk_probe: Box::new(|path, guard| {
            Ok(HostReadingStatement {
                volume_path: path.display().to_string(),
                free_bytes: 10_000_000_000,
                floor_bytes: guard.free_floor_bytes,
                margin_bytes: guard.margin_bytes,
                decision: HostDiskDecision::Continue,
            })
        }),
        projector_factory: Box::new(|entry| capture::grammars::projector_in(catalog(), entry)),
    };

    let _ = run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
    peer.join().expect("udp peer");
    assert!(
        got_48_bytes.load(Ordering::SeqCst),
        "UDP peer must have received the 48-byte NTP request"
    );

    let recovered = Supervisor::recover_from_tape(&dir).expect("recover ntp timeout");
    let ntp_attempt = recovered
        .attempts()
        .values()
        .find(|a| matches!(a.act.intent, ActIntent::NtpSync { .. }))
        .expect("ntp attempt");
    assert!(
        matches!(
            ntp_attempt.handoff.as_ref().map(|h| &h.result),
            Some(HandoffResult::AcceptedByTransport { .. })
        ),
        "witnessed UDP send MUST record AcceptedByTransport"
    );
    assert!(
        matches!(
            ntp_attempt.outcome.as_ref().map(|o| &o.outcome),
            Some(OutcomeKind::TimedOut { .. })
        ),
        "post-send NTP timeout MUST record TimedOut, never ConnectFailed"
    );
    assert!(
        ntp_attempt.unresolved_external_effect,
        "post-send NTP timeout MUST preserve unresolved_external_effect = true"
    );

    let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay ntp timeout");
    assert!(replay.mismatches.is_empty(), "{:?}", replay.mismatches);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sierra_44d_timer_resumes_parked_cursor_after_allowance_window() {
    let dir = fresh_temp_dir("sierra44d-timer-resume");
    let (server_cfg, trust) = generate_self_signed_tls();
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
    let addr = listener.local_addr().expect("addr");

    let pages_served = Arc::new(AtomicU64::new(0));
    let pages_s = pages_served.clone();
    let server = thread::spawn(move || {
        for _ in 0..2 {
            let (tcp, _) = listener.accept().expect("accept");
            let conn = ServerConnection::new(server_cfg.clone()).expect("tls");
            let mut tls = rustls::StreamOwned::new(conn, tcp);
            let mut req_buf = Vec::new();
            let mut tmp = [0u8; 2048];
            while !req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("read req");
                assert!(n > 0);
                req_buf.extend_from_slice(&tmp[..n]);
            }
            let req_str = String::from_utf8(req_buf).expect("utf8");
            let first = req_str.lines().next().expect("line");
            let body = if first.contains("/page1") {
                r#"{"node":"RESUMED_PAGE_1","next":"/page2"}"#
            } else {
                r#"{"node":"RESUMED_PAGE_2","next":null}"#
            };
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            tls.write_all(resp.as_bytes()).expect("write");
            tls.flush().expect("flush");
            tls.conn.send_close_notify();
            let _ = tls.flush();
            pages_s.fetch_add(1, Ordering::SeqCst);
        }
    });

    let mut plan = sample_plan(2_000);
    // max_per_window=1 over 80ms: Page 1 exhausts window, parks cursor; Timer resumes Page 2!
    plan.allowances = vec![AllowanceSpec {
        key: "fast_window".to_owned(),
        max_concurrent: 1,
        max_per_window: 1,
        window_ms: 80,
    }];
    plan.entries = vec![PlanEntry {
        id: "catalog_resumable".to_owned(),
        origin: "loopback".to_owned(),
        channel: "loopback/rest:markets".to_owned(),
        form: StreamForm::PagedRead,
        transport: TransportKind::Http1Tls,
        endpoint: format!("https://localhost:{}/page1", addr.port()),
        connect_addr: addr.to_string(),
        server_name: "localhost".to_owned(),
        allowance_key: "fast_window".to_owned(),
        authority: EntryAuthority::ReadOnly {
            account: "public".to_owned(),
        },
        root_rule: RootRule::Whole,
        silence_timeout_ms: 5_000,
        refresh_every_secs: None,
        max_subjects_per_connection: None,
        auth: None,
        feed: None,
        initial_subjects: Vec::new(),
        subscription_mode: SubscriptionMode::WholeChannel,
        subprotocol: None,
        request_headers: BTreeMap::new(),
        grammar_params: BTreeMap::new(),
    }];
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let runtime = RecordRuntime {
        trust,
        clock: Arc::new(this_run::now),
        max_duration: Some(Duration::from_millis(450)),
        disk_probe: Box::new(|path, guard| {
            Ok(HostReadingStatement {
                volume_path: path.display().to_string(),
                free_bytes: 10_000_000_000,
                floor_bytes: guard.free_floor_bytes,
                margin_bytes: guard.margin_bytes,
                decision: HostDiskDecision::Continue,
            })
        }),
        projector_factory: Box::new(|_| Ok(Box::new(PagedCatalogProjector))),
    };

    let _ = run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
    server.join().expect("server");
    assert_eq!(pages_served.load(Ordering::SeqCst), 2);

    let recovered = Supervisor::recover_from_tape(&dir).expect("recover");
    assert!(recovered.graph().has_node("RESUMED_PAGE_1"));
    assert!(recovered.graph().has_node("RESUMED_PAGE_2"));
    assert!(recovered.pending_cursor("catalog_resumable").is_none());

    let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay timer resume");
    assert!(replay.mismatches.is_empty(), "{:?}", replay.mismatches);

    let _ = std::fs::remove_dir_all(&dir);
}

// =================================================================================================
// 20-22. Bounded O(active+W) SeqIndex + zero-clone graph validation + refused-sub latch + restart
// =================================================================================================

#[test]
fn sierra_a66_bounded_seq_index_caps_memory_and_zero_clone_graph_validates() {
    let dir = fresh_temp_dir("sierra-a66-bounded-ram");
    let plan = sample_plan(2_000);
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let clock = fixed_clock(1_000_000);
    let (tape, _) = receipt::open(
        &dir,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open");
    let receipt = tape.receipt();
    let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
    sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

    let sid = StreamId(Seq(5));
    sup.register_opened_stream(sid, "loopback", "loopback/ws:test");

    // Issue and hand off an open Subscribe attempt whose sent_seq = Seq(10) MUST stay pinned even
    // after 70,000 subsequent wire frames evict unpinned entries from the bounded ring!
    let issue = sup
        .issue_act(
            &receipt,
            Some("stream_a"),
            Trigger::Record(Seq(4)),
            clock(),
            IssuedAuthority {
                route: "wss://localhost/ws".to_owned(),
                account: "DUR416015".to_owned(),
                operation: "subscribe".to_owned(),
                max_cash_effect_micros: 0,
                allowance_key: "test_ws".to_owned(),
                allowance_cost: 1,
                read_only_enforced: true,
            },
            vec![],
            ActIntent::Subscribe {
                entry_id: "stream_a".to_owned(),
                subjects: vec!["MKT_A".to_owned()],
            },
        )
        .expect("issue sub");
    let attempt_id = match issue {
        IssueOutcome::Issued { attempt_id, .. } => attempt_id,
        IssueOutcome::RefusedLocalCapability { reason, .. } => {
            panic!("unexpected refusal: {reason}")
        }
    };
    sup.register_sent_evidence(Seq(10), sid).expect("reg sent");
    sup.record_handoff(
        &receipt,
        attempt_id,
        Some(sid),
        HandoffResult::AcceptedByTransport { sent_seq: Seq(10) },
        clock(),
    )
    .expect("handoff");
    assert_eq!(sup.pinned_sent_len(), 1);

    // Push 70,000 received and 70,000 sent wire seqs — memory MUST remain bounded by
    // MAX_SEQ_INDEX_WINDOW (65_536) + pinned entries!
    for i in 100u64..70_100u64 {
        sup.register_received_evidence(Seq(i), sid).expect("rec");
        sup.register_sent_evidence(Seq(i + 100_000), sid)
            .expect("sent");
    }
    assert!(
        sup.known_received_len() <= capture::supervisor::MAX_SEQ_INDEX_WINDOW + 4,
        "known_received_len grew unbounded: {}",
        sup.known_received_len()
    );
    assert!(
        sup.known_sent_len() <= capture::supervisor::MAX_SEQ_INDEX_WINDOW + 4,
        "known_sent_len grew unbounded: {}",
        sup.known_sent_len()
    );

    // Pinned sent_seq Seq(10) MUST still settle cleanly against recent ack Seq(70_099), then unpin!
    sup.record_outcome(
        &receipt,
        attempt_id,
        OutcomeKind::SettledByOrigin {
            ack_seq: Seq(70_099),
        },
        clock(),
    )
    .expect("settle pinned attempt across 70k frames");
    assert_eq!(sup.pinned_sent_len(), 0);
    assert!(
        sup.active_scope("stream_a").contains("MKT_A"),
        "settled Subscribe MUST record acknowledged active_scope"
    );

    // Zero-clone validate_batch must reject i64 overflow with zero mutation to graph.
    sup.graph_mut()
        .apply_batch(
            Seq(200_000),
            &[GraphDelta::Node {
                id: "MAX_NODE".to_owned(),
                weight: i64::MAX,
            }],
        )
        .expect("seed max");
    let err = sup
        .state_graph_deltas(
            &receipt,
            "stream_a",
            Seq(70_099),
            &[GraphDelta::Node {
                id: "MAX_NODE".to_owned(),
                weight: 1,
            }],
            clock(),
        )
        .expect_err("overflow must fail in validate_batch");
    assert!(matches!(err, SupervisorError::Graph(_)));
    assert_eq!(sup.graph().version(), 1);

    tape.close().expect("close");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sierra_a66_refused_subscribe_does_not_latch_and_stream_end_clears_state() {
    let dir = fresh_temp_dir("sierra-a66-refuse-latch");
    let plan = sample_plan(2_000);
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let clock = fixed_clock(1_100_000);
    let (tape, _) = receipt::open(
        &dir,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open");
    let receipt = tape.receipt();
    let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
    sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

    // Attempt a Subscribe with forbidden non-zero cash effect -> RefusedLocalCapability!
    let res = sup
        .issue_act(
            &receipt,
            Some("stream_a"),
            Trigger::Record(Seq(2)),
            clock(),
            IssuedAuthority {
                route: "wss://localhost/ws".to_owned(),
                account: "DUR416015".to_owned(),
                operation: "subscribe".to_owned(),
                max_cash_effect_micros: 1_000,
                allowance_key: "test_ws".to_owned(),
                allowance_cost: 1,
                read_only_enforced: true,
            },
            vec![],
            ActIntent::Subscribe {
                entry_id: "stream_a".to_owned(),
                subjects: vec!["MKT_X".to_owned()],
            },
        )
        .expect("refuse cleanly");
    assert!(matches!(res, IssueOutcome::RefusedLocalCapability { .. }));
    assert!(
        !sup.is_entry_subscribed("stream_a"),
        "RefusedLocalCapability MUST NOT latch entry_subscribed!"
    );

    // Valid OpenStream -> Connected -> mark_stream_ended clears connected/subscribed/active_scope,
    // keeps started_entries monotonic, frees pending attempt, and lets Timer reconnect!
    let open = sup
        .issue_act(
            &receipt,
            Some("stream_a"),
            Trigger::Startup,
            clock(),
            IssuedAuthority {
                route: "wss://localhost/ws".to_owned(),
                account: "DUR416015".to_owned(),
                operation: "open_stream".to_owned(),
                max_cash_effect_micros: 0,
                allowance_key: "test_ws".to_owned(),
                allowance_cost: 1,
                read_only_enforced: true,
            },
            vec![],
            ActIntent::OpenStream {
                entry_id: "stream_a".to_owned(),
                origin: "loopback".to_owned(),
                channel: "loopback/ws:test".to_owned(),
                endpoint: "wss://localhost/ws".to_owned(),
            },
        )
        .expect("open");
    let open_id = match open {
        IssueOutcome::Issued { attempt_id, .. } => attempt_id,
        IssueOutcome::RefusedLocalCapability { .. } => panic!("unexpected refusal"),
    };
    sup.record_handoff(
        &receipt,
        open_id,
        Some(StreamId(Seq(6))),
        HandoffResult::AcceptedByTransport { sent_seq: Seq(6) },
        clock(),
    )
    .expect("handoff");
    assert!(sup.is_entry_connected("stream_a"));
    assert!(!sup.has_disconnected_streaming_entry());
    sup.mark_stream_ended("stream_a", Some(StreamId(Seq(6))), Some(Seq(7)));
    assert!(!sup.is_entry_connected("stream_a"));
    assert!(!sup.is_entry_subscribed("stream_a"));
    assert!(sup.started_entries().contains("stream_a"));
    assert!(sup.has_disconnected_streaming_entry());

    // Timer trigger MUST now propose a clean reconnect `OpenStream` under allowance!
    let policy = PlanPolicy::new(plan);
    let reconnect = sup
        .evaluate_and_issue(
            &receipt,
            &policy,
            Trigger::Timer {
                deadline_mono_ns: clock().monotonic_ns,
            },
            clock(),
        )
        .expect("timer reconnect")
        .expect("must propose reconnect");
    match reconnect {
        IssueOutcome::Issued { intent, .. } => {
            assert!(matches!(
                intent,
                ActIntent::OpenStream { ref entry_id, .. } if entry_id == "stream_a"
            ));
        }
        IssueOutcome::RefusedLocalCapability { reason, .. } => {
            panic!("unexpected refusal on reconnect: {reason}")
        }
    }

    tape.close().expect("close");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sierra_a66_startup_recovers_prior_tape_prefix_and_preserves_state() {
    let dir = fresh_temp_dir("sierra-a66-restart-recover");
    let mut plan = sample_plan(2_000);
    // Use an entry that connects to a closed local port so session 1 finishes cleanly with a recorded
    // attempt, then session 2 reopens the SAME tape_dir and MUST recover attempt_id continuity!
    let listener = TcpListener::bind("127.0.0.1:0").expect("ephemeral port");
    let closed_port = listener.local_addr().expect("addr").port();
    drop(listener);
    plan.entries = vec![PlanEntry {
        id: "oneshot_closed".to_owned(),
        origin: "loopback".to_owned(),
        channel: "loopback/rest:markets".to_owned(),
        form: StreamForm::Document,
        transport: TransportKind::Http1Tls,
        endpoint: format!("https://127.0.0.1:{closed_port}/doc"),
        connect_addr: format!("127.0.0.1:{closed_port}"),
        server_name: "localhost".to_owned(),
        allowance_key: "test_ws".to_owned(),
        authority: EntryAuthority::ReadOnly {
            account: "public".to_owned(),
        },
        root_rule: RootRule::Whole,
        silence_timeout_ms: 1_000,
        refresh_every_secs: None,
        max_subjects_per_connection: None,
        auth: None,
        feed: None,
        initial_subjects: Vec::new(),
        subscription_mode: SubscriptionMode::WholeChannel,
        subprotocol: None,
        request_headers: BTreeMap::new(),
        grammar_params: BTreeMap::new(),
    }];
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let make_runtime = || RecordRuntime {
        trust: TrustStore::webpki_mozilla(),
        clock: Arc::new(this_run::now),
        max_duration: Some(Duration::from_millis(150)),
        disk_probe: Box::new(|path, guard| {
            Ok(HostReadingStatement {
                volume_path: path.display().to_string(),
                free_bytes: 10_000_000_000,
                floor_bytes: guard.free_floor_bytes,
                margin_bytes: guard.margin_bytes,
                decision: HostDiskDecision::Continue,
            })
        }),
        projector_factory: Box::new(|_| {
            Ok(Box::new(capture::stream_runner::WholePassThroughProjector))
        }),
    };

    let s1 = run_record_session(
        plan.clone(),
        plan_bytes.clone(),
        plan_digest,
        &dir,
        make_runtime(),
    )
    .expect("session 1");
    assert!(s1.acts_issued >= 2);

    let s2 = run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, make_runtime())
        .expect("session 2 recovers prior tape");
    assert!(
        s2.acts_issued > s1.acts_issued,
        "restarted supervisor MUST carry prior attempts forward (s1={}, s2={})",
        s1.acts_issued,
        s2.acts_issued
    );

    let recovered = Supervisor::recover_from_tape(&dir).expect("recover combined tape");
    assert_eq!(recovered.attempts().len(), s2.acts_issued);
    let report = capture::supervisor::replay_verify_with_policy_factory(&dir, &|p| {
        Box::new(PlanPolicy::new(p.clone()))
    })
    .expect("replay verify across both restarted runs");
    assert!(
        report.mismatches.is_empty(),
        "restarted multi-run tape MUST replay cleanly: {:?}",
        report.mismatches
    );
    assert_eq!(
        usize::try_from(report.acts_checked).expect("acts fit usize"),
        s2.acts_issued
    );
    let _ = std::fs::remove_dir_all(&dir);
}

// =================================================================================================
// 23-27. Sierra 384d763 controls: crash-before-handoff restart, unacked Subscribe reconnect,
// allowance-deferred Timer startup + cursor survival, cold cache-miss tape lookup,
// and pre-Ended StaleAppliedCut + send-preceding-act provenance rejection.
// =================================================================================================

struct CorrelatedSubProjector {
    next_req_id: u64,
}

impl FrameProjector for CorrelatedSubProjector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        let Ok(val) = serde_json::from_slice::<serde_json::Value>(bytes) else {
            return FrameProjection::unsequenced_whole();
        };
        let ack_id = val
            .get("ack")
            .and_then(|v| v.as_u64())
            .map(|id| id.to_string());
        FrameProjection {
            subscription_id: None,
            seq: SeqField::Unsequenced,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor: None,
            graph_deltas: Vec::new(),
            ack_correlation_id: ack_id,
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(self.encode_intent_correlated(intent)?.map(|(out, _)| out))
    }

    fn encode_intent_correlated(
        &mut self,
        intent: &ActIntent,
    ) -> Result<Option<(OutboundPayload, Option<String>)>, String> {
        match intent {
            ActIntent::Subscribe { subjects, .. } => {
                self.next_req_id += 1;
                let id = self.next_req_id;
                let payload = format!(
                    r#"{{"op":"sub","id":{id},"subjects":{}}}"#,
                    serde_json::to_string(subjects).expect("serialize subjects")
                );
                Ok(Some((
                    OutboundPayload::WsText(payload),
                    Some(id.to_string()),
                )))
            }
            ActIntent::OpenStream { .. }
            | ActIntent::Unsubscribe { .. }
            | ActIntent::RotateDepthSlot { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => Ok(None),
        }
    }
}

fn read_masked_ws_text_frame(
    tls: &mut rustls::StreamOwned<ServerConnection, std::net::TcpStream>,
) -> Result<String, String> {
    let mut hdr = [0u8; 2];
    tls.read_exact(&mut hdr).map_err(|e| e.to_string())?;
    let masked = (hdr[1] & 0x80) != 0;
    let len_byte = hdr[1] & 0x7F;
    let payload_len = match len_byte {
        0..=125 => usize::from(len_byte),
        126 => {
            let mut ext = [0u8; 2];
            tls.read_exact(&mut ext).map_err(|e| e.to_string())?;
            usize::from(u16::from_be_bytes(ext))
        }
        _ => return Err(format!("unsupported ws len byte {len_byte}")),
    };
    let mut mask = [0u8; 4];
    if masked {
        tls.read_exact(&mut mask).map_err(|e| e.to_string())?;
    }
    let mut buf = vec![0u8; payload_len];
    tls.read_exact(&mut buf).map_err(|e| e.to_string())?;
    if masked {
        for (i, b) in buf.iter_mut().enumerate() {
            *b ^= mask[i % 4];
        }
    }
    String::from_utf8(buf).map_err(|e| e.to_string())
}

#[test]
fn sierra_384_restart_recovers_unhanded_open_stream_under_writer_lock() {
    let dir = fresh_temp_dir("sierra-384-crash-open");
    let (server_cfg, trust) = generate_self_signed_tls();
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ws");
    let addr = listener.local_addr().expect("addr");

    let accepted = Arc::new(AtomicU64::new(0));
    let accepted_s = accepted.clone();
    let server = thread::spawn(move || {
        let (tcp, _) = listener.accept().expect("accept replacement open");
        let _ = tcp.set_read_timeout(Some(Duration::from_secs(2)));
        let conn = ServerConnection::new(server_cfg).expect("tls");
        let mut tls = rustls::StreamOwned::new(conn, tcp);
        let mut req_buf = Vec::new();
        let mut tmp = [0u8; 2048];
        while !req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
            let n = tls.read(&mut tmp).expect("read upgrade");
            assert!(n > 0);
            req_buf.extend_from_slice(&tmp[..n]);
        }
        let req_str = String::from_utf8(req_buf).expect("utf8");
        let key = req_str
            .lines()
            .find_map(|line| {
                let (k, v) = line.split_once(':')?;
                if k.eq_ignore_ascii_case("sec-websocket-key") {
                    Some(v.trim().to_owned())
                } else {
                    None
                }
            })
            .expect("ws key");
        let accept = compute_ws_accept(&key);
        let resp = format!(
            "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {accept}\r\n\r\n"
        );
        tls.write_all(resp.as_bytes()).expect("write 101");
        tls.flush().expect("flush 101");
        accepted_s.fetch_add(1, Ordering::SeqCst);
        let mut drain = [0u8; 64];
        let _ = tls.read(&mut drain);
    });

    let mut plan = sample_plan(2_000);
    plan.entries[0].connect_addr = addr.to_string();
    plan.entries[0].endpoint = format!("wss://localhost:{}/ws", addr.port());
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");

    // 1. Write a genuine crashed marked tape prefix ending IMMEDIATELY after the synced
    //    `OpenStream` `capture/act` (no handoff, no `What::Stopped`), then drop `Appender` to
    //    simulate hard process death while releasing the directory lock.
    {
        let clock = fixed_clock(1_200_000);
        let mut appender =
            directory::Appender::open(&dir, 3, 64 * 1024 * 1024).expect("open appender");
        let run1 = tape::record::RunId(appender.next());
        let beginning = appender.beginning(this_run::run().expect("run"));
        for what in beginning {
            appender.append(clock(), &what).expect("append began");
        }
        let plan_stmt = PlanStatement {
            plan_digest,
            plan_bytes: plan_bytes.clone(),
        };
        let plan_seq = appender
            .append(
                clock(),
                &What::Stated {
                    run: run1,
                    channel: CHANNEL_PLAN.to_owned(),
                    bytes: plan_stmt.encode(),
                },
            )
            .expect("append plan");
        let host_stmt = HostReadingStatement {
            volume_path: dir.display().to_string(),
            free_bytes: 10_000_000_000,
            floor_bytes: plan.disk_guard.free_floor_bytes,
            margin_bytes: plan.disk_guard.margin_bytes,
            decision: HostDiskDecision::Continue,
        };
        let host_seq = appender
            .append(
                clock(),
                &What::Stated {
                    run: run1,
                    channel: CHANNEL_HOST.to_owned(),
                    bytes: host_stmt.encode(),
                },
            )
            .expect("append host");

        appender.mark(clock()).expect("mark before open act");
        // Evaluate `PlanPolicy` on the exact marked prefix to emit the genuine `OpenStream` act.
        let sup1 = Supervisor::recover_from_tape(&dir).expect("recover prefix before open act");
        let act_clock = clock();
        let state_ref: &dyn capture::supervisor::StateView = &sup1;
        let mut rec_view = capture::supervisor::RecordingView::new(state_ref);
        let policy1 = PlanPolicy::new(plan.clone());
        let proposed = capture::supervisor::AcquisitionPolicy::decide(
            &policy1,
            &Trigger::Startup,
            Seq(host_seq.0 + 1),
            act_clock,
            &mut rec_view,
        )
        .expect("startup proposes open");
        let _ = plan_seq;
        let act_stmt = ActStatement {
            attempt_id: 1,
            trigger: Trigger::Startup,
            applied_cut: Seq(host_seq.0 + 1),
            clock_at_choice: act_clock,
            plan_digest,
            rows_version: plan.rows_version.clone(),
            authority: proposed.authority,
            trace: rec_view.into_trace(),
            intent: proposed.intent,
        };
        appender
            .append(
                act_clock,
                &What::Stated {
                    run: run1,
                    channel: CHANNEL_ACT.to_owned(),
                    bytes: act_stmt.encode(),
                },
            )
            .expect("append open act");
        appender.mark(clock()).expect("mark crashed prefix");
        // Drop `appender` WITHOUT `close` so the prefix ends right after synced `OpenStream`!
    }

    // 2. Run a normal `run_record_session` on the crashed tape dir: it MUST recover under the
    //    writer lock, clear the dead process's unhanded `OpenStream` local work, issue a
    //    replacement `OpenStream`, connect to our TLS server, and pass `replay_verify`!
    let runtime = RecordRuntime {
        trust,
        clock: Arc::new(this_run::now),
        max_duration: Some(Duration::from_millis(250)),
        disk_probe: Box::new(|path, guard| {
            Ok(HostReadingStatement {
                volume_path: path.display().to_string(),
                free_bytes: 10_000_000_000,
                floor_bytes: guard.free_floor_bytes,
                margin_bytes: guard.margin_bytes,
                decision: HostDiskDecision::Continue,
            })
        }),
        projector_factory: Box::new(|_| Ok(Box::new(JsonTestProjector))),
    };
    let summary =
        run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run 2");
    server.join().expect("server joined");

    assert_eq!(
        accepted.load(Ordering::SeqCst),
        1,
        "restarted runner MUST issue replacement OpenStream after crash-before-handoff"
    );
    assert!(
        summary.acts_issued >= 3,
        "expected crashed act #1 + replacement OpenStream #2 + StopDesk #3, got {}",
        summary.acts_issued
    );

    let report = capture::supervisor::replay_verify_with_policy_factory(&dir, &|p| {
        Box::new(PlanPolicy::new(p.clone()))
    })
    .expect("replay across crashed prefix and restarted run");
    assert!(
        report.mismatches.is_empty(),
        "replay mismatches across crash-before-handoff restart: {:?}",
        report.mismatches
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sierra_384_unacked_subscribe_on_closed_tls_stream_allows_timer_reconnect() {
    let dir = fresh_temp_dir("sierra-384-unacked-sub-reconnect");
    let (server_cfg, trust) = generate_self_signed_tls();
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ws");
    let addr = listener.local_addr().expect("addr");

    let connections = Arc::new(AtomicU64::new(0));
    let connections_s = connections.clone();
    let second_sub_acked = Arc::new(AtomicBool::new(false));
    let second_sub_acked_s = second_sub_acked.clone();

    let server = thread::spawn(move || {
        for conn_idx in 0..2u64 {
            let (tcp, _) = listener.accept().expect("accept ws");
            let _ = tcp.set_read_timeout(Some(Duration::from_secs(3)));
            let conn = ServerConnection::new(server_cfg.clone()).expect("tls");
            let mut tls = rustls::StreamOwned::new(conn, tcp);

            let mut req_buf = Vec::new();
            let mut tmp = [0u8; 2048];
            while !req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("read upgrade");
                assert!(n > 0);
                req_buf.extend_from_slice(&tmp[..n]);
            }
            let req_str = String::from_utf8(req_buf).expect("utf8");
            let key = req_str
                .lines()
                .find_map(|line| {
                    let (k, v) = line.split_once(':')?;
                    if k.eq_ignore_ascii_case("sec-websocket-key") {
                        Some(v.trim().to_owned())
                    } else {
                        None
                    }
                })
                .expect("ws key");
            let accept = compute_ws_accept(&key);
            let resp = format!(
                "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {accept}\r\n\r\n"
            );
            tls.write_all(resp.as_bytes()).expect("write 101");
            tls.flush().expect("flush 101");
            connections_s.fetch_add(1, Ordering::SeqCst);

            // Wait for the client's Subscribe frame.
            let sub_msg = read_masked_ws_text_frame(&mut tls).expect("read client subscribe");
            let parsed: serde_json::Value =
                serde_json::from_str(&sub_msg).expect("parse subscribe json");
            let req_id = parsed
                .get("id")
                .and_then(|v| v.as_u64())
                .expect("subscribe id");

            if conn_idx == 0 {
                // Connection 1: immediately drop the socket WITHOUT sending an ack!
                tls.conn.send_close_notify();
                let _ = tls.flush();
                drop(tls);
            } else {
                // Connection 2 (after Timer reconnect): acknowledge the Subscribe cleanly!
                let ack = format!(r#"{{"ack":{req_id}}}"#);
                tls.write_all(&ws_server_frame(true, 0x1, ack.as_bytes()))
                    .expect("write ack");
                tls.flush().expect("flush ack");
                second_sub_acked_s.store(true, Ordering::SeqCst);
                let mut drain = [0u8; 64];
                let _ = tls.read(&mut drain);
            }
        }
    });

    let mut plan = sample_plan(2_000);
    plan.entries[0].connect_addr = addr.to_string();
    plan.entries[0].endpoint = format!("wss://localhost:{}/ws", addr.port());
    plan.entries[0].feed = Some("test_sub".to_owned());
    plan.entries[0].initial_subjects = vec!["BTC-USD".to_owned()];
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");

    let runtime = RecordRuntime {
        trust,
        clock: Arc::new(this_run::now),
        max_duration: Some(Duration::from_millis(500)),
        disk_probe: Box::new(|path, guard| {
            Ok(HostReadingStatement {
                volume_path: path.display().to_string(),
                free_bytes: 10_000_000_000,
                floor_bytes: guard.free_floor_bytes,
                margin_bytes: guard.margin_bytes,
                decision: HostDiskDecision::Continue,
            })
        }),
        projector_factory: Box::new(|_| Ok(Box::new(CorrelatedSubProjector { next_req_id: 0 }))),
    };

    let _ = run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
    server.join().expect("server joined");

    assert_eq!(
        connections.load(Ordering::SeqCst),
        2,
        "Timer MUST reconnect automatically after socket closed on unacked Subscribe"
    );
    assert!(second_sub_acked.load(Ordering::SeqCst));

    let recovered = Supervisor::recover_from_tape(&dir).expect("recover");
    let open_sub_attempts: Vec<_> = recovered
        .attempts()
        .values()
        .filter(|a| matches!(a.act.intent, ActIntent::Subscribe { .. }))
        .collect();
    assert!(
        open_sub_attempts.len() >= 2,
        "expected both connection 1 unacked Subscribe and connection 2 acked Subscribe, got {}",
        open_sub_attempts.len()
    );
    assert!(
        open_sub_attempts[0].unresolved_external_effect,
        "connection 1 unacked Subscribe MUST preserve unresolved_external_effect = true"
    );
    assert!(
        !open_sub_attempts[0].local_work_active,
        "connection 1 unacked Subscribe MUST release local_work_active when its socket ends"
    );
    assert!(
        !open_sub_attempts[1].unresolved_external_effect,
        "connection 2 Subscribe MUST settle cleanly by origin ack"
    );

    let report = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay reconnect tape");
    assert!(
        report.mismatches.is_empty(),
        "reconnect after unacked Subscribe MUST replay with 0 mismatches (including applied_cut > Ended): {:?}",
        report.mismatches
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sierra_384_timer_launches_allowance_deferred_entry_and_cursor_survives_refusal() {
    // --- Part A: 2-entry plan sharing max_concurrent = 1 -> entry 2 deferred at Startup,
    //     then launched cleanly by Trigger::Timer once entry 1 finishes! ---
    {
        let dir = fresh_temp_dir("sierra-384-timer-deferred-entry");
        let (server_cfg, trust) = generate_self_signed_tls();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind http");
        let addr = listener.local_addr().expect("addr");

        let served = Arc::new(AtomicU64::new(0));
        let served_s = served.clone();
        let server = thread::spawn(move || {
            for _ in 0..2 {
                let (tcp, _) = listener.accept().expect("accept");
                let conn = ServerConnection::new(server_cfg.clone()).expect("tls");
                let mut tls = rustls::StreamOwned::new(conn, tcp);
                let mut req_buf = Vec::new();
                let mut tmp = [0u8; 2048];
                while !req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
                    let n = tls.read(&mut tmp).expect("read");
                    assert!(n > 0);
                    req_buf.extend_from_slice(&tmp[..n]);
                }
                let req_str = String::from_utf8(req_buf).expect("utf8");
                let first = req_str.lines().next().expect("req line");
                let body = if first.contains("/doc1") {
                    r#"{"node":"DEFERRED_DOC_1","next":null}"#
                } else {
                    r#"{"node":"DEFERRED_DOC_2","next":null}"#
                };
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
                tls.write_all(resp.as_bytes()).expect("write");
                tls.flush().expect("flush");
                tls.conn.send_close_notify();
                let _ = tls.flush();
                served_s.fetch_add(1, Ordering::SeqCst);
            }
        });

        let mut plan = sample_plan(2_000);
        plan.allowances = vec![AllowanceSpec {
            key: "shared_slot".to_owned(),
            max_concurrent: 1,
            max_per_window: 10,
            window_ms: 60_000,
        }];
        let make_doc_entry = |id: &str, path: &str| PlanEntry {
            id: id.to_owned(),
            origin: "loopback".to_owned(),
            channel: "loopback/rest:docs".to_owned(),
            form: StreamForm::Document,
            transport: TransportKind::Http1Tls,
            endpoint: format!("https://localhost:{}{path}", addr.port()),
            connect_addr: addr.to_string(),
            server_name: "localhost".to_owned(),
            allowance_key: "shared_slot".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "public".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 5_000,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: None,
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        };
        plan.entries = vec![
            make_doc_entry("doc_1", "/doc1"),
            make_doc_entry("doc_2", "/doc2"),
        ];
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let runtime = RecordRuntime {
            trust,
            clock: Arc::new(this_run::now),
            max_duration: Some(Duration::from_millis(450)),
            disk_probe: Box::new(|path, guard| {
                Ok(HostReadingStatement {
                    volume_path: path.display().to_string(),
                    free_bytes: 10_000_000_000,
                    floor_bytes: guard.free_floor_bytes,
                    margin_bytes: guard.margin_bytes,
                    decision: HostDiskDecision::Continue,
                })
            }),
            projector_factory: Box::new(|_| Ok(Box::new(PagedCatalogProjector))),
        };
        let _ =
            run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
        server.join().expect("server");

        assert_eq!(served.load(Ordering::SeqCst), 2);
        let recovered = Supervisor::recover_from_tape(&dir).expect("recover");
        assert!(recovered.graph().has_node("DEFERRED_DOC_1"));
        assert!(recovered.graph().has_node("DEFERRED_DOC_2"));
        assert!(recovered.started_entries().contains("doc_1"));
        assert!(recovered.started_entries().contains("doc_2"));

        let report = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay deferred");
        assert!(report.mismatches.is_empty(), "{:?}", report.mismatches);
        let _ = std::fs::remove_dir_all(&dir);
    }

    // --- Part B: Cursor survives RefusedLocalCapability, FailedBeforeWire, ConnectFailed, and
    //     resumes at Startup ahead of page 1 after recovery! ---
    {
        let dir = fresh_temp_dir("sierra-384-cursor-survival");
        let mut plan = sample_plan(2_000);
        plan.entries = vec![PlanEntry {
            id: "cat_paged".to_owned(),
            origin: "loopback".to_owned(),
            channel: "loopback/rest:markets".to_owned(),
            form: StreamForm::PagedRead,
            transport: TransportKind::Http1Tls,
            endpoint: "https://localhost:443/page1".to_owned(),
            connect_addr: "127.0.0.1:443".to_owned(),
            server_name: "localhost".to_owned(),
            allowance_key: "test_ws".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "public".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 5_000,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: None,
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        }];
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let clock = fixed_clock(1_300_000);
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            clock.clone(),
        )
        .expect("open");
        let receipt = tape.receipt();
        let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
        sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");
        sup.state_host_reading(
            &receipt,
            HostReadingStatement {
                volume_path: dir.display().to_string(),
                free_bytes: 10_000_000_000,
                floor_bytes: 1_024,
                margin_bytes: 1_024,
                decision: HostDiskDecision::Continue,
            },
            clock(),
        )
        .expect("host");

        let stream = receipt
            .open(
                "loopback",
                "loopback/rest:markets",
                "http1",
                "https://localhost:443/page1",
                clock(),
            )
            .expect("open");
        let sid = stream.name();
        let recv_seq = stream
            .received(
                Frame {
                    kind: 0,
                    bytes: b"{\"next\":\"/page2\"}".to_vec(),
                },
                clock(),
            )
            .expect("recv");
        stream.end(Why::Desk, clock()).expect("end");
        sup.register_opened_stream(sid, "loopback", "loopback/rest:markets");
        sup.register_received_evidence(recv_seq, sid)
            .expect("reg recv");
        sup.state_cursor(
            &receipt,
            "cat_paged",
            recv_seq,
            Some("/page2".to_owned()),
            clock(),
        )
        .expect("state cursor");
        assert_eq!(sup.pending_cursor("cat_paged"), Some("/page2"));

        // 1. RefusedLocalCapability MUST keep pending_cursor intact!
        let refused = sup
            .issue_act(
                &receipt,
                Some("cat_paged"),
                Trigger::Record(recv_seq),
                clock(),
                IssuedAuthority {
                    route: "https://localhost:443/page1".to_owned(),
                    account: "public".to_owned(),
                    operation: "paged_read".to_owned(),
                    max_cash_effect_micros: 500,
                    allowance_key: "test_ws".to_owned(),
                    allowance_cost: 1,
                    read_only_enforced: true,
                },
                Vec::new(),
                ActIntent::PagedRead {
                    entry_id: "cat_paged".to_owned(),
                    target: "https://localhost:443/page1".to_owned(),
                    cursor: Some("/page2".to_owned()),
                },
            )
            .expect("refuse cleanly");
        assert!(matches!(
            refused,
            IssueOutcome::RefusedLocalCapability { .. }
        ));
        assert_eq!(
            sup.pending_cursor("cat_paged"),
            Some("/page2"),
            "RefusedLocalCapability MUST preserve pending_cursor"
        );

        // 2. FailedBeforeWire MUST restore pending_cursor!
        let a_fbw = match sup
            .issue_act(
                &receipt,
                Some("cat_paged"),
                Trigger::Record(recv_seq),
                clock(),
                IssuedAuthority {
                    route: "https://localhost:443/page1".to_owned(),
                    account: "public".to_owned(),
                    operation: "paged_read".to_owned(),
                    max_cash_effect_micros: 0,
                    allowance_key: "test_ws".to_owned(),
                    allowance_cost: 1,
                    read_only_enforced: true,
                },
                Vec::new(),
                ActIntent::PagedRead {
                    entry_id: "cat_paged".to_owned(),
                    target: "https://localhost:443/page1".to_owned(),
                    cursor: Some("/page2".to_owned()),
                },
            )
            .expect("issue fbw")
        {
            IssueOutcome::Issued { attempt_id, .. } => attempt_id,
            IssueOutcome::RefusedLocalCapability { reason, .. } => panic!("refused: {reason}"),
        };
        assert_eq!(sup.pending_cursor("cat_paged"), None);
        sup.record_handoff(
            &receipt,
            a_fbw,
            None,
            HandoffResult::FailedBeforeWire {
                reason: "pre_send_encode_err".to_owned(),
            },
            clock(),
        )
        .expect("record fbw");
        assert_eq!(
            sup.pending_cursor("cat_paged"),
            Some("/page2"),
            "FailedBeforeWire MUST restore pending_cursor"
        );

        // 3. ConnectFailed MUST restore pending_cursor!
        let a_cf = match sup
            .issue_act(
                &receipt,
                Some("cat_paged"),
                Trigger::Record(recv_seq),
                clock(),
                IssuedAuthority {
                    route: "https://localhost:443/page1".to_owned(),
                    account: "public".to_owned(),
                    operation: "paged_read".to_owned(),
                    max_cash_effect_micros: 0,
                    allowance_key: "test_ws".to_owned(),
                    allowance_cost: 1,
                    read_only_enforced: true,
                },
                Vec::new(),
                ActIntent::PagedRead {
                    entry_id: "cat_paged".to_owned(),
                    target: "https://localhost:443/page1".to_owned(),
                    cursor: Some("/page2".to_owned()),
                },
            )
            .expect("issue cf")
        {
            IssueOutcome::Issued { attempt_id, .. } => attempt_id,
            IssueOutcome::RefusedLocalCapability { reason, .. } => panic!("refused: {reason}"),
        };
        sup.record_outcome(
            &receipt,
            a_cf,
            OutcomeKind::ConnectFailed("tcp_refused".to_owned()),
            clock(),
        )
        .expect("record cf");
        assert_eq!(
            sup.pending_cursor("cat_paged"),
            Some("/page2"),
            "ConnectFailed MUST restore pending_cursor"
        );
        tape.close().expect("close");

        // 4. Cold recovery preserves `/page2` AND Startup resumes `/page2` instead of page 1!
        let mut recovered = Supervisor::recover_from_tape(&dir).expect("recover");
        recovered.on_new_run_began();
        assert_eq!(recovered.pending_cursor("cat_paged"), Some("/page2"));
        let policy = PlanPolicy::new(plan);
        let state_ref: &dyn capture::supervisor::StateView = &recovered;
        let mut rv = capture::supervisor::RecordingView::new(state_ref);
        let startup_prop = capture::supervisor::AcquisitionPolicy::decide(
            &policy,
            &Trigger::Startup,
            recovered.applied_cut(),
            clock(),
            &mut rv,
        )
        .expect("startup proposes resumed paged read");
        assert_eq!(
            startup_prop.intent,
            ActIntent::PagedRead {
                entry_id: "cat_paged".to_owned(),
                target: "https://localhost:443/page1".to_owned(),
                cursor: Some("/page2".to_owned()),
            },
            "Startup after recovery MUST resume pending_cursor `/page2` ahead of page 1"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}

#[test]
fn sierra_384_evicted_received_cursor_survives_cold_recovery_and_replay() {
    let dir = fresh_temp_dir("sierra-384-cache-miss-lookup");
    let mut plan = sample_plan(2_000);
    plan.entries = vec![PlanEntry {
        id: "cat_paged".to_owned(),
        origin: "loopback".to_owned(),
        channel: "loopback/rest:markets".to_owned(),
        form: StreamForm::PagedRead,
        transport: TransportKind::Http1Tls,
        endpoint: "https://localhost:443/page1".to_owned(),
        connect_addr: "127.0.0.1:443".to_owned(),
        server_name: "localhost".to_owned(),
        allowance_key: "test_ws".to_owned(),
        authority: EntryAuthority::ReadOnly {
            account: "public".to_owned(),
        },
        root_rule: RootRule::Whole,
        silence_timeout_ms: 5_000,
        refresh_every_secs: None,
        max_subjects_per_connection: None,
        auth: None,
        feed: None,
        initial_subjects: Vec::new(),
        subscription_mode: SubscriptionMode::WholeChannel,
        subprotocol: None,
        request_headers: BTreeMap::new(),
        grammar_params: BTreeMap::new(),
    }];
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
    let clock = fixed_clock(1_400_000);
    let (tape, _) = receipt::open(
        &dir,
        &plan.tape.to_receipt_settings(0),
        this_run::run().expect("run"),
        clock.clone(),
    )
    .expect("open");
    let receipt = tape.receipt();
    let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
    sup.set_tape_dir(&dir);
    sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");
    sup.state_host_reading(
        &receipt,
        HostReadingStatement {
            volume_path: dir.display().to_string(),
            free_bytes: 10_000_000_000,
            floor_bytes: 1_024,
            margin_bytes: 1_024,
            decision: HostDiskDecision::Continue,
        },
        clock(),
    )
    .expect("host");

    // Stream 1 writes genuine `What::Received` at `old_reply_seq` and immediately ends!
    let s1 = receipt
        .open(
            "loopback",
            "loopback/rest:markets",
            "http1",
            "https://localhost:443/page1",
            clock(),
        )
        .expect("open s1");
    let s1_id = s1.name();
    let old_reply_seq = s1
        .received(
            Frame {
                kind: 0,
                bytes: b"{\"next\":\"/page2\"}".to_vec(),
            },
            clock(),
        )
        .expect("recv s1");
    let s1_ended_seq = s1.end(Why::Desk, clock()).expect("end s1");
    sup.register_opened_stream(s1_id, "loopback", "loopback/rest:markets");
    sup.register_received_evidence(old_reply_seq, s1_id)
        .expect("reg old reply");
    sup.mark_stream_ended("cat_paged", Some(s1_id), Some(s1_ended_seq));

    // Stream 2 writes 65,540 intervening `What::Received` frames, completely evicting
    // `old_reply_seq` from the 65,536-entry `BoundedSeqIndex` ring AND `latest_per_stream`!
    let s2 = receipt
        .open(
            "loopback",
            "loopback/ws:other",
            "ws",
            "wss://localhost/other",
            clock(),
        )
        .expect("open s2");
    let s2_id = s2.name();
    for _ in 0..(capture::supervisor::MAX_SEQ_INDEX_WINDOW + 4) {
        let seq = s2
            .received(
                Frame {
                    kind: 0,
                    bytes: b"x".to_vec(),
                },
                clock(),
            )
            .expect("recv s2");
        sup.register_received_evidence(seq, s2_id).expect("reg s2");
    }
    s2.end(Why::Desk, clock()).expect("end s2");

    // Sync the tape so the segment containing `old_reply_seq` is marked & readable on disk, then
    // cite `old_reply_seq` in `capture/graph_delta` AND `capture/cursor` AFTER cache eviction!
    receipt.sync().expect("sync before cold lookup");
    assert!(
        sup.known_received_len() <= capture::supervisor::MAX_SEQ_INDEX_WINDOW + 4,
        "live known_received_len must stay bounded"
    );

    sup.state_graph_deltas(
        &receipt,
        "cat_paged",
        old_reply_seq,
        &[GraphDelta::insert_node("EVICTED_REF_NODE")],
        clock(),
    )
    .expect("live graph_delta MUST resolve evicted source_seq via tape lookup");
    let cursor_seq = sup
        .state_cursor(
            &receipt,
            "cat_paged",
            old_reply_seq,
            Some("/page2".to_owned()),
            clock(),
        )
        .expect("live cursor MUST resolve evicted source_seq via tape lookup");

    // Issue the required continuation act so `replay_verify` has 0 mismatches!
    let policy = PlanPolicy::new(plan.clone());
    let _ = sup
        .evaluate_and_issue(&receipt, &policy, Trigger::Record(cursor_seq), clock())
        .expect("issue cursor continuation")
        .expect("continuation proposed");
    let _ = sup
        .evaluate_and_issue(&receipt, &policy, Trigger::Shutdown, clock())
        .expect("shutdown")
        .expect("stop");
    tape.close().expect("close");

    // Cold recovery MUST succeed across the 65,540-frame eviction gap while keeping RAM bounded!
    let recovered = Supervisor::recover_from_tape(&dir).expect("cold recovery across eviction gap");
    assert!(recovered.graph().has_node("EVICTED_REF_NODE"));
    assert!(
        recovered.known_received_len() <= capture::supervisor::MAX_SEQ_INDEX_WINDOW + 4,
        "recovered known_received_len grew unbounded: {}",
        recovered.known_received_len()
    );

    let report = replay_verify(&dir, &policy).expect("replay across eviction gap");
    assert!(
        report.mismatches.is_empty(),
        "replay across eviction gap mismatches: {:?}",
        report.mismatches
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sierra_384_replay_rejects_pre_ended_cut_and_rejects_send_preceding_act() {
    // --- Part A: Reconnect act claiming applied_cut == ended_seq (excluding What::Ended) while
    //     reading `entry_connected == false` MUST be rejected with StaleAppliedCut! ---
    {
        let dir = fresh_temp_dir("sierra-384-pre-ended-cut");
        let plan = sample_plan(2_000);
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let clock = fixed_clock(1_500_000);
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            clock.clone(),
        )
        .expect("open");
        let receipt = tape.receipt();
        let policy = PlanPolicy::new(plan.clone());
        let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
        sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");
        sup.state_host_reading(
            &receipt,
            HostReadingStatement {
                volume_path: dir.display().to_string(),
                free_bytes: 10_000_000_000,
                floor_bytes: 1_024,
                margin_bytes: 1_024,
                decision: HostDiskDecision::Continue,
            },
            clock(),
        )
        .expect("host");

        let open_id = match sup
            .evaluate_and_issue(&receipt, &policy, Trigger::Startup, clock())
            .expect("startup")
            .expect("open")
        {
            IssueOutcome::Issued { attempt_id, .. } => attempt_id,
            IssueOutcome::RefusedLocalCapability { reason, .. } => panic!("refused: {reason}"),
        };
        let stream = receipt
            .open(
                "loopback",
                "loopback/ws:test",
                "ws",
                "wss://localhost/ws",
                clock(),
            )
            .expect("open stream");
        let sid = stream.name();
        sup.register_opened_stream(sid, "loopback", "loopback/ws:test");
        sup.record_handoff(
            &receipt,
            open_id,
            Some(sid),
            HandoffResult::AcceptedByTransport { sent_seq: sid.0 },
            clock(),
        )
        .expect("handoff");

        // End the stream at `ended_seq` (the cut including `What::Ended` is `ended_seq + 1`),
        // then fabricate a reconnect act that claims stale `applied_cut = ended_seq`!
        let ended_seq = stream.end(Why::Desk, clock()).expect("end stream");
        sup.mark_stream_ended("stream_a", Some(sid), Some(ended_seq));
        let t_clock = clock();
        let trigger = Trigger::Timer {
            deadline_mono_ns: t_clock.monotonic_ns,
        };
        let state_ref: &dyn capture::supervisor::StateView = &sup;
        let mut rv = capture::supervisor::RecordingView::new(state_ref);
        let proposed = capture::supervisor::AcquisitionPolicy::decide(
            &policy, &trigger, ended_seq, t_clock, &mut rv,
        )
        .expect("reconnect proposed");
        let stale_act = ActStatement {
            attempt_id: 2,
            trigger,
            applied_cut: ended_seq, // BUGGY: excludes `What::Ended` at `ended_seq`!
            clock_at_choice: t_clock,
            plan_digest,
            rows_version: plan.rows_version.clone(),
            authority: proposed.authority,
            trace: rv.into_trace(),
            intent: proposed.intent,
        };
        receipt
            .state(CHANNEL_ACT, stale_act.encode(), t_clock)
            .expect("write stale reconnect act");
        tape.close().expect("close");

        let report = replay_verify(&dir, &policy).expect("replay");
        assert!(
            report.mismatches.iter().any(|m| matches!(
                m,
                ReplayMismatch::StaleAppliedCut {
                    attempt_id: 2,
                    applied_cut,
                    minimum_cut,
                    ..
                } if *applied_cut == ended_seq && *minimum_cut == Seq(ended_seq.0 + 1)
            )),
            "replay MUST reject reconnect act claiming applied_cut == ended_seq with StaleAppliedCut, got {:?}",
            report.mismatches
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    // --- Part B: A witnessed `What::Sent` PRECEDING the Subscribe `capture/act` MUST NOT
    //     discharge the Subscribe attempt either live or on cold recovery! ---
    {
        let dir = fresh_temp_dir("sierra-384-send-before-act");
        let plan = sample_plan(2_000);
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let clock = fixed_clock(1_600_000);
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            clock.clone(),
        )
        .expect("open");
        let receipt = tape.receipt();
        let mut sup = Supervisor::new(plan, plan_digest).expect("sup");
        sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

        let stream = receipt
            .open(
                "loopback",
                "loopback/ws:test",
                "ws",
                "wss://localhost/ws",
                clock(),
            )
            .expect("open stream");
        let sid = stream.name();
        // Earlier send BEFORE the Subscribe act exists!
        let earlier_send_seq = stream
            .sent(
                Frame {
                    kind: 0,
                    bytes: b"{\"op\":\"earlier\"}".to_vec(),
                },
                clock(),
            )
            .expect("earlier send");
        sup.register_opened_stream(sid, "loopback", "loopback/ws:test");
        sup.register_sent_evidence(earlier_send_seq, sid)
            .expect("reg earlier send");

        // Now issue a later Subscribe act (`act_seq > earlier_send_seq`).
        let sub_id = match sup
            .issue_act(
                &receipt,
                Some("stream_a"),
                Trigger::Record(earlier_send_seq),
                clock(),
                IssuedAuthority {
                    route: "wss://localhost/ws".to_owned(),
                    account: "DUR416015".to_owned(),
                    operation: "subscribe".to_owned(),
                    max_cash_effect_micros: 0,
                    allowance_key: "test_ws".to_owned(),
                    allowance_cost: 1,
                    read_only_enforced: true,
                },
                Vec::new(),
                ActIntent::Subscribe {
                    entry_id: "stream_a".to_owned(),
                    subjects: vec!["LATER_SUB".to_owned()],
                },
            )
            .expect("issue sub")
        {
            IssueOutcome::Issued { attempt_id, .. } => attempt_id,
            IssueOutcome::RefusedLocalCapability { reason, .. } => panic!("refused: {reason}"),
        };

        // Handoff falsely cites `earlier_send_seq < act_seq`, followed by a later ack frame.
        sup.record_handoff(
            &receipt,
            sub_id,
            Some(sid),
            HandoffResult::AcceptedByTransport {
                sent_seq: earlier_send_seq,
            },
            clock(),
        )
        .expect("handoff citing earlier send");
        let ack_seq = stream
            .received(
                Frame {
                    kind: 0,
                    bytes: b"{\"ack\":1}".to_vec(),
                },
                clock(),
            )
            .expect("ack");
        sup.register_received_evidence(ack_seq, sid)
            .expect("reg ack");

        // Live `record_outcome` MUST reject `sent_seq <= act_seq`!
        let live_err = sup
            .record_outcome(
                &receipt,
                sub_id,
                OutcomeKind::SettledByOrigin { ack_seq },
                clock(),
            )
            .expect_err("live discharge MUST reject sent_seq <= act_seq");
        assert!(matches!(
            live_err,
            SupervisorError::InvalidEvidenceProvenance { .. }
        ));
        assert!(
            !sup.active_scope("stream_a").contains("LATER_SUB"),
            "rejected discharge MUST NOT mark LATER_SUB active"
        );

        // Even if written raw onto tape, cold recovery MUST reject it too!
        let bad_outcome = OutcomeStatement {
            attempt_id: sub_id,
            outcome: OutcomeKind::SettledByOrigin { ack_seq },
        };
        receipt
            .state(CHANNEL_OUTCOME, bad_outcome.encode(), clock())
            .expect("raw bad outcome");
        stream.end(Why::Desk, clock()).expect("end");
        tape.close().expect("close");

        let cold_err = Supervisor::recover_from_tape(&dir)
            .expect_err("cold recovery MUST reject sent_seq <= act_seq");
        assert!(matches!(
            cold_err,
            SupervisorError::InvalidEvidenceProvenance { .. }
        ));
        let _ = std::fs::remove_dir_all(&dir);
    }
}

#[test]
fn wave2_live_feed_fanout_keepalive_refresh_and_checkpoint_tamper() {
    // Part A: `CaptureEngine::start(..., extra_feeds = 1)` streams exact record-for-record live
    // `Feed` parity with cold `directory::Reader`, reuses ONE warm TLS socket in `KeepAlivePool`
    // across multi-page `PagedRead` + `refresh_every_secs: Some(1)`, reaps finished workers, and
    // verifies cleanly under `replay_verify` with ZERO mismatches!
    {
        let dir = fresh_temp_dir("wave2-live-feed-keepalive-refresh");
        let (server_cfg, trust) = generate_self_signed_tls();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind keepalive server");
        let addr = listener.local_addr().expect("server addr");
        let connections_accepted = Arc::new(AtomicU64::new(0));
        let requests_served = Arc::new(AtomicU64::new(0));
        let stop_server = Arc::new(AtomicBool::new(false));
        let conns_s = connections_accepted.clone();
        let reqs_s = requests_served.clone();
        let stop_s = stop_server.clone();

        let server = thread::spawn(move || {
            let _ = listener.set_nonblocking(true);
            while !stop_s.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((tcp, _)) => {
                        conns_s.fetch_add(1, Ordering::SeqCst);
                        let _ = tcp.set_nonblocking(false);
                        let _ = tcp.set_read_timeout(Some(Duration::from_millis(200)));
                        let conn = ServerConnection::new(server_cfg.clone()).expect("tls");
                        let mut tls = rustls::StreamOwned::new(conn, tcp);
                        let mut buf = Vec::new();
                        let mut tmp = [0u8; 4096];
                        while !stop_s.load(Ordering::SeqCst) {
                            match tls.read(&mut tmp) {
                                Ok(0) => break,
                                Ok(n) => {
                                    buf.extend_from_slice(&tmp[..n]);
                                    while let Some(end) =
                                        buf.windows(4).position(|w| w == b"\r\n\r\n")
                                    {
                                        let req_bytes: Vec<u8> = buf.drain(..end + 4).collect();
                                        let req_str =
                                            String::from_utf8_lossy(&req_bytes).into_owned();
                                        let first_line =
                                            req_str.lines().next().expect("http request line");
                                        let target = first_line
                                            .split_whitespace()
                                            .nth(1)
                                            .expect("http request target");
                                        let body = if target.contains("page1") {
                                            r#"{"items":["ITEM_1"],"next":"/page2"}"#
                                        } else {
                                            r#"{"items":["ITEM_2"],"next":null}"#
                                        };
                                        let resp = format!(
                                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{}",
                                            body.len(),
                                            body
                                        );
                                        if tls.write_all(resp.as_bytes()).is_err() {
                                            break;
                                        }
                                        let _ = tls.flush();
                                        reqs_s.fetch_add(1, Ordering::SeqCst);
                                    }
                                }
                                Err(err)
                                    if matches!(
                                        err.kind(),
                                        std::io::ErrorKind::WouldBlock
                                            | std::io::ErrorKind::TimedOut
                                    ) =>
                                {
                                    continue;
                                }
                                Err(_) => break,
                            }
                        }
                    }
                    Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        struct SimplePageProjector;
        impl FrameProjector for SimplePageProjector {
            fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
                let mut deltas = Vec::new();
                let mut next_cursor = None;
                if let Ok(v) = serde_json::from_slice::<serde_json::Value>(bytes) {
                    if let Some(items) = v.get("items").and_then(|x| x.as_array()) {
                        for it in items {
                            if let Some(s) = it.as_str() {
                                deltas.push(GraphDelta::insert_node(s));
                            }
                        }
                    }
                    if let Some(next) = v.get("next").and_then(|x| x.as_str()) {
                        next_cursor = Some(next.to_owned());
                    }
                }
                FrameProjection {
                    subscription_id: None,
                    seq: SeqField::Unsequenced,
                    subject_key: None,
                    used_field_dependencies: Vec::new(),
                    next_cursor,
                    graph_deltas: deltas,
                    ack_correlation_id: None,
                }
            }

            fn encode_intent(
                &mut self,
                _intent: &ActIntent,
            ) -> Result<Option<OutboundPayload>, String> {
                Ok(None)
            }
        }

        let mut plan = sample_plan(2_000);
        plan.entries = vec![PlanEntry {
            id: "keepalive_paged".to_owned(),
            origin: "loopback".to_owned(),
            channel: "loopback/rest:keepalive".to_owned(),
            form: StreamForm::PagedRead,
            transport: TransportKind::Http1Tls,
            endpoint: format!("https://localhost:{}/page1", addr.port()),
            connect_addr: addr.to_string(),
            server_name: "localhost".to_owned(),
            allowance_key: "test_ws".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "public".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 5_000,
            refresh_every_secs: Some(1),
            max_subjects_per_connection: None,
            auth: None,
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        }];
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let runtime = RecordRuntime {
            trust,
            clock: Arc::new(this_run::now),
            max_duration: None,
            disk_probe: Box::new(|path, guard| {
                Ok(HostReadingStatement {
                    volume_path: path.display().to_string(),
                    free_bytes: 10_000_000_000,
                    floor_bytes: guard.free_floor_bytes,
                    margin_bytes: guard.margin_bytes,
                    decision: HostDiskDecision::Continue,
                })
            }),
            projector_factory: Box::new(|_| Ok(Box::new(SimplePageProjector))),
        };

        let (handle, mut feeds) = CaptureEngine::start(
            plan.clone(),
            plan_bytes,
            plan_digest,
            dir.clone(),
            runtime,
            1,
        )
        .expect("start capture engine with live feed");
        assert_eq!(feeds.len(), 1);
        let feed = feeds.remove(0);
        let feed_reader = thread::spawn(move || feed.collect::<Vec<_>>());

        // Wait up to 4s for initial 2 pages + at least 1 `refresh_every_secs: Some(1)` re-poll
        // (>= 3 HTTP requests total) before requesting orderly shutdown.
        let deadline = Instant::now() + Duration::from_secs(4);
        while requests_served.load(Ordering::SeqCst) < 3 && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(25));
        }
        handle.request_stop("test_live_feed_done");
        let summary = handle.join().expect("join capture handle");
        stop_server.store(true, Ordering::SeqCst);
        server.join().expect("join keepalive server");

        let live_records = feed_reader.join().expect("join live feed consumer");
        assert!(!summary.tape_shut_seen);
        assert_eq!(summary.stop_reason, "test_live_feed_done");
        let total_reqs = requests_served.load(Ordering::SeqCst);
        let total_conns = connections_accepted.load(Ordering::SeqCst);
        assert!(
            total_reqs >= 3,
            "expected >= 3 requests (page1 + page2 + refresh_every_secs=1), got {total_reqs}"
        );
        assert_eq!(
            total_conns, 1,
            "KeepAlivePool MUST reuse 1 warm TLS connection across paged sweeps & refresh, got {total_conns}"
        );

        // Live Feed MUST match cold `directory::Reader::open` record-for-record!
        let mut cold_records = Vec::new();
        let mut reader = directory::Reader::open(&dir);
        loop {
            match reader.next_item().expect("read cold tape") {
                Next::Record(r) => cold_records.push(r),
                Next::Marked { .. } => {}
                Next::End(_) => break,
            }
        }
        assert_eq!(
            live_records.len(),
            cold_records.len(),
            "live Feed record count must equal cold tape record count"
        );
        for (live, cold) in live_records.iter().zip(cold_records.iter()) {
            assert_eq!(live.seq, cold.seq);
            assert_eq!(live.at, cold.at);
            assert_eq!(live.what, cold.what);
        }

        // Deterministic replay verification across initial paged sweep + periodic refresh!
        let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay live feed tape");
        assert!(
            replay.mismatches.is_empty(),
            "live feed + refresh replay mismatches: {:?}",
            replay.mismatches
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    // Part B: Outer-checkpoint-verified cold cache-miss lookup rejects tampered checkpoint digest!
    {
        let dir = fresh_temp_dir("wave2-checkpoint-tamper");
        let plan = sample_plan(2_000);
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let clock = fixed_clock(1_600_000);
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            clock.clone(),
        )
        .expect("open");
        let receipt = tape.receipt();
        let mut sup = Supervisor::new(plan, plan_digest).expect("sup");
        sup.set_tape_dir(&dir);
        sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");
        let s1 = receipt
            .open(
                "loopback",
                "loopback/ws:test",
                "ws",
                "wss://localhost/ws",
                clock(),
            )
            .expect("open s1");
        let s1_id = s1.name();
        let old_seq = s1
            .received(
                Frame {
                    kind: 0,
                    bytes: b"hello".to_vec(),
                },
                clock(),
            )
            .expect("recv");
        s1.end(Why::Desk, clock()).expect("end");
        sup.register_opened_stream(s1_id, "loopback", "loopback/ws:test");
        sup.advance_applied_cut(Seq(old_seq.0 + 10));
        let closed_cut = tape.close().expect("close tape");

        // Re-open with a fresh supervisor that has NO in-memory cache entry for `old_seq` (forcing
        // cold tape lookup) and inject a mismatched outer checkpoint digest at `closed_cut.next`!
        let (tape2, _) = receipt::open(
            &dir,
            &Settings {
                level: 3,
                segment_bytes: 16 * 1024 * 1024,
                mark_every: Duration::from_millis(2_000),
                hold_bytes: 16 * 1024 * 1024,
                feeds: 0,
            },
            this_run::run().expect("run2"),
            clock.clone(),
        )
        .expect("reopen");
        let receipt2 = tape2.receipt();
        sup.record_verified_cut(Cut {
            next: closed_cut.next,
            digest: Digest::of(b"tampered-outer-checkpoint-digest"),
        });
        let err = sup
            .state_cursor(
                &receipt2,
                "stream_a",
                old_seq,
                Some("/next".to_owned()),
                clock(),
            )
            .expect_err("tampered outer checkpoint digest MUST reject cold cache-miss lookup");
        assert!(
            matches!(
                err,
                SupervisorError::InvalidEvidenceProvenance { ref detail, .. }
                if detail.contains("checkpoint digest mismatch")
            ),
            "expected checkpoint digest mismatch error, got {err:?}"
        );
        let _ = tape2.close();
        let _ = std::fs::remove_dir_all(&dir);
    }
}

// =================================================================================================
// 29. Meta-philosophy proofs: Bug #2 per-entry warm-pool timeout, origin-free SubscriptionMode,
//     and linear SyncedActWitness signing strictly at pre-write `gate_at`
// =================================================================================================

#[test]
fn meta_philosophy_warm_pool_entry_timeout_subscription_mode_and_gate_at_signing() {
    // Part A — Bug #2 proof: warm KeepAlivePool socket honors per-entry `silence_timeout_ms`
    // (80ms) on page 2 instead of hanging on a hardcoded 30s pool timeout!
    {
        let dir = fresh_temp_dir("warm-pool-timeout");
        let (server_cfg, trust) = generate_self_signed_tls();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind http timeout srv");
        let addr = listener.local_addr().expect("srv addr");
        let conns = Arc::new(AtomicU64::new(0));
        let conns_s = conns.clone();

        let srv = thread::spawn(move || {
            let (tcp, _) = listener.accept().expect("accept client");
            conns_s.fetch_add(1, Ordering::SeqCst);
            let _ = tcp.set_read_timeout(Some(Duration::from_secs(3)));
            let mut tls =
                rustls::StreamOwned::new(ServerConnection::new(server_cfg).expect("tls srv"), tcp);
            // Request 1: immediate 200 OK pointing to /stall.
            let mut req1 = [0u8; 2048];
            let _ = tls.read(&mut req1);
            let b1 = b"PAGE1";
            let r1 = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n",
                b1.len()
            );
            tls.write_all(r1.as_bytes()).expect("hdr1");
            tls.write_all(b1).expect("b1");
            tls.flush().expect("flush1");

            // Request 2 on the SAME warm TLS socket: read request then stall 400ms (> 80ms entry timeout).
            let mut req2 = [0u8; 2048];
            if let Ok(n2) = tls.read(&mut req2) {
                if n2 > 0 {
                    thread::sleep(Duration::from_millis(400));
                    let _ = tls.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nLATE");
                    let _ = tls.flush();
                }
            }
        });

        struct OneNextCursorProjector;
        impl FrameProjector for OneNextCursorProjector {
            fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
                let next_cursor = if bytes == b"PAGE1" {
                    Some("/stall".to_owned())
                } else {
                    None
                };
                FrameProjection {
                    subscription_id: None,
                    seq: SeqField::Unsequenced,
                    subject_key: None,
                    used_field_dependencies: Vec::new(),
                    next_cursor,
                    graph_deltas: Vec::new(),
                    ack_correlation_id: None,
                }
            }

            fn encode_intent(
                &mut self,
                _intent: &ActIntent,
            ) -> Result<Option<OutboundPayload>, String> {
                Ok(None)
            }
        }

        let mut plan = sample_plan(2_000);
        plan.entries = vec![PlanEntry {
            id: "fast_timeout_paged".to_owned(),
            origin: "loopback".to_owned(),
            channel: "loopback/rest:timeout".to_owned(),
            form: StreamForm::PagedRead,
            transport: TransportKind::Http1Tls,
            endpoint: format!("https://localhost:{}/page1", addr.port()),
            connect_addr: addr.to_string(),
            server_name: "localhost".to_owned(),
            allowance_key: "test_ws".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "public".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 80,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: None,
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        }];
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let runtime = RecordRuntime {
            trust,
            clock: Arc::new(this_run::now),
            max_duration: Some(Duration::from_millis(260)),
            disk_probe: Box::new(|path, guard| {
                Ok(HostReadingStatement {
                    volume_path: path.display().to_string(),
                    free_bytes: 10_000_000_000,
                    floor_bytes: guard.free_floor_bytes,
                    margin_bytes: guard.margin_bytes,
                    decision: HostDiskDecision::Continue,
                })
            }),
            projector_factory: Box::new(|_| Ok(Box::new(OneNextCursorProjector))),
        };
        let started = Instant::now();
        let summary =
            run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
        let elapsed = started.elapsed();
        srv.join().expect("join srv");

        assert!(!summary.tape_shut_seen);
        assert!(
            elapsed < Duration::from_secs(2),
            "per-entry 80ms silence timeout MUST fire promptly (not hang 30s), took {elapsed:?}"
        );
        assert_eq!(
            conns.load(Ordering::SeqCst),
            1,
            "page 2 must reuse the single warm pooled TLS socket"
        );
        let recovered = Supervisor::recover_from_tape(&dir).expect("recover");
        let mut settled_count = 0usize;
        let mut indeterminate_count = 0usize;
        for att in recovered.attempts().values() {
            if matches!(
                att.outcome.as_ref().map(|o| &o.outcome),
                Some(OutcomeKind::SettledByOrigin { .. })
            ) {
                settled_count += 1;
            }
            if matches!(
                att.handoff.as_ref().map(|h| &h.result),
                Some(HandoffResult::IndeterminateTransport { .. })
            ) {
                indeterminate_count += 1;
            }
        }
        assert_eq!(settled_count, 1, "page 1 must settle cleanly");
        assert!(
            indeterminate_count >= 1,
            "page 2 stalling past 80ms on warm socket must emit IndeterminateTransport"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    // Part B — Origin-free SubscriptionMode::SubjectScoped: a brand-new feed name outside any
    // venue table waits for subjects solely via `entry.subscription_mode`.
    {
        let dir = fresh_temp_dir("subject-scoped-mode");
        let mut plan = sample_plan(2_000);
        plan.entries[0].feed = Some("unseen_future_venue_depth_stream".to_owned());
        plan.entries[0].subscription_mode = SubscriptionMode::SubjectScoped;
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let clock = fixed_clock(5_000_000);
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            clock.clone(),
        )
        .expect("open");
        let receipt = tape.receipt();
        let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
        sup.state_plan(&receipt, plan_bytes, clock()).expect("plan");

        // Open and connect the stream.
        let policy = PlanPolicy::new(plan);
        let open_out = sup
            .evaluate_and_issue(&receipt, &policy, Trigger::Startup, clock())
            .expect("startup")
            .expect("open issued");
        let IssueOutcome::Issued { attempt_id, .. } = open_out else {
            panic!("expected open issued");
        };
        let sid = StreamId(Seq(9));
        sup.register_opened_stream(sid, "loopback", "loopback/ws:test");
        let h_seq = sup
            .record_handoff(
                &receipt,
                attempt_id,
                Some(sid),
                HandoffResult::AcceptedByTransport { sent_seq: sid.0 },
                clock(),
            )
            .expect("handoff");

        assert!(
            !sup.has_pending_subscription(),
            "SubjectScoped entry with empty subjects must not report pending subscription"
        );
        let before_scope = {
            let state_ref: &dyn StateView = &sup;
            let mut rec = RecordingView::new(state_ref);
            policy.decide(
                &Trigger::Record(h_seq),
                sup.applied_cut(),
                clock(),
                &mut rec,
            )
        };
        assert!(
            before_scope.is_none(),
            "SubjectScoped entry with empty subjects must NOT emit Subscribe"
        );

        // Once desired_scope arrives, both `has_pending_subscription` and `PlanPolicy` subscribe!
        sup.set_desired_scope(
            "stream_a",
            ["INST-1".to_owned()].into_iter().collect::<BTreeSet<_>>(),
        );
        assert!(sup.has_pending_subscription());
        let after_scope = {
            let state_ref: &dyn StateView = &sup;
            let mut rec = RecordingView::new(state_ref);
            policy.decide(
                &Trigger::Record(h_seq),
                sup.applied_cut(),
                clock(),
                &mut rec,
            )
        };
        assert!(
            matches!(
                after_scope.map(|p| p.intent),
                Some(ActIntent::Subscribe { subjects, .. }) if subjects == vec!["INST-1".to_owned()]
            ),
            "SubjectScoped entry must subscribe once desired_scope is populated"
        );
        let _ = tape.close();
        let _ = std::fs::remove_dir_all(&dir);
    }

    // Part C — Linear SyncedActWitness + pre-write `gate_at` signing via `run_http1_read_pooled`:
    // verifies the actual HTTP header timestamp on the wire matches the injected `gate_at` clock!
    {
        let dir = fresh_temp_dir("gate-at-http-signing");
        let (server_cfg, trust) = generate_self_signed_tls();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind http sign srv");
        let addr = listener.local_addr().expect("addr");
        let seen_ts = Arc::new(std::sync::Mutex::new(String::new()));
        let seen_ts_s = seen_ts.clone();

        let srv = thread::spawn(move || {
            let (tcp, _) = listener.accept().expect("accept");
            let mut tls =
                rustls::StreamOwned::new(ServerConnection::new(server_cfg).expect("tls srv"), tcp);
            let mut buf = [0u8; 4096];
            let n = tls.read(&mut buf).expect("read req");
            let req_text = String::from_utf8_lossy(&buf[..n]);
            for line in req_text.lines() {
                if let Some(v) = line.strip_prefix("X-Test-Ts:") {
                    *seen_ts_s.lock().expect("lock") = v.trim().to_owned();
                }
            }
            tls.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nOK")
                .expect("write resp");
            tls.flush().expect("flush");
        });

        let rng = SystemRandom::new();
        let pkcs8 = Ed25519KeyPair::generate_pkcs8(&rng).expect("ed25519");
        let pem = format!(
            "-----BEGIN PRIVATE KEY-----\n{}\n-----END PRIVATE KEY-----\n",
            STANDARD.encode(pkcs8.as_ref())
        );
        std::env::set_var("SEMARB_TEST_TMP_KEY_ID", "test-key-id");
        std::env::set_var("SEMARB_TEST_TMP_SECRET", &pem);

        let mut plan = sample_plan(2_000);
        plan.entries = vec![PlanEntry {
            id: "signed_http_entry".to_owned(),
            origin: "loopback".to_owned(),
            channel: "loopback/rest:signed".to_owned(),
            form: StreamForm::Document,
            transport: TransportKind::Http1Tls,
            endpoint: format!("https://localhost:{}/signed-path", addr.port()),
            connect_addr: addr.to_string(),
            server_name: "localhost".to_owned(),
            allowance_key: "test_ws".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "public".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 2_000,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: Some(AuthSpec::TimestampMethodPath {
                key_id_env: "SEMARB_TEST_TMP_KEY_ID".to_owned(),
                secret_env: "SEMARB_TEST_TMP_SECRET".to_owned(),
                secret_path_env: None,
                key_header: "X-Test-Key".to_owned(),
                timestamp_header: "X-Test-Ts".to_owned(),
                signature_header: "X-Test-Sig".to_owned(),
            }),
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        }];
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        // Deterministic wall clock fixed at `1_810_000_000_123` ms (`1_810_000_000_123_000_000` ns).
        let mono = Arc::new(AtomicU64::new(100));
        let det_clock: Clock = Arc::new(move || {
            let m = mono.fetch_add(10, Ordering::SeqCst);
            Stamp {
                wall_ns: 1_810_000_000_123_000_000,
                monotonic_ns: m,
            }
        });
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            det_clock.clone(),
        )
        .expect("open");
        let receipt = tape.receipt();
        let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
        sup.state_plan(&receipt, plan_bytes, det_clock())
            .expect("plan");
        let policy = PlanPolicy::new(plan.clone());
        let IssueOutcome::Issued { witness, .. } = sup
            .evaluate_and_issue(&receipt, &policy, Trigger::Startup, det_clock())
            .expect("issue")
            .expect("some")
        else {
            panic!("expected Issued with linear SyncedActWitness");
        };
        assert!(witness.synced_cut().is_some());
        let pool = wire::http1::KeepAlivePool::new(
            trust,
            Duration::from_secs(5),
            None,
            Duration::from_secs(60),
            2,
        );
        let ok = run_http1_read_pooled(
            &pool,
            &plan.entries[0],
            witness,
            &format!("localhost:{}", addr.port()),
            "/signed-path",
            1024 * 1024,
            &receipt,
            det_clock,
        )
        .expect("signed pooled http read");
        assert_eq!(ok.response.body, b"OK");
        srv.join().expect("join sign srv");
        assert_eq!(
            seen_ts.lock().expect("lock").as_str(),
            "1810000000123",
            "HTTP auth header timestamp MUST derive from exact pre-write gate_at Stamp"
        );
        std::env::remove_var("SEMARB_TEST_TMP_KEY_ID");
        std::env::remove_var("SEMARB_TEST_TMP_SECRET");
        let _ = tape.close();
        let _ = std::fs::remove_dir_all(&dir);
    }

    // 29d. Declarative `grammar_params.headers` (`User-Agent`, `Accept`) reach the wire cleanly
    //      through `sign_headers_for_entry` -> `WitnessedHttpRequest`, and malformed headers fail preflight.
    {
        let dir = fresh_temp_dir("declarative-headers-wire");
        let (server_cfg, trust) = generate_self_signed_tls();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind hdr srv");
        let addr = listener.local_addr().expect("addr");
        let seen_req = Arc::new(std::sync::Mutex::new(String::new()));
        let seen_req_srv = seen_req.clone();
        let srv = thread::spawn(move || {
            let (tcp, _) = listener.accept().expect("accept");
            let conn = ServerConnection::new(server_cfg).expect("tls");
            let mut tls = rustls::StreamOwned::new(conn, tcp);
            let mut buf = Vec::new();
            let mut tmp = [0u8; 2048];
            while !buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("read");
                assert!(n > 0);
                buf.extend_from_slice(&tmp[..n]);
            }
            *seen_req_srv.lock().expect("lock") = String::from_utf8(buf).expect("utf8");
            tls.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nOK")
                .expect("write");
            tls.flush().expect("flush");
        });

        let mut plan = sample_plan(2_000);
        plan.entries = vec![PlanEntry {
            id: "primary_source_headers".to_owned(),
            origin: "nws".to_owned(),
            channel: "nws/api/stations/{station_id}/observations/latest".to_owned(),
            form: StreamForm::Document,
            transport: TransportKind::Http1Tls,
            endpoint: format!("https://localhost:{}/stations/KNYC", addr.port()),
            connect_addr: addr.to_string(),
            server_name: "localhost".to_owned(),
            allowance_key: "test_ws".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "public".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 2_000,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: None,
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::from([
                (
                    "User-Agent".to_owned(),
                    "SemArb-Research/1.0 (contact@semarb.local)".to_owned(),
                ),
                ("Accept".to_owned(), "application/geo+json".to_owned()),
            ]),
            grammar_params: BTreeMap::new(),
        }];
        assert!(plan.validate().is_ok());
        assert!(capture::grammars::validate_plan_in(catalog(), &plan).is_ok());

        // Malformed headers (CR/LF injection) AND credential-bearing plain headers (`Authorization`,
        // `Cookie`, `X-Api-Key`) MUST be refused directly inside `CapturePlan::validate()`.
        let mut bad_crlf = plan.clone();
        bad_crlf.entries[0]
            .request_headers
            .insert("User-Agent".to_owned(), "bad\r\nInjected: 1".to_owned());
        assert!(bad_crlf.validate().is_err());

        for forbidden in ["Authorization", "Cookie", "X-Api-Key"] {
            let mut bad_secret = plan.clone();
            bad_secret.entries[0]
                .request_headers
                .insert(forbidden.to_owned(), "secret-should-fail".to_owned());
            assert!(
                bad_secret.validate().is_err(),
                "plain request_headers MUST refuse credential header {forbidden}"
            );
        }

        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let (tape, _) = receipt::open(
            &dir,
            &plan.tape.to_receipt_settings(0),
            this_run::run().expect("run"),
            Arc::new(this_run::now),
        )
        .expect("open");
        let receipt = tape.receipt();
        let mut sup = Supervisor::new(plan.clone(), plan_digest).expect("sup");
        sup.state_plan(&receipt, plan_bytes, this_run::now())
            .expect("plan");
        let policy = PlanPolicy::new(plan.clone());
        let IssueOutcome::Issued { witness, .. } = sup
            .evaluate_and_issue(&receipt, &policy, Trigger::Startup, this_run::now())
            .expect("issue")
            .expect("some")
        else {
            panic!("expected Issued");
        };
        let pool = wire::http1::KeepAlivePool::new(
            trust,
            Duration::from_secs(5),
            None,
            Duration::from_secs(60),
            2,
        );
        let ok = run_http1_read_pooled(
            &pool,
            &plan.entries[0],
            witness,
            &format!("localhost:{}", addr.port()),
            "/stations/KNYC",
            1024 * 1024,
            &receipt,
            Arc::new(this_run::now),
        )
        .expect("pooled http read with declarative headers");
        assert_eq!(ok.response.body, b"OK");
        srv.join().expect("join");
        let raw_req = seen_req.lock().expect("lock").clone();
        assert!(
            raw_req.contains("User-Agent: SemArb-Research/1.0 (contact@semarb.local)\r\n"),
            "expected User-Agent header on wire, got:\n{raw_req}"
        );
        assert!(
            raw_req.contains("Accept: application/geo+json\r\n"),
            "expected Accept header on wire, got:\n{raw_req}"
        );
        let _ = tape.close();
        let _ = std::fs::remove_dir_all(&dir);
    }
}
