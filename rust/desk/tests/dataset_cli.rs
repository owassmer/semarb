//! End-to-end integration tests for `desk dataset export-permitted` & `desk dataset verify-bundle`.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use dataset::coverage::TAPE_HELD_CHANNEL;
use dataset::evaluator::{RawRecordEvaluator, RecordEvaluation};
use dataset::permission::{InformationTerm, RecordClearance};
use dataset::DatasetError;
use desk::dataset_commands::{
    export_permitted_tape, export_permitted_with_evaluator, verified_scope_map,
    verify_bundle_artifact, CanonicalCausalPosingRule, CanonicalViewAssessor,
};
use latent::bundle::{ArchSpec, WeightBundle, ARCHITECTURE_VERSION};
use tape::directory::Appender;
use tape::record::{
    Carried, Cut, Digest, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What,
    Why,
};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(prefix: &str) -> PathBuf {
    let n = TEMP_COUNTER.fetch_add(1, Ordering::SeqCst);
    let p = std::env::temp_dir().join(format!(
        "semarb_desk_dataset_cli_{prefix}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).expect("create temp dir");
    p
}

fn write_sample_tape(tape_dir: &Path) {
    let mut app = Appender::open(tape_dir, 3, 1 << 20).expect("open appender");
    let st = |s: u64| Stamp {
        wall_ns: s * 1_000_000_000,
        monotonic_ns: s * 1_000,
    };
    let s0 = app
        .append(
            st(10),
            &What::Began(Run {
                process: 9001,
                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                identity: Identity::AtReceipt {
                    host: "test-host".to_owned(),
                    boot: "boot-1".to_owned(),
                    binary: Digest::of(b"desk-v5"),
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
                channel: "ws/v2:trade".to_owned(),
                carried: Carried::Connection {
                    transport: "wss".to_owned(),
                    endpoint: "wss://kalshi.test/ws".to_owned(),
                },
            }),
        )
        .expect("opened");
    let _ = app
        .append(
            st(12),
            &What::Received {
                stream: StreamId(s1),
                frame: Frame {
                    kind: 1,
                    bytes: b"{\"type\":\"trade\",\"price\":62}".to_vec(),
                },
            },
        )
        .expect("recv");
    let _ = app
        .append(
            st(13),
            &What::Stated {
                run: RunId(s0),
                channel: TAPE_HELD_CHANNEL.to_owned(),
                bytes: b"backpressure_test".to_vec(),
            },
        )
        .expect("held");
    let _ = app
        .append(
            st(14),
            &What::Ended {
                stream: StreamId(s1),
                why: Why::Desk,
            },
        )
        .expect("ended");
    let _ = app.mark(st(15)).expect("mark");
    assert_eq!(s0, Seq(0));
}

#[test]
fn desk_dataset_export_permitted_streams_zstd_and_jsonl_faithfully() {
    let dir = fresh_temp_dir("export");
    let tape_dir = dir.join("tape");
    fs::create_dir_all(&tape_dir).expect("mkdir tape");
    write_sample_tape(&tape_dir);

    let out_zst = dir.join("permitted.jsonl.zst");
    let out_jsonl = dir.join("permitted.jsonl");
    let sum_zst = export_permitted_tape(&tape_dir, &out_zst, 3, None).expect("export zst");
    let sum_jsonl = export_permitted_tape(&tape_dir, &out_jsonl, 3, None).expect("export jsonl");

    assert_eq!(sum_zst.batches_written, 5);
    assert_eq!(sum_jsonl.batches_written, 5);
    assert_eq!(sum_zst.final_cut_next, 5);
    assert_eq!(sum_zst.final_cut_digest, sum_jsonl.final_cut_digest);
    assert_eq!(sum_zst.projection_digest, sum_jsonl.projection_digest);
    // Opened + tape/held + Ended emit 3 protocol TransportNotices (zero forged market force!).
    assert_eq!(sum_zst.total_assertions_emitted, 3);
    assert_eq!(sum_zst.total_posings_emitted, 0);

    // Verify zstd standard frame magic `28 B5 2F FD`!
    let zst_bytes = fs::read(&out_zst).expect("read zst");
    assert!(zst_bytes.len() >= 4);
    assert_eq!(&zst_bytes[..4], &[0x28, 0xB5, 0x2F, 0xFD]);

    // Verify every plain JSONL line parses as valid `semarb-permitted-v5` JSON!
    let text = fs::read_to_string(&out_jsonl).expect("read jsonl");
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 5);
    for line in &lines {
        let v: serde_json::Value = serde_json::from_str(line).expect("valid json");
        assert_eq!(v["schema"], "semarb-permitted-v5");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn desk_dataset_verify_bundle_validates_replays_and_refuses_tamper() {
    let dir = fresh_temp_dir("verify");
    let tape_dir = dir.join("tape");
    let bundle_dir = dir.join("bundle");
    fs::create_dir_all(&tape_dir).expect("mkdir tape");
    fs::create_dir_all(&bundle_dir).expect("mkdir bundle");
    write_sample_tape(&tape_dir);

    let spec = ArchSpec {
        d_sem: 8,
        d_z: 16,
        d_g: 8,
        d_h: 16,
        d_act: 16,
        d_exog: 8,
        num_heads: 2,
        num_inducing: 4,
        max_hypotheses: 4,
    };
    let bundle = WeightBundle::deterministic_init(
        spec,
        "desk-cli-v5",
        Digest::of(b"eval-v5"),
        InformationTerm::Unrestricted,
        Digest::of(b"train-v5"),
        12345,
    )
    .expect("bundle");
    let (json_bytes, bin_bytes) = bundle.to_json_and_bytes();
    fs::write(bundle_dir.join("manifest.json"), &json_bytes).expect("write manifest");
    fs::write(bundle_dir.join("weights.bin"), &bin_bytes).expect("write weights");

    let summary =
        verify_bundle_artifact(&bundle_dir, Some(&tape_dir), None).expect("verify bundle + replay");
    assert_eq!(summary.architecture_version, ARCHITECTURE_VERSION);
    assert_eq!(summary.tensor_count, 109);
    assert_eq!(summary.bundle_digest, bundle.bundle_digest());
    assert_eq!(summary.replayed_batches, Some(5));
    assert!(summary.replayed_workspace_facts.expect("facts") >= 3);
    let _ = verified_scope_map(&summary);

    // Failing control: 1-bit tamper in `weights.bin` MUST be refused!
    let mut tampered = bin_bytes;
    tampered[0] ^= 0x80;
    fs::write(bundle_dir.join("weights.bin"), &tampered).expect("write tampered");
    assert!(
        verify_bundle_artifact(&bundle_dir, None, None).is_err(),
        "verify-bundle MUST refuse tampered weights.bin!"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn desk_dataset_verify_committed_first_real_bundle_if_present() {
    let bundle_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("rust/")
        .parent()
        .expect("repo/")
        .join("model/artifacts/first_real_bundle");
    if !bundle_dir.join("manifest.json").exists() {
        return;
    }
    let summary = verify_bundle_artifact(&bundle_dir, None, None)
        .expect("committed first_real_bundle MUST verify as canonical semarb-zstar-v5!");
    assert_eq!(summary.architecture_version, ARCHITECTURE_VERSION);
    assert_eq!(summary.tensor_count, 109);
    assert!(
        summary
            .calibration_scopes
            .iter()
            .any(|s| s.verified_pinsker_tv_d.is_some()),
        "verified bundle MUST carry positive observation-verified Pinsker TV radius!"
    );
}

struct UndescribedTradeEvaluator;

impl RawRecordEvaluator for UndescribedTradeEvaluator {
    fn version_digest(&self) -> Digest {
        Digest::of(b"test-undescribed-eval-v5")
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        _stream: Option<&Opened>,
        _cut_after: Cut,
    ) -> Result<RecordEvaluation, DatasetError> {
        match &record.what {
            What::Received { .. } => Ok(RecordEvaluation::NotAsDescribed {
                of: "Row(0)".to_owned(),
                place: "price".to_owned(),
            }),
            What::Began(_)
            | What::Stopped { .. }
            | What::Opened(_)
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => Ok(RecordEvaluation::What(Vec::new())),
        }
    }
}

#[test]
fn desk_dataset_export_counts_not_as_described_per_channel_and_emits_undescribed_frame() {
    let dir = fresh_temp_dir("undescribed");
    let tape_dir = dir.join("tape");
    fs::create_dir_all(&tape_dir).expect("mkdir tape");
    write_sample_tape(&tape_dir);

    let out_jsonl = dir.join("undescribed.jsonl");
    let eval = UndescribedTradeEvaluator;
    let assessor = CanonicalViewAssessor;
    let posing_rule = CanonicalCausalPosingRule;
    let sum = export_permitted_with_evaluator(
        &tape_dir,
        &out_jsonl,
        &eval,
        &assessor,
        &posing_rule,
        InformationTerm::Unrestricted,
        |_| RecordClearance::Permitted,
        3,
        None,
    )
    .expect("export undescribed");

    assert_eq!(sum.batches_written, 5);
    assert_eq!(
        sum.undescribed_by_channel
            .get(&("kalshi".to_owned(), "ws/v2:trade".to_owned())),
        Some(&1),
        "NotAsDescribed MUST be counted per (origin, channel) in ExportSummary!"
    );
    // The Received frame emits one Protocol::UndescribedFrame assertion into newly_visible!
    assert_eq!(sum.total_assertions_emitted, 1);

    let text = fs::read_to_string(&out_jsonl).expect("read jsonl");
    let parsed: Vec<serde_json::Value> = text
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid json"))
        .collect();
    let recv_batch = &parsed[2];
    assert_eq!(
        recv_batch["newly_visible"][0]["payload"]["observation"]["kind"],
        "UndescribedFrame"
    );
    assert_eq!(
        recv_batch["coverage"]["streams"][0]["undescribed_frames"],
        1
    );

    let _ = fs::remove_dir_all(&dir);
}
