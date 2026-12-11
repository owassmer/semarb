//! A real retained PMUS book/catalog and pinned account capture through the durable decision
//! record, a fresh production fold/compiler/checker, and deliberate exact-payload forgeries.
//! A separate archived ForecastEx PDF control verifies compact headers and relocated blobs.

use std::fs;
use std::path::Path;
use std::process::Command;

use desk::persistence::{
    compare_record, prepare, recompute, verify_tape, verify_tape_with_blob_dir,
};
use desk::Desk;
use exact::name::{Scoped, Source};
use exact::schema::{Digest, SourceVersion};
use intake::Fold;
use serde_json::{json, Value};
use tape::blob::{digest_hex, BlobStore};
use tape::clock::Stamp;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeReader, TapeWriter};

fn public_payload(path: &str) -> Vec<u8> {
    let full = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures")
        .join(path);
    let document: Value =
        serde_json::from_slice(&fs::read(full).expect("retained fixture")).expect("json");
    serde_json::to_vec(&document["payload"]).expect("payload")
}

#[test]
fn recorded_native_decision_replays_exactly_and_rejects_changed_sources_and_claims() {
    let directory = std::env::temp_dir().join(format!(
        "semarb-economic-replay-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&directory, TapeConfig::unbounded()).expect("writer");
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for source in intake::provenance::load_source_bundle(&sources)
        .expect("recordable source bundle")
        .frames
    {
        let seq = writer.next_seq().0;
        writer
            .append_batch_stamped(vec![(
                Stamp {
                    wall_ns: 1_796_835_491_000_000_000 + seq,
                    monotonic_ns: seq + 1,
                },
                Record::Frame {
                    stream_id: 1,
                    origin: source.origin,
                    channel: source.channel,
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: source.payload,
                },
                StorageClass::Permanent,
            )])
            .expect("record declarations and original source bytes");
    }
    let frames = [
        (
            "rest/events",
            public_payload("polymarket-us/catalog/rest_events_price_range.json"),
        ),
        (
            "rest/book",
            public_payload("polymarket-us/catalog/rest_market_book.json"),
        ),
        (
            "rest/balances",
            evidence::read("20261205T0700Z/pmus/account_balances.json"),
        ),
    ];
    for (channel, payload) in frames {
        let index = writer.next_seq().0;
        writer
            .append_batch_stamped(vec![(
                Stamp {
                    wall_ns: 1_796_835_491_000_000_000 + index,
                    monotonic_ns: index + 1,
                },
                Record::Frame {
                    stream_id: index + 1,
                    origin: "polymarket-us".to_owned(),
                    channel: channel.to_owned(),
                    account: "recorded-account".to_owned(),
                    direction: Direction::In,
                    kind: 200,
                    payload,
                },
                StorageClass::Permanent,
            )])
            .expect("append original evidence");
    }
    writer.flush().expect("flush");
    let mut live = Desk::open_view_only(&directory).expect("desk");
    live.catch_up().expect("live fold");
    assert_eq!(live.counts().decode_errors, 0);
    assert!(
        !live.view().books().is_empty(),
        "the real depth must reach View"
    );
    assert!(
        !live.view().accounts().is_empty(),
        "the real native cash must reach View"
    );
    let decision = recompute(live.view()).expect("compile and independently check");
    assert!(
        decision.input_identity["native_domain"]["orders"]
            .as_u64()
            .is_some_and(|count| count > 0),
        "the recorded book and contract must compile to native order alternatives"
    );
    assert!(
        decision.portfolio.is_some(),
        "the replay control must exercise an actual checked portfolio: {:?}",
        decision.failure
    );
    let prepared = prepare(live.view(), &decision).expect("prepare exact-cut record");
    compare_record(&prepared.record, live.view()).expect("same source and claim");
    let receipt = writer
        .append_durable_with_deps(prepared.record.clone(), &prepared.dependencies)
        .expect("durable record");
    assert_eq!(
        receipt.seq.0, decision.cut,
        "exclusive evidence prefix permits adjacent record"
    );
    let report = verify_tape(&directory, None).expect("cold independent production replay");
    assert_eq!((report.decisions, report.matched), (1, 1));

    for field in ["input_sha256", "admitted"] {
        let mut forged = prepared.record.clone();
        let Record::EconomicDecision { payload, .. } = &mut forged else {
            unreachable!()
        };
        let mut value: Value = serde_json::from_slice(payload).expect("record");
        value[field] = if field == "admitted" {
            json!(!value[field].as_bool().expect("bool"))
        } else {
            json!(vec![0u8; 32])
        };
        *payload = serde_json::to_vec(&value).expect("forgery");
        assert!(
            compare_record(&forged, live.view()).is_err(),
            "changed {field}"
        );
    }
    let mut forged = prepared.record.clone();
    let Record::EconomicDecision { payload, .. } = &mut forged else {
        unreachable!()
    };
    let original_payload = payload.clone();
    let mut value: Value = serde_json::from_slice(payload).expect("record");
    value["admitted"] = json!(!value["admitted"].as_bool().expect("bool"));
    *payload = serde_json::to_vec(&value).expect("forgery");
    let changed_byte = original_payload
        .iter()
        .zip(payload.iter())
        .position(|(expected, actual)| expected != actual)
        .expect("the recorded admission claim changed");
    let forged_receipt = writer
        .append_durable(forged)
        .expect("record adversarial claim");
    assert_eq!(
        verify_tape(&directory, None).expect_err("forgery must not replay"),
        format!(
            "decision {}: economic replay mismatch at byte {changed_byte}",
            forged_receipt.seq.0
        )
    );
    drop(live);
    drop(writer);
    fs::remove_dir_all(directory).expect("remove test tape");
}

fn append_original_frame(
    writer: &TapeWriter,
    origin: &str,
    channel: &str,
    account: &str,
    payload: Vec<u8>,
) -> u64 {
    let seq = writer.next_seq().0;
    writer
        .append_batch_stamped(vec![(
            Stamp {
                wall_ns: 1_796_835_491_000_000_000 + seq,
                monotonic_ns: seq + 1,
            },
            Record::Frame {
                stream_id: seq + 1,
                origin: origin.to_owned(),
                channel: channel.to_owned(),
                account: account.to_owned(),
                direction: Direction::In,
                kind: 200,
                payload,
            },
            StorageClass::Permanent,
        )])
        .expect("record original evidence");
    seq
}

fn replay_evidence_prefix(
    directory: &Path,
    blob_dir: Option<&Path>,
    cut: u64,
) -> (Fold, Vec<(u64, String)>) {
    let mut reader = TapeReader::open(directory).expect("fresh tape reader");
    if let Some(path) = blob_dir {
        reader.set_blob_dir(path.to_path_buf());
    }
    let mut fold = Fold::with_blob_store(reader.blob_store());
    let mut errors = Vec::new();
    for expected_seq in 0..cut {
        let envelope = reader
            .read_next()
            .expect("read recorded evidence")
            .expect("complete evidence prefix");
        assert_eq!(envelope.seq.0, expected_seq);
        let outcome = fold.take(&envelope);
        if let Some(error) = outcome.decode_error {
            assert_eq!(error.origin, "issuer");
            assert_eq!(error.channel, "http/governing");
            errors.push((outcome.cut, error.detail));
        }
    }
    assert_eq!(fold.view().cut_u64(), cut);
    (fold, errors)
}

#[test]
fn archived_forecastex_pdf_replays_from_relocated_blobs_and_rejects_missing_or_corrupt_bytes() {
    let root = std::env::temp_dir().join(format!(
        "semarb-economic-pdf-replay-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let directory = root.join("tape");
    let relocated = root.join("restored-publisher-blobs");
    let writer = TapeWriter::open(&directory, TapeConfig::unbounded()).expect("writer");
    let rows = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    let archive = rows.join("evidence/sources");
    let manifest: Value =
        serde_json::from_slice(&fs::read(archive.join("manifest.json")).expect("archive manifest"))
            .expect("manifest JSON");
    let metadata = manifest["documents"]
        .as_array()
        .expect("archived documents")
        .iter()
        .find(|document| document["doc_key"] == "forecastex_rulebook_pdf")
        .expect("real ForecastEx rulebook metadata");
    let pdf = fs::read(archive.join(metadata["file"].as_str().expect("archive filename")))
        .expect("original ForecastEx publisher bytes");
    let digest = writer
        .blob_store()
        .put(&pdf)
        .expect("durable original PDF before its header");
    let hex = digest_hex(&digest);
    let body_len = u64::try_from(pdf.len()).expect("PDF length");
    assert_eq!(metadata["sha256"].as_str(), Some(hex.as_str()));
    assert_eq!(metadata["bytes"].as_u64(), Some(body_len));
    assert_eq!(metadata["http_or_ftp_status"].as_u64(), Some(200));
    assert_eq!(metadata["content_type"], "application/pdf");
    assert_eq!(metadata["fetched_utc"], "2026-12-07T06:49:44.963098+00:00");
    let publisher_url = metadata["url"].as_str().expect("recorded publisher URL");
    let version = SourceVersion {
        source: Source::of(Scoped::of(b"url", publisher_url.as_bytes())),
        digest: Digest::from_bytes(&digest).expect("publisher digest"),
    };

    let bundle = intake::provenance::load_source_bundle(&rows.join("sources"))
        .expect("recordable declarations and source bundle");
    let mut omitted_inline_pdf = 0;
    for source in bundle.frames {
        if source.origin == "governing-document" && source.channel == "forecastex_rulebook_pdf" {
            assert_eq!(source.payload, pdf);
            omitted_inline_pdf += 1;
            continue;
        }
        assert_ne!(
            source.payload, pdf,
            "the chosen PDF must be supplied only by its compact header and blob"
        );
        append_original_frame(&writer, &source.origin, &source.channel, "", source.payload);
    }
    assert_eq!(omitted_inline_pdf, 1);
    // The manifest records retrieval time, not a publisher-declared publication/effective time.
    // Preserve that distinction while using the same compact envelope emitted by acquisition.
    let header = json!({
        "source_url": publisher_url,
        "final_url": publisher_url,
        "status": metadata["http_or_ftp_status"],
        "sha256_hex": hex,
        "body_len": body_len,
        "content_type": metadata["content_type"],
        "observed_unix_ns": 1_796_626_184_963_098_000u64
    });
    let header_bytes = serde_json::to_vec(&header).expect("compact publisher header");
    assert!(header_bytes.len() < 512);
    assert!(header.get("body_b64").is_none());
    let header_cut = append_original_frame(&writer, "issuer", "http/governing", "", header_bytes);
    for (channel, payload) in [
        (
            "rest/events",
            public_payload("polymarket-us/catalog/rest_events_price_range.json"),
        ),
        (
            "rest/book",
            public_payload("polymarket-us/catalog/rest_market_book.json"),
        ),
        (
            "rest/balances",
            evidence::read("20261205T0700Z/pmus/account_balances.json"),
        ),
    ] {
        append_original_frame(
            &writer,
            "polymarket-us",
            channel,
            "recorded-account",
            payload,
        );
    }
    writer.flush().expect("flush original evidence");
    let mut live = Desk::open_view_only(&directory).expect("production desk");
    live.catch_up().expect("live original-byte fold");
    assert_eq!(live.counts().decode_errors, 0);
    assert_eq!(
        live.view()
            .retained_source(&version)
            .expect("verified URL-scoped publisher source")
            .bytes(),
        pdf
    );
    let revision = live
        .view()
        .source_lineage(&version.source)
        .expect("publisher lineage")
        .active()
        .expect("recorded revision");
    assert_eq!(revision.observed_cut, header_cut);
    assert!(revision.published_at.is_none());
    assert!(revision.effective_at.is_none());
    let decision = recompute(live.view()).expect("compile and check the real native problem");
    assert!(decision.input_identity["native_domain"]["orders"]
        .as_u64()
        .is_some_and(|count| count > 0));
    assert!(
        decision.portfolio.is_some(),
        "must record a checked native portfolio: {:?}",
        decision.failure
    );
    let prepared = prepare(live.view(), &decision).expect("exact economic record");
    assert!(prepared.dependencies.iter().any(|seq| seq.0 == header_cut));
    let receipt = writer
        .append_durable_with_deps(prepared.record.clone(), &prepared.dependencies)
        .expect("durable economic decision");
    assert_eq!(receipt.seq.0, decision.cut);
    writer.close("economic_blob_replay").expect("seal tape");
    drop(live);
    drop(writer);

    let initial = verify_tape(&directory, None).expect("cold replay with original blob directory");
    assert_eq!((initial.decisions, initial.matched), (1, 1));
    fs::rename(directory.join("blobs"), &relocated).expect("relocate original blob archive");
    let restored = verify_tape_with_blob_dir(&directory, None, Some(&relocated))
        .expect("cold replay from explicitly restored archive");
    assert_eq!(restored.to_json(), initial.to_json());
    let (replayed, errors) = replay_evidence_prefix(&directory, Some(&relocated), decision.cut);
    assert!(errors.is_empty(), "healthy replay: {errors:?}");
    assert_eq!(
        replayed
            .view()
            .retained_source(&version)
            .expect("same restored publisher bytes")
            .bytes(),
        pdf
    );
    let cold_decision = recompute(replayed.view()).expect("cold native decision");
    let cold_prepared = prepare(replayed.view(), &cold_decision).expect("cold exact record");
    assert_eq!(cold_prepared.record, prepared.record);
    compare_record(&prepared.record, replayed.view()).expect("byte-identical canonical outcome");

    let cli = Command::new(env!("CARGO_BIN_EXE_desk"))
        .arg("verify-economic")
        .arg(&directory)
        .arg("--blob-dir")
        .arg(&relocated)
        .output()
        .expect("run production verify-economic CLI");
    assert!(
        cli.status.success(),
        "CLI replay failed: {}",
        String::from_utf8_lossy(&cli.stderr)
    );
    let cli_report: Value = serde_json::from_slice(&cli.stdout).expect("CLI replay report");
    assert_eq!(cli_report, restored.to_json());

    let assert_rejected = |blob_dir: Option<&Path>, reason: &str| {
        let error = verify_tape_with_blob_dir(&directory, None, blob_dir)
            .expect_err("unavailable original PDF must prevent economic verification");
        assert_eq!(error, "evidence prefix has 1 decode errors");
        let (failed, errors) = replay_evidence_prefix(&directory, blob_dir, decision.cut);
        assert_eq!(
            errors,
            vec![(
                header_cut,
                format!(
                    "governing body unavailable: sha256={hex} expected_bytes={body_len} reason={reason}"
                )
            )],
            "diagnostics must identify the recorded content without filesystem paths"
        );
        assert!(!failed.view().has_retained_source(&version));
        let revision = failed
            .view()
            .source_lineage(&version.source)
            .expect("failed body retains publisher header")
            .active()
            .expect("recorded revision remains visible");
        assert!(revision.version == version);
        assert_eq!(revision.observed_cut, header_cut);
        assert!(!revision.has_body());
    };
    assert_eq!(
        verify_tape(&directory, None).expect_err("default archive was moved"),
        "evidence prefix has 1 decode errors"
    );
    assert_rejected(None, "missing");

    let relocated_store = BlobStore::new(relocated.clone());
    let pdf_path = relocated_store.path_for(&digest);
    fs::remove_file(&pdf_path).expect("remove chosen PDF from restored archive");
    assert_rejected(Some(&relocated), "missing");
    let mut corrupt = pdf.clone();
    corrupt[0] ^= 1;
    fs::write(&pdf_path, &corrupt).expect("write same-length corrupt PDF");
    assert_eq!(
        fs::metadata(&pdf_path).expect("corrupt PDF").len(),
        body_len
    );
    assert_rejected(Some(&relocated), "digest_mismatch");
    fs::remove_dir_all(root).expect("remove test tape and relocated archive");
}
