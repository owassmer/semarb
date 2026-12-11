//! A real retained PMUS book/catalog and account snapshot through the durable native outcome,
//! fresh production reconstruction, and deliberate exact-payload forgeries. The fixture has
//! no position inventory or inception history, so its specific native nonadmission must replay
//! exactly; this is a persistence control, not a positive policy-feasibility certificate.
//! A separate archived ForecastEx PDF control verifies compact headers and relocated blobs.

use std::fs;
use std::path::Path;
use std::process::Command;

use desk::persistence::{
    compare_record, compare_record_with_blob_store, prepare, recompute, verify_tape,
    verify_tape_with_blob_dir,
};
use desk::Desk;
use desk::economic::EconomicDecision;
use exact::certificate::{RejectReason, Verdict};
use exact::name::{Scoped, Source};
use exact::schema::{Digest, SourceVersion};
use intake::Fold;
use serde_json::{json, Value};
use tape::blob::{digest_hex, BlobStore};
use tape::clock::Stamp;
use tape::record::{Direction, EconomicBlobRef, Record, ECONOMIC_BLOB_SCHEMA};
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

fn assert_original_snapshot_outcome(view: &view::View, decision: &EconomicDecision) {
    let ledger = view
        .accounts()
        .values()
        .find(|ledger| ledger.origin == "polymarket-us" && ledger.account == "recorded-account")
        .expect("the fixture supplies its actual keeper balance snapshot");
    assert!(ledger.attested_total_cash.is_some());
    assert!(ledger.active_inception_completion.is_none());
    assert!(view.account_positions("polymarket-us", "recorded-account").is_none());
    assert!(matches!(
        view.check_account_conservation("polymarket-us", "recorded-account"),
        Verdict::Rejected { reason: RejectReason::IncompleteHistory }
    ));

    let book: Value = serde_json::from_slice(&public_payload(
        "polymarket-us/catalog/rest_market_book.json",
    ))
    .expect("original native book");
    let market = &book["marketData"];
    let listing = json!({"registry":"polymarket-us market","code":market["marketSlug"]});
    let expected_ids = [
        ("buy", "ORDER_INTENT_BUY_LONG"),
        ("buy", "ORDER_INTENT_SELL_SHORT"),
        ("sell", "ORDER_INTENT_SELL_LONG"),
        ("sell", "ORDER_INTENT_BUY_SHORT"),
    ]
    .map(|(side, intent)| {
        json!(["polymarket-us","recorded-account",listing,side,
            [["order_entry","api"],["native_intent",intent]]])
        .to_string()
    });
    let expected_faults = expected_ids
        .iter()
        .map(|id| format!("{id}: native position and valuation program is absent"))
        .collect::<Vec<_>>();
    let expected_failure = expected_faults.join("; ");
    assert_eq!(decision.failure.as_deref(), Some(expected_failure.as_str()));
    assert_eq!(decision.input_identity["native_policy_construction"]["error"], expected_failure);
    assert_eq!(decision.input_identity["native_domain"]["orders"], 4);
    let actual_ids = decision.input_identity["books"]
        .as_array()
        .expect("all original native intent alternatives")
        .iter()
        .map(|book| book["id"].as_str().expect("native alternative identity"))
        .collect::<Vec<_>>();
    assert_eq!(actual_ids, expected_ids.iter().map(String::as_str).collect::<Vec<_>>());

    let operator = &decision.input_identity["continuation"]["operator"];
    assert_eq!(operator["source_faults"], json!(expected_faults));
    assert_eq!(operator["native_control_routes"], 0);
    assert_eq!(operator["retained_book_routes"], decision.input_identity["routes"]["length"]);
    let maps = operator["source_program"]["maps"]
        .as_array()
        .expect("retained native source maps");
    let (resource_index, resource) = maps
        .iter()
        .enumerate()
        .find(|(_, map)| map["meaning"]["kind"] == "shared_native_liquidity")
        .expect("the original depth remains in the native operator");
    assert_eq!(resource["source_identities"], decision.input_identity["resources"]);
    let mut expected_capacity = market["bids"]
        .as_array()
        .expect("original native bids")
        .iter()
        .chain(market["offers"].as_array().expect("original native offers"))
        .map(|level| {
            let quantity = exact::decimal::read(
                level["qty"].as_str().expect("original depth quantity").as_bytes(),
                exact::decimal::Exponents::None,
            )
            .expect("exact native quantity");
            proposer::qmath::q_to_ratio_string(&quantity)
        })
        .collect::<Vec<_>>();
    let mut retained_capacity = resource["initial"]
        .as_array()
        .expect("original source depth cells")
        .iter()
        .map(|cell| cell["values"][0]["constant"].as_str().expect("original depth").to_owned())
        .collect::<Vec<_>>();
    expected_capacity.sort();
    retained_capacity.sort();
    assert_eq!(retained_capacity, expected_capacity);
    let book_event = operator["source_program"]["events"]
        .as_array()
        .expect("native event templates")
        .iter()
        .find(|event| event["meaning"]["kind"] == "native_book_quantity")
        .expect("the source book update remains executable in the original map relation");
    assert_eq!(book_event["maps"][resource_index].as_array().expect("native resource access").len(), 1);

    assert!(!decision.admitted);
    assert!(decision.selected.is_empty());
    assert!(decision.selected_declarations.is_empty());
    assert!(decision.policy_selection.is_none());
    assert!(decision.policy_entropy.is_none());
    assert!(decision.portfolio.is_none());
    assert!(decision.policy.is_none());
    let outcome = decision.outcome_json();
    assert!(outcome["source_policy"].is_null());
    assert!(outcome["growth"].is_null());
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
    live.fold_mut()
        .prepare_source_texts()
        .expect("prepare original governing sources");
    let decision = recompute(live.view()).expect("compile and independently check");
    assert!(
        decision.input_identity["native_domain"]["orders"]
            .as_u64()
            .is_some_and(|count| count > 0),
        "the recorded book and contract must compile to native order alternatives"
    );
    assert_original_snapshot_outcome(live.view(), &decision);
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
fn complete_native_outcome_blob_replays_after_relocation_and_rejects_independent_forgeries() {
    let root = std::env::temp_dir().join(format!(
        "semarb-economic-outcome-replay-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let directory = root.join("tape");
    let relocated = root.join("restored-outcome-blobs");
    let writer = TapeWriter::open(&directory, TapeConfig::unbounded()).expect("writer");
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for source in intake::provenance::load_source_bundle(&sources)
        .expect("recordable source bundle")
        .frames
    {
        append_original_frame(&writer, &source.origin, &source.channel, "", source.payload);
    }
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
    writer.flush().expect("original evidence");
    let mut live = Desk::open_view_only(&directory).expect("production desk");
    live.catch_up().expect("actual native evidence fold");
    assert_eq!(live.counts().decode_errors, 0);
    live.fold_mut()
        .prepare_source_texts()
        .expect("prepare original governing sources");
    let decision = recompute(live.view()).expect("actual native compiler and exact checker");
    assert_original_snapshot_outcome(live.view(), &decision);
    assert!(decision.input_identity["native_domain"]["orders"]
        .as_u64()
        .is_some_and(|count| count > 0));
    let inline = prepare(live.view(), &decision).expect("complete outcome");
    let Record::EconomicDecision {
        payload: original_payload,
        ..
    } = inline.record.clone()
    else {
        panic!("complete inline outcome");
    };
    let store = writer.blob_store();
    let archived = inline
        .archive_payload(&store)
        .expect("immutable full outcome blob");
    let Record::EconomicDecision {
        cut,
        schema,
        payload,
    } = &archived.record
    else {
        panic!("compact economic decision header");
    };
    assert_eq!(*schema, ECONOMIC_BLOB_SCHEMA);
    assert_eq!(payload.len(), 40);
    assert_eq!(cut.0, decision.cut);
    let reference = EconomicBlobRef::decode(payload).expect("digest and exact byte length");
    assert_eq!(
        reference.bytes,
        u64::try_from(original_payload.len()).expect("payload length")
    );
    assert_eq!(
        store
            .get_verified(&reference.sha256)
            .expect("complete stored output"),
        original_payload
    );
    compare_record_with_blob_store(&archived.record, live.view(), &store)
        .expect("complete live outcome rechecked through its blob");
    assert!(compare_record(&archived.record, live.view()).is_err());
    let receipt = writer
        .append_durable_with_deps(archived.record.clone(), &archived.dependencies)
        .expect("durable digest and original evidence dependencies");
    assert_eq!(receipt.seq.0, decision.cut);
    writer
        .close("complete_outcome_blob")
        .expect("seal native tape");
    drop(writer);
    let initial = verify_tape(&directory, None).expect("cold full outcome replay");
    assert_eq!((initial.decisions, initial.matched), (1, 1));
    fs::rename(directory.join("blobs"), &relocated).expect("relocate immutable output archive");
    let restored = BlobStore::new(relocated.clone());
    let replay = verify_tape_with_blob_dir(&directory, None, Some(&relocated))
        .expect("cold full outcome replay at a different physical path");
    assert_eq!(replay.to_json(), initial.to_json());
    assert!(
        verify_tape(&directory, None).is_err(),
        "the original blob path is gone"
    );

    let mut wrong_length = archived.record.clone();
    let Record::EconomicDecision { payload, .. } = &mut wrong_length else {
        unreachable!()
    };
    *payload = EconomicBlobRef {
        sha256: reference.sha256,
        bytes: reference.bytes + 1,
    }
    .encode();
    assert!(compare_record_with_blob_store(&wrong_length, live.view(), &restored).is_err());

    let blob_path = restored.path_for(&reference.sha256);
    fs::remove_file(&blob_path).expect("remove complete output body");
    assert!(verify_tape_with_blob_dir(&directory, None, Some(&relocated)).is_err());
    assert_eq!(
        restored
            .put(&original_payload)
            .expect("restore exact output"),
        reference.sha256
    );
    let mut corrupt = original_payload.clone();
    corrupt[0] ^= 1;
    fs::write(&blob_path, &corrupt).expect("write same-length corruption");
    assert_eq!(
        fs::metadata(&blob_path).expect("corrupt body").len(),
        reference.bytes
    );
    assert!(restored.get_verified(&reference.sha256).is_err());
    assert!(verify_tape_with_blob_dir(&directory, None, Some(&relocated)).is_err());
    assert_eq!(
        restored
            .put(&original_payload)
            .expect("restore original bytes"),
        reference.sha256
    );

    // This body is valid JSON, stored under its own correct SHA-256 and exact length. The
    // original fixture earned no growth certificate; adding one must fail reconstruction
    // even though the replacement blob's storage metadata is correct.
    let mut claimed: Value =
        serde_json::from_slice(&original_payload).expect("complete output JSON");
    assert!(claimed["growth"].is_null());
    claimed["growth"] = json!({"lower":"123456789/17"});
    let changed = serde_json::to_vec(&claimed).expect("numerical claim with canonical JSON");
    let changed_sha = restored
        .put(&changed)
        .expect("well-hashed replacement output");
    assert_eq!(
        restored
            .get_verified(&changed_sha)
            .expect("valid content hash"),
        changed
    );
    let mut forged = archived.record;
    let Record::EconomicDecision { payload, .. } = &mut forged else {
        unreachable!()
    };
    *payload = EconomicBlobRef {
        sha256: changed_sha,
        bytes: u64::try_from(changed.len()).expect("replacement length"),
    }
    .encode();
    let mismatch = compare_record_with_blob_store(&forged, live.view(), &restored)
        .expect_err("a valid content hash does not establish the changed numerical claim");
    let changed_byte = original_payload
        .iter()
        .zip(&changed)
        .position(|(original, replacement)| original != replacement)
        .expect("the numerical claim changed the retained bytes");
    assert_eq!(
        mismatch,
        format!("economic replay mismatch at byte {changed_byte}")
    );
    let writer = TapeWriter::open(
        &directory,
        TapeConfig::unbounded().with_blob_dir(relocated.clone()),
    )
    .expect("append independent forged claim");
    let forged_receipt = writer.append_durable(forged).expect("retain forged claim");
    writer
        .close("forged_complete_outcome")
        .expect("seal forged record");
    drop(writer);
    assert_eq!(
        verify_tape_with_blob_dir(&directory, None, Some(&relocated))
            .expect_err("cold replay must compare the complete payload"),
        format!("decision {}: {mismatch}", forged_receipt.seq.0)
    );
    drop(live);
    fs::remove_dir_all(root).expect("remove native test tape and relocated outcomes");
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
    live.fold_mut()
        .prepare_source_texts()
        .expect("prepare original governing sources");
    let decision = recompute(live.view()).expect("compile and check the real native problem");
    assert!(decision.input_identity["native_domain"]["orders"]
        .as_u64()
        .is_some_and(|count| count > 0));
    assert_original_snapshot_outcome(live.view(), &decision);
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
    let (mut replayed, errors) = replay_evidence_prefix(&directory, Some(&relocated), decision.cut);
    assert!(errors.is_empty(), "healthy replay: {errors:?}");
    assert_eq!(
        replayed
            .view()
            .retained_source(&version)
            .expect("same restored publisher bytes")
            .bytes(),
        pdf
    );
    replayed
        .prepare_source_texts()
        .expect("prepare original governing sources from the cold prefix");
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
