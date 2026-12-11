//! Offline whole-tape control. Copies a sealed tape, records a newly acquired source bundle,
//! records one production decision at the resulting later cut, then verifies it by a cold fold.
//! The original tape is never opened for writing. This executable has no order endpoint.

use std::fs;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use desk::Desk;
use desk::persistence::{prepare, recompute, verify_tape};
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeWriter};

fn process_rss_kib() -> Result<u64, String> {
    let status = fs::read_to_string("/proc/self/status")
        .map_err(|error| format!("read process status: {error}"))?;
    let (_, value) = status
        .lines()
        .filter_map(|line| line.split_once(':'))
        .find(|(field, _)| *field == "VmRSS")
        .ok_or("process status has no VmRSS field")?;
    let fields: Vec<_> = value.split_whitespace().collect();
    let [value, "kB"] = fields.as_slice() else {
        return Err("process VmRSS has an unknown quantity or unit".to_owned());
    };
    value
        .parse::<u64>()
        .map_err(|error| format!("parse process VmRSS: {error}"))
}

fn profile_stage(stage: &str, started: &Instant) {
    if std::env::var_os("SEMARB_ECONOMIC_PROFILE").is_none() {
        return;
    }
    let (rss_kib, rss_error) = match process_rss_kib() {
        Ok(value) => (Some(value), None),
        Err(reason) => (None, Some(reason)),
    };
    eprintln!(
        "{}",
        serde_json::json!({"offline_stage":stage,"elapsed_ms":started.elapsed().as_millis(),"rss_kib":rss_kib,"rss_error":rss_error})
    );
}

fn copy_archive(original: &Path, copy: &Path) -> Result<(), String> {
    fs::create_dir_all(copy).map_err(|e| format!("create archive copy: {e}"))?;
    for entry in fs::read_dir(original).map_err(|e| format!("read sealed archive: {e}"))? {
        let entry = entry.map_err(|e| e.to_string())?;
        let kind = entry.file_type().map_err(|e| e.to_string())?;
        let target = copy.join(entry.file_name());
        if kind.is_file() {
            fs::copy(entry.path(), target).map_err(|e| format!("copy sealed archive: {e}"))?;
        } else if kind.is_dir() {
            copy_archive(&entry.path(), &target)?;
        } else {
            return Err("sealed archive contains a non-file, non-directory entry".to_owned());
        }
    }
    Ok(())
}

fn append_original_acquisitions(
    writer: &TapeWriter,
    public_selection: Option<&str>,
    issuer_selection: Option<&str>,
) -> Result<usize, String> {
    let mut count = 0;
    if let Some(path) = public_selection {
        let selections: serde_json::Value = serde_json::from_slice(
            &fs::read(path).map_err(|error| format!("read original public selection: {error}"))?,
        )
        .map_err(|error| format!("parse original public selection: {error}"))?;
        let selections = selections
            .as_array()
            .filter(|rows| !rows.is_empty())
            .ok_or("original public selection must be a nonempty array")?;
        for selection in selections {
            let field = |name| {
                selection
                    .get(name)
                    .and_then(serde_json::Value::as_str)
                    .filter(|value| !value.is_empty())
                    .ok_or("original public selection lacks a named field")
            };
            let indices = selection
                .get("indices")
                .and_then(serde_json::Value::as_array)
                .filter(|indices| !indices.is_empty())
                .ok_or("original public selection lacks native entry indices")?
                .iter()
                .map(|value| {
                    usize::try_from(value.as_u64().ok_or("invalid native entry index")?)
                        .map_err(|_| "native entry index exceeds address space")
                })
                .collect::<Result<Vec<_>, _>>()?;
            let records = intake::archive::load_capture_entries(
                Path::new(field("manifest")?),
                field("origin")?,
                "",
                &[(field("path")?.to_owned(), field("channel")?.to_owned())],
                Some(&indices),
            )
            .map_err(|error| format!("load original public acquisition: {error}"))?;
            if records.len() != indices.len() {
                return Err(
                    "original acquisition identities do not match selected native entries"
                        .to_owned(),
                );
            }
            for record in records {
                writer
                    .append_with_class(record, StorageClass::Permanent)
                    .map_err(|error| format!("record original public acquisition: {error}"))?;
                count += 1;
            }
        }
    }
    if let Some(path) = issuer_selection {
        let selections: serde_json::Value = serde_json::from_slice(
            &fs::read(path).map_err(|error| format!("read original issuer selection: {error}"))?,
        )
        .map_err(|error| format!("parse original issuer selection: {error}"))?;
        for selection in selections
            .as_array()
            .filter(|rows| !rows.is_empty())
            .ok_or("original issuer selection must be a nonempty array")?
        {
            let field = |name| {
                selection
                    .get(name)
                    .and_then(serde_json::Value::as_str)
                    .filter(|value| !value.is_empty())
                    .ok_or("original issuer selection lacks a named field")
            };
            let payload = fs::read(field("path")?)
                .map_err(|error| format!("read original issuer receipt: {error}"))?;
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 0,
                        origin: field("origin")?.to_owned(),
                        channel: "issuer/gmail".to_owned(),
                        account: field("account")?.to_owned(),
                        direction: Direction::In,
                        kind: 200,
                        payload,
                    },
                    StorageClass::Permanent,
                )
                .map_err(|error| format!("record original issuer receipt: {error}"))?;
            count += 1;
        }
    }
    Ok(count)
}

fn run() -> Result<(), String> {
    let profile_started = Instant::now();
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (original, copy, sources, external_blobs, public_selection, issuer_selection) = match args.as_slice() {
        [original, copy, sources] => (original, copy, sources, None, None, None),
        [original, copy, sources, blobs] => (original, copy, sources, Some(blobs), None, None),
        [original, copy, sources, public, issuer] => (original, copy, sources, None, Some(public), Some(issuer)),
        [original, copy, sources, blobs, public, issuer] => (original, copy, sources, Some(blobs), Some(public), Some(issuer)),
        _ => return Err(
            "usage: economic_replay SEALED_TAPE NEW_COPY_DIRECTORY SOURCES_DIRECTORY [BLOB_DIRECTORY] [PUBLIC_CAPTURE_SELECTION_JSON ISSUER_RECEIPTS_JSON]".to_owned(),
        ),
    };
    let original = Path::new(original);
    let copy = Path::new(copy);
    if copy.exists() {
        return Err("copy directory must not already exist".to_owned());
    }
    let decision_path = PathBuf::from(format!("{}.decision.json", copy.display()));
    if decision_path.exists() {
        return Err("decision output must not already exist".to_owned());
    }
    copy_archive(original, copy)?;
    if let Some(path) = external_blobs {
        let target = copy.join(tape::blob::DEFAULT_BLOBS_SUBDIR);
        if target.exists() {
            return Err(
                "choose the tape's attached blob archive or an external archive, not both"
                    .to_owned(),
            );
        }
        copy_archive(Path::new(path), &target)?;
    }
    let writer = TapeWriter::open(copy, TapeConfig::unbounded()).map_err(|e| e.to_string())?;
    let original_cut = writer.next_seq().0;
    let bundle =
        intake::provenance::load_source_bundle(Path::new(sources)).map_err(|e| e.to_string())?;
    let bundle_records = bundle.frames.len();
    for source in bundle.frames {
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 0,
                    origin: source.origin,
                    channel: source.channel,
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: source.payload,
                },
                StorageClass::Permanent,
            )
            .map_err(|e| format!("record new source: {e}"))?;
    }
    let original_acquisitions = append_original_acquisitions(
        &writer,
        public_selection.map(String::as_str),
        issuer_selection.map(String::as_str),
    )?;
    writer.flush().map_err(|e| e.to_string())?;
    profile_stage("source_bundle_recorded", &profile_started);

    let fold_started = Instant::now();
    let mut live = Desk::open_view_only(copy).map_err(|e| e.to_string())?;
    live.catch_up().map_err(|e| e.to_string())?;
    live.fold_mut()
        .prepare_source_texts()
        .map_err(|e| e.to_string())?;
    if live.counts().decode_errors != 0 {
        return Err(format!(
            "source prefix has {} decode errors",
            live.counts().decode_errors
        ));
    }
    let fold_ms = fold_started.elapsed().as_millis();
    let records = live.counts().records;
    let listings = live.view().listings_iter().count();
    let books = live.view().books().len();
    if std::env::var_os("SEMARB_ECONOMIC_PROFILE").is_some() {
        eprintln!("{}", serde_json::json!({"listings":listings,"books":books,
            "native_accounts":live.view().accounts().len()}));
    }
    profile_stage("source_prefix_folded", &profile_started);
    let compile_started = Instant::now();
    let decision = recompute(live.view())?;
    profile_stage("decision_recomputed", &profile_started);
    let compile_ms = compile_started.elapsed().as_millis();
    let admitted = decision.admitted;
    let prepared = prepare(live.view(), &decision)?.archive_payload(&writer.blob_store())?;
    let Record::EconomicDecision { payload, .. } = &prepared.record else {
        return Err("prepared record is not an economic decision".to_owned());
    };
    let outcome_blob = tape::record::EconomicBlobRef::decode(payload).map_err(|e| e.to_string())?;
    profile_stage("decision_prepared", &profile_started);
    let receipt = writer
        .append_durable_with_deps(prepared.record, &prepared.dependencies)
        .map_err(|e| format!("record production decision: {e}"))?;
    profile_stage("decision_recorded", &profile_started);
    let mut file = BufWriter::new(fs::File::create(&decision_path).map_err(|e| e.to_string())?);
    decision.write_json(&mut file)?;
    file.flush().map_err(|e| e.to_string())?;
    drop(file);
    profile_stage("decision_exported", &profile_started);
    drop(decision);
    drop(live);
    writer
        .close("economic_replay_control")
        .map_err(|e| e.to_string())?;
    drop(writer);
    profile_stage("writer_closed_and_state_dropped", &profile_started);

    let replay_started = Instant::now();
    let replay = verify_tape(copy, None)?;
    profile_stage("cold_replay_complete", &profile_started);
    println!(
        "{}",
        serde_json::json!({
            "original_cut": original_cut,
            "new_source_records": bundle_records,
            "original_acquisitions": original_acquisitions,
            "records_at_decision": records,
            "listings": listings,
            "books": books,
            "decode_errors": 0,
            "decision_seq": receipt.seq.0,
            "outcome_blob_bytes": outcome_blob.bytes,
            "outcome_blob_sha256": tape::blob::digest_hex(&outcome_blob.sha256),
            "admitted": admitted,
            "fold_ms": fold_ms,
            "compile_and_check_ms": compile_ms,
            "cold_replay_ms": replay_started.elapsed().as_millis(),
            "replay": replay.to_json(),
        })
    );
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
