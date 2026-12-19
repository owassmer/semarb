//! Permanent read-only economic decision and forecast records, isolated from order admission.
//!
//! This endpoint records derived output and its retained evidence. It never treats the output as
//! market truth, validates no capital claim, and has no credentials or order-dispatch capability.
//! Deterministic replay re-runs the compiler at `cut` and compares the entire payload, including
//! exact witnesses and native source identities.

use std::fmt;
use std::io::{self, BufReader};
use std::sync::Arc;

use serde::de::{self, IgnoredAny, MapAccess, Visitor};
use serde::{Deserialize, Deserializer};
use serde_json::Value;
use tape::blob::{digest_hex, BlobStore};
use tape::record::{EconomicBlobRef, Record, Seq, ECONOMIC_BLOB_SCHEMA, ECONOMIC_INLINE_SCHEMA};
use tape::store::TapeWriter;
use tape::submission::{PendingSubmission, Submissions};

use crate::StopSignal;

pub(crate) mod grants;
use grants::Publication;

fn parse_hex_digest(hex: &str) -> Result<[u8; 32], String> {
    if hex.len() != 64 || !hex.is_ascii() {
        return Err("invalid_market_evidence_blob_digest".to_owned());
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16)
            .map_err(|_| "invalid_market_evidence_blob_digest".to_owned())?;
    }
    Ok(out)
}

fn market_evidence_blob(payload: &Value) -> Result<Option<EconomicBlobRef>, String> {
    let Some(blob) = payload
        .get("evidence")
        .and_then(|ev| ev.get("market"))
        .and_then(|market| market.get("blob"))
    else {
        return Ok(None);
    };
    let Some(obj) = blob.as_object() else {
        return Err("invalid_market_evidence_blob".to_owned());
    };
    let sha256 = obj
        .get("sha256")
        .and_then(Value::as_str)
        .ok_or_else(|| "invalid_market_evidence_blob_digest".to_owned())
        .and_then(parse_hex_digest)?;
    let bytes = obj
        .get("bytes")
        .and_then(Value::as_u64)
        .filter(|n| *n > 0)
        .ok_or_else(|| "invalid_market_evidence_blob_bytes".to_owned())?;
    Ok(Some(EconomicBlobRef { sha256, bytes }))
}

fn decode_request(bytes: &[u8], next: Seq) -> Result<(Record, Vec<Seq>, Option<EconomicBlobRef>), String> {
    let request: Value = serde_json::from_slice(bytes).map_err(|e| format!("invalid_json: {e}"))?;
    if request.get("kind").and_then(Value::as_str) != Some("economic_decision") {
        return Err("derived_record_endpoint_requires_economic_decision".to_owned());
    }
    let cut = request
        .get("cut")
        .and_then(Value::as_u64)
        .ok_or("missing_evidence_cut")?;
    if cut > next.0 {
        return Err("evidence_cut_not_recorded".to_owned());
    }
    let schema = request
        .get("schema")
        .and_then(Value::as_u64)
        .filter(|n| *n != 0)
        .ok_or("invalid_decision_schema")?;
    let schema = u16::try_from(schema).map_err(|_| "decision_schema_overflow")?;
    let mut market_blob = None;
    let payload = match schema {
        ECONOMIC_INLINE_SCHEMA => {
            let payload = request
                .get("decision")
                .filter(|v| v.is_object())
                .ok_or("missing_decision")?;
            if payload.get("cut").and_then(Value::as_u64) != Some(cut) {
                return Err("decision_cut_mismatch".to_owned());
            }
            market_blob = market_evidence_blob(payload)?;
            serde_json::to_vec(payload).map_err(|e| format!("encode_decision: {e}"))?
        }
        ECONOMIC_BLOB_SCHEMA => {
            if request.get("decision").is_some() {
                return Err("ambiguous_decision_payload".to_owned());
            }
            let blob = request
                .get("decision_blob")
                .filter(|value| value.is_object())
                .ok_or("missing_decision_blob")?;
            let raw_digest = blob
                .get("sha256")
                .and_then(Value::as_array)
                .filter(|bytes| bytes.len() == 32)
                .ok_or("invalid_decision_blob_digest")?;
            let mut sha256 = [0u8; 32];
            for (byte, value) in sha256.iter_mut().zip(raw_digest) {
                let value = value.as_u64().ok_or("invalid_decision_blob_digest_byte")?;
                *byte = u8::try_from(value).map_err(|_| "invalid_decision_blob_digest_byte")?;
            }
            let bytes = blob
                .get("bytes")
                .and_then(Value::as_u64)
                .filter(|bytes| *bytes > 0)
                .ok_or("invalid_decision_blob_bytes")?;
            EconomicBlobRef { sha256, bytes }.encode()
        }
        _ => return Err("unsupported_decision_schema".to_owned()),
    };
    let raw = request
        .get("evidence_seqs")
        .and_then(Value::as_array)
        .ok_or("missing_evidence_dependencies")?;
    let mut evidence = Vec::with_capacity(raw.len());
    for value in raw {
        let seq = value
            .as_u64()
            .filter(|n| *n < cut)
            .ok_or("invalid_evidence_dependency")?;
        evidence.push(Seq(seq));
    }
    evidence.sort_unstable();
    evidence.dedup();
    if cut > 0 && !evidence.contains(&Seq(cut - 1)) {
        evidence.push(Seq(cut - 1));
        evidence.sort_unstable();
    }
    Ok((
        Record::EconomicDecision {
            cut: Seq(cut),
            schema,
            payload,
        },
        evidence,
        market_blob,
    ))
}

/// The only field inspected in an archived derived payload is its exclusive evidence cut.
/// All other values are parsed without allocating a second decision graph; their exact bytes
/// remain in the immutable archive for the independent compiler/replay comparison.
struct DecisionCut(u64);

impl<'de> Deserialize<'de> for DecisionCut {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct CutVisitor;

        impl<'de> Visitor<'de> for CutVisitor {
            type Value = DecisionCut;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("an economic decision object with one integer cut")
            }

            fn visit_map<M>(self, mut fields: M) -> Result<Self::Value, M::Error>
            where
                M: MapAccess<'de>,
            {
                let mut cut = None;
                while let Some(field) = fields.next_key::<String>()? {
                    if field == "cut" {
                        if cut.is_some() {
                            return Err(de::Error::duplicate_field("cut"));
                        }
                        cut = Some(fields.next_value::<u64>()?);
                    } else {
                        fields.next_value::<IgnoredAny>()?;
                    }
                }
                cut.map(DecisionCut)
                    .ok_or_else(|| de::Error::missing_field("cut"))
            }
        }

        deserializer.deserialize_map(CutVisitor)
    }
}

fn blob_failure(reference: &EconomicBlobRef, stage: &str, kind: io::ErrorKind) -> String {
    format!(
        "decision_blob_unavailable: sha256={} expected_bytes={} stage={stage} reason={kind:?}",
        digest_hex(&reference.sha256),
        reference.bytes
    )
}

fn payload_json_failure(error: serde_json::Error) -> String {
    format!(
        "invalid_decision_blob_json: category={:?} line={} column={}",
        error.classify(),
        error.line(),
        error.column()
    )
}

fn verify_archived_cut(
    store: &BlobStore,
    reference: &EconomicBlobRef,
    expected_cut: Seq,
) -> Result<(), String> {
    let mut reader = store
        .reader(reference.sha256, reference.bytes)
        .map_err(|error| blob_failure(reference, "read", error.kind()))?;
    let cut = {
        let mut decoder = serde_json::Deserializer::from_reader(BufReader::new(&mut reader));
        let cut = DecisionCut::deserialize(&mut decoder).map_err(payload_json_failure)?;
        decoder.end().map_err(payload_json_failure)?;
        cut
    };
    reader
        .finish()
        .map_err(|error| blob_failure(reference, "parsed_content", error.kind()))?;
    if cut.0 != expected_cut.0 {
        return Err("decision_cut_mismatch".to_owned());
    }
    store
        .sync_verified(&reference.sha256, reference.bytes)
        .map_err(|error| blob_failure(reference, "sync", error.kind()))?;
    Ok(())
}

fn record_request(bytes: &[u8], writer: &TapeWriter, publication: &mut Publication) -> Result<Seq, String> {
    // Dispatch by kind, then parse the original bytes with the schema's duplicate-field
    // checks. Neither a forecast nor a decision is an order submission.
    #[derive(Deserialize)]
    struct Header {
        kind: String,
    }
    if serde_json::from_slice::<Header>(bytes)
        .map_err(|e| format!("invalid_json: {e}"))?
        .kind
        == "forecast"
    {
        let request: intake::forecast::Submission =
            serde_json::from_slice(bytes).map_err(|e| format!("invalid_forecast: {e}"))?;
        if request.schema != 1 {
            return Err("invalid_forecast_schema".into());
        }
        let reference = (request.sha256, request.bytes);
        let store = writer.blob_store();
        let forecast = intake::forecast::Manifest::load(&store, reference)?;
        forecast.validate(writer.next_seq(), tape::clock::now().wall_ns)?;
        store
            .sync_verified(&forecast.model_sha256, forecast.model_bytes)
            .map_err(|e| format!("forecast_model: {e}"))?;
        if let Some(fit) = &forecast.market {
            store
                .sync_verified(&fit.prior.sha256, fit.prior.bytes)
                .map_err(|e| format!("forecast_panel: {e}"))?;
        }
        if let Some(plan) = &forecast.observation {
            store
                .sync_verified(&plan.plan_sha256, plan.plan_bytes)
                .map_err(|e| format!("forecast_plan: {e}"))?;
        }
        if let Some(reader) = &forecast.reading {
            store
                .sync_verified(&reader.decision_id, reader.decision_bytes)
                .map_err(|e| format!("forecast_reading: {e}"))?;
        }
        // All immutable artifacts are durable before the recorder timestamps the WAL.
        store
            .sync_verified(&request.sha256, request.bytes)
            .map_err(|e| format!("forecast_manifest: {e}"))?;
        let env = writer
            .append_durable_with_prefix(forecast.record(reference), Seq(0))
            .map_err(|e| format!("forecast_wal: {e}"))?;
        forecast.validate(env.seq, env.stamp.wall_ns)?;
        return Ok(env.seq);
    }
    let (record, evidence, market_blob) = decode_request(bytes, writer.next_seq())?;
    if let Some(reference) = market_blob {
        writer
            .blob_store()
            .sync_verified(&reference.sha256, reference.bytes)
            .map_err(|error| blob_failure(&reference, "market_evidence_sync", error.kind()))?;
    }
    if let Record::EconomicDecision {
        cut,
        schema: ECONOMIC_BLOB_SCHEMA,
        payload,
    } = &record
    {
        let reference = EconomicBlobRef::decode(payload)
            .map_err(|_| "invalid_decision_blob_reference".to_owned())?;
        verify_archived_cut(&writer.blob_store(), &reference, *cut)?;
    }
    publication.record(writer, record, &evidence)
}

fn persist(pending: PendingSubmission, writer: &TapeWriter, publication: &mut Publication) {
    match record_request(&pending.payload, writer, publication) {
        Ok(seq) => {
            let _ = pending.reply(true, &format!("recorded:{}", seq.0));
        }
        Err(error) => {
            let _ = pending.reply(false, &error);
        }
    }
}

pub(crate) fn serve(
    submissions: Submissions,
    writer: Arc<TapeWriter>,
    stop: StopSignal,
    mut publication: Publication,
    preparation: Option<crate::orders::prepare::Context>,
) {
    // classified(measured_machine): four concurrent custody-prepare workers let disjoint venues prepare grants in parallel without head-of-line queuing
    const PREPARE_WORKERS: usize = 4;
    // classified(measured_machine): bounded queue for concurrent per-scope prepare_grant requests across active islands
    const PREPARE_QUEUE: usize = 16;
    let (tx, rx) = std::sync::mpsc::sync_channel::<PendingSubmission>(PREPARE_QUEUE);
    let rx = Arc::new(std::sync::Mutex::new(rx));
    let mut workers = Vec::new();
    if let Some(root_ctx) = preparation {
        for idx in 0..PREPARE_WORKERS {
            let mut context = root_ctx.fork();
            let grants = publication.grants.clone();
            let tape = writer.clone();
            let rx = Arc::clone(&rx);
            if let Ok(handle) = std::thread::Builder::new()
                .name(format!("custody-prepare-{idx}"))
                .spawn(move || {
                    loop {
                        let pending = {
                            let Ok(guard) = rx.lock() else { break };
                            match guard.recv() {
                                Ok(p) => p,
                                Err(_) => break,
                            }
                        };
                        let result = serde_json::from_slice(&pending.payload)
                            .map_err(|_| "malformed_grant_preparation".to_owned())
                            .and_then(|request| context.prepare(&tape, &grants, request))
                            .and_then(|reply| serde_json::to_string(&reply).map_err(|err| err.to_string()));
                        match result {
                            Ok(body) => { let _ = pending.reply(true, &body); }
                            Err(reason) => { let _ = pending.reply(false, &reason); }
                        }
                    }
                })
            {
                workers.push(handle);
            }
        }
    }
    #[derive(Deserialize)]
    struct Header {
        kind: String,
        #[serde(default)]
        scope: String,
    }
    let result = crate::orders::serve_records(submissions, &stop, |pending| {
        let header = serde_json::from_slice::<Header>(&pending.payload);
        if matches!(&header, Ok(h) if h.kind == "policy_cursor") {
            let scope = match &header {
                Ok(h) => h.scope.as_str(),
                Err(_) => "",
            };
            match serde_json::to_string(&publication.cursor_for(scope)) {
                Ok(body) => { let _ = pending.reply(true, &body); }
                Err(error) => { let _ = pending.reply(false, &error.to_string()); }
            }
        } else if matches!(&header, Ok(h) if h.kind == "latest_issuance") {
            match serde_json::to_string(&publication.latest_issuance()) {
                Ok(body) => { let _ = pending.reply(true, &body); }
                Err(error) => { let _ = pending.reply(false, &error.to_string()); }
            }
        } else if matches!(header, Ok(h) if h.kind == "prepare_grant") {
            if let Err(error) = tx.try_send(pending) {
                let pending = match error {
                    std::sync::mpsc::TrySendError::Full(p) | std::sync::mpsc::TrySendError::Disconnected(p) => p,
                };
                let _ = pending.reply(false, "custody_preparation_unavailable");
            }
        } else {
            persist(pending, &writer, &mut publication);
        }
    });
    if let Err(error) = result {
        eprintln!("decision records: {error}");
        stop.trigger("decision_record_failed");
    }
    drop(tx);
    for handle in workers {
        let _ = handle.join();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::fs;
    use std::path::PathBuf;
    use tape::store::{TapeConfig, TapeReader};

    fn persist_request(bytes: &[u8], writer: &TapeWriter) -> Result<Seq, String> {
        record_request(bytes, writer, &mut Publication::new(None, intake::execution::PolicyOwner { tape: [0; 32], epoch: 0, run: 0 }))
    }

    fn blob_request(reference: EconomicBlobRef, cut: u64) -> Value {
        json!({
            "kind": "economic_decision",
            "schema": ECONOMIC_BLOB_SCHEMA,
            "cut": cut,
            "evidence_seqs": [],
            "decision_blob": {"sha256": reference.sha256, "bytes": reference.bytes}
        })
    }

    fn writer_with_prefix(label: &str) -> (PathBuf, TapeWriter) {
        let root = std::env::temp_dir().join(format!(
            "semarb-decision-{label}-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let writer = TapeWriter::open(
            &root.join("tape"),
            TapeConfig::unbounded().with_blob_dir(root.join("decision-blobs")),
        )
        .expect("writer with a separate archive");
        writer
            .append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: "test".to_owned(),
                binary_sha256: [1; 32],
            })
            .expect("record an evidence prefix");
        (root, writer)
    }

    fn archive_payload(writer: &TapeWriter, payload: &[u8]) -> EconomicBlobRef {
        EconomicBlobRef {
            sha256: writer.blob_store().put(payload).expect("original payload"),
            bytes: u64::try_from(payload.len()).expect("payload length"),
        }
    }

    #[test]
    fn record_endpoint_accepts_prior_cut_and_refuses_orders_or_future_evidence() {
        let valid = json!({"kind":"economic_decision","schema":1,"cut":7,
            "evidence_seqs":[2,6,2],"decision":{"cut":7,"lower":"1/3","upper":"2/3"}});
        let bytes = serde_json::to_vec(&valid).expect("request");
        let (_, dependencies, _) = decode_request(&bytes, Seq(9)).expect("record");
        assert_eq!(dependencies, vec![Seq(2), Seq(6)]);
        for mutation in [
            json!({"kind":"order","schema":1,"cut":7,"evidence_seqs":[],"decision":{"cut":7}}),
            json!({"kind":"economic_decision","schema":1,"cut":10,"evidence_seqs":[],"decision":{"cut":10}}),
            json!({"kind":"economic_decision","schema":1,"cut":7,"evidence_seqs":[8],"decision":{"cut":7}}),
            json!({"kind":"economic_decision","schema":1,"cut":7,"evidence_seqs":[],"decision":{"cut":6}}),
        ] {
            assert!(
                decode_request(&serde_json::to_vec(&mutation).expect("mutation"), Seq(9)).is_err()
            );
        }
    }

    #[test]
    fn blob_request_preserves_full_length_and_rejects_invalid_reference_or_evidence() {
        let reference = EconomicBlobRef {
            sha256: [17; 32],
            bytes: u64::try_from(tape::record::MAX_ENVELOPE_BYTES).expect("record bound") + 1,
        };
        let mut request = blob_request(reference, 7);
        request["evidence_seqs"] = json!([2, 2]);
        let (record, dependencies, _) = decode_request(
            &serde_json::to_vec(&request).expect("reference request"),
            Seq(9),
        )
        .expect("a compact reference does not cap the complete archived payload");
        assert_eq!(dependencies, vec![Seq(2), Seq(6)]);
        let Record::EconomicDecision {
            cut,
            schema,
            payload,
        } = record
        else {
            panic!("derived record");
        };
        assert_eq!(cut, Seq(7));
        assert_eq!(schema, ECONOMIC_BLOB_SCHEMA);
        assert_eq!(payload.len(), 40);
        assert_eq!(
            EconomicBlobRef::decode(&payload).expect("reference"),
            reference
        );

        let mut short_digest = request.clone();
        short_digest["decision_blob"]["sha256"] = json!(vec![17; 31]);
        let mut long_digest = request.clone();
        long_digest["decision_blob"]["sha256"] = json!(vec![17; 33]);
        let mut invalid_byte = request.clone();
        invalid_byte["decision_blob"]["sha256"][0] = json!(256);
        let mut invalid_length = request.clone();
        invalid_length["decision_blob"]["bytes"] = json!(-1);
        let mut absent_length = request.clone();
        absent_length["decision_blob"]
            .as_object_mut()
            .expect("reference object")
            .remove("bytes");
        let mut mixed_payload = request.clone();
        mixed_payload["decision"] = json!({"cut":7});
        let mut future_cut = request.clone();
        future_cut["cut"] = json!(10);
        let mut future_dependency = request.clone();
        future_dependency["evidence_seqs"] = json!([7]);
        let mut unsupported = request;
        unsupported["schema"] = json!(3);
        for (invalid, expected) in [
            (short_digest, "invalid_decision_blob_digest"),
            (long_digest, "invalid_decision_blob_digest"),
            (invalid_byte, "invalid_decision_blob_digest_byte"),
            (invalid_length, "invalid_decision_blob_bytes"),
            (absent_length, "invalid_decision_blob_bytes"),
            (mixed_payload, "ambiguous_decision_payload"),
            (future_cut, "evidence_cut_not_recorded"),
            (future_dependency, "invalid_evidence_dependency"),
            (unsupported, "unsupported_decision_schema"),
        ] {
            assert_eq!(
                decode_request(&serde_json::to_vec(&invalid).expect("request"), Seq(9))
                    .expect_err("invalid reference must be refused"),
                expected
            );
        }
    }

    #[test]
    fn blob_submission_syncs_original_bytes_before_recording_exact_reference() {
        let (root, writer) = writer_with_prefix("original");
        let payload =
            b"{ \"cut\":1, \"unknown\":[{\"cut\":99},\"1/3\",true], \"text\":\"\\u0061\" }\n";
        let reference = archive_payload(&writer, payload);
        let request = serde_json::to_vec(&blob_request(reference, 1)).expect("request");
        let receipt = persist_request(&request, &writer).expect("durable reference receipt");
        assert_eq!(receipt, Seq(1));
        assert_eq!(
            writer
                .blob_store()
                .get_verified(&reference.sha256)
                .expect("unchanged original payload"),
            payload
        );
        let mut reader = TapeReader::open(&root.join("tape")).expect("cold reader");
        assert_eq!(
            reader.read_next().expect("prefix").expect("prefix").seq,
            Seq(0)
        );
        let recorded = reader
            .read_next()
            .expect("read decision")
            .expect("durable decision");
        assert_eq!(recorded.seq, receipt);
        assert_eq!(
            recorded.record,
            Record::EconomicDecision {
                cut: Seq(1),
                schema: ECONOMIC_BLOB_SCHEMA,
                payload: reference.encode()
            }
        );
        drop(reader);
        drop(writer);
        fs::remove_dir_all(root).expect("remove test archive");
    }

    #[test]
    fn blob_submission_rejects_missing_corrupt_or_wrong_length_payload_without_a_record() {
        let (root, writer) = writer_with_prefix("integrity");
        let payload = br#"{"cut":1,"witness":"1/3"}"#;
        let reference = archive_payload(&writer, payload);
        let request = serde_json::to_vec(&blob_request(reference, 1)).expect("request");
        let store = writer.blob_store();
        let path = store.path_for(&reference.sha256);
        fs::remove_file(&path).expect("remove payload");
        assert_eq!(
            persist_request(&request, &writer).expect_err("missing original bytes"),
            blob_failure(&reference, "read", io::ErrorKind::NotFound)
        );
        assert_eq!(writer.next_seq(), Seq(1));
        let mut corrupt = payload.to_vec();
        let index = corrupt
            .iter()
            .position(|byte| *byte == b'3')
            .expect("denominator");
        corrupt[index] = b'4';
        fs::write(&path, &corrupt).expect("same-length valid JSON corruption");
        assert_eq!(fs::metadata(&path).expect("payload").len(), reference.bytes);
        assert_eq!(
            persist_request(&request, &writer).expect_err("wrong original content"),
            blob_failure(&reference, "parsed_content", io::ErrorKind::InvalidData)
        );
        assert_eq!(writer.next_seq(), Seq(1));
        assert_eq!(
            store.put(payload).expect("restore original"),
            reference.sha256
        );
        let wrong_length = EconomicBlobRef {
            bytes: reference.bytes + 1,
            ..reference
        };
        let request = serde_json::to_vec(&blob_request(wrong_length, 1)).expect("request");
        assert_eq!(
            persist_request(&request, &writer).expect_err("wrong declared length"),
            blob_failure(&wrong_length, "read", io::ErrorKind::InvalidData)
        );
        assert_eq!(writer.next_seq(), Seq(1));
        drop(writer);
        fs::remove_dir_all(root).expect("remove test archive");
    }

    #[test]
    fn blob_submission_requires_one_matching_top_level_cut_and_complete_json() {
        let (root, writer) = writer_with_prefix("cut");
        for payload in [
            br#"{"cut":1,"cut":1}"#.as_slice(),
            br#"{"nested":{"cut":1}}"#.as_slice(),
            br#"{"cut":1.5}"#.as_slice(),
            br#"[{"cut":1}]"#.as_slice(),
            br#"{"cut":1} {"cut":1}"#.as_slice(),
        ] {
            let reference = archive_payload(&writer, payload);
            let request = serde_json::to_vec(&blob_request(reference, 1)).expect("request");
            let error = persist_request(&request, &writer).expect_err("invalid complete payload");
            assert_eq!(
                error.split_once(':').map(|(kind, _)| kind),
                Some("invalid_decision_blob_json")
            );
            assert_eq!(writer.next_seq(), Seq(1));
        }
        let reference = archive_payload(&writer, br#"{"cut":0,"witness":"1/3"}"#);
        let request = serde_json::to_vec(&blob_request(reference, 1)).expect("request");
        assert_eq!(
            persist_request(&request, &writer).expect_err("inner and header cut differ"),
            "decision_cut_mismatch"
        );
        assert_eq!(writer.next_seq(), Seq(1));
        drop(writer);
        fs::remove_dir_all(root).expect("remove test archive");
    }

    #[test]
    fn inline_decision_with_market_evidence_blob_verifies_blob_and_rejects_missing_or_corrupt() {
        let (root, writer) = writer_with_prefix("market_blob");
        let market_payload = br#"{"run":7,"begin":0,"end":1,"wall_ns":10,"monotonic_ns":10,"observations":"","last_receipt":null,"schedule":[],"gaps":[]}"#;
        let reference = archive_payload(&writer, market_payload);
        let inline_req = |sha_hex: String, bytes: u64| {
            serde_json::to_vec(&serde_json::json!({
                "kind": "economic_decision",
                "cut": 1,
                "schema": ECONOMIC_INLINE_SCHEMA,
                "evidence_seqs": [],
                "decision": {
                    "cut": 1,
                    "evidence": {
                        "market": {
                            "run": 7,
                            "monotonic_ns": 10,
                            "wall_ns": 10,
                            "blob": { "sha256": sha_hex, "bytes": bytes }
                        }
                    }
                }
            }))
            .expect("inline req")
        };
        // Adversarial: wrong length is rejected before appending to WAL.
        let bad_len = inline_req(digest_hex(&reference.sha256), reference.bytes + 1);
        assert!(persist_request(&bad_len, &writer).is_err());
        assert_eq!(writer.next_seq(), Seq(1));
        // Adversarial: missing blob digest is rejected before appending to WAL.
        let missing = inline_req(digest_hex(&[0xAB; 32]), reference.bytes);
        assert!(persist_request(&missing, &writer).is_err());
        assert_eq!(writer.next_seq(), Seq(1));
        // Positive: verified market evidence blob persists cleanly.
        let good = inline_req(digest_hex(&reference.sha256), reference.bytes);
        assert_eq!(persist_request(&good, &writer).expect("persist market blob ref"), Seq(1));
        drop(writer);
        fs::remove_dir_all(root).expect("remove test archive");
    }
}
