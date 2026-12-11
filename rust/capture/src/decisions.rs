//! Permanent read-only economic decision records, isolated from order admission.
//!
//! This endpoint records derived output and its retained evidence. It never treats the output as
//! market truth, validates no capital claim, and has no credentials or order-dispatch capability.
//! Deterministic replay re-runs the compiler at `cut` and compares the entire payload, including
//! exact witnesses and native source identities.

use std::fmt;
use std::io::{self, BufReader};
use std::sync::Arc;
use std::time::Duration;

use serde::de::{self, IgnoredAny, MapAccess, Visitor};
use serde::{Deserialize, Deserializer};
use serde_json::Value;
use tape::blob::{digest_hex, BlobStore};
use tape::decision_custody::{DecisionCustody, ENTROPY_CHUNK_BYTES};
use tape::record::{EconomicBlobRef, Record, Seq, ECONOMIC_BLOB_SCHEMA, ECONOMIC_INLINE_SCHEMA};
use tape::store::TapeWriter;
use tape::submission::{PendingSubmission, Submissions};

use crate::StopSignal;

fn decode_request(bytes: &[u8], next: Seq) -> Result<(Record, Vec<Seq>), String> {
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
    let payload = match schema {
        ECONOMIC_INLINE_SCHEMA => {
            let payload = request
                .get("decision")
                .filter(|v| v.is_object())
                .ok_or("missing_decision")?;
            if payload.get("cut").and_then(Value::as_u64) != Some(cut) {
                return Err("decision_cut_mismatch".to_owned());
            }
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

fn persist_request(bytes: &[u8], writer: &TapeWriter) -> Result<Seq, String> {
    let (record, evidence) = decode_request(bytes, writer.next_seq())?;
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
    writer
        .append_durable_with_deps(record, &evidence)
        .map(|envelope| envelope.seq)
        .map_err(|error| format!("decision_wal_failed:{:?}", error.kind()))
}

#[derive(Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
enum CustodyRequest {
    #[serde(rename = "decision_entropy")]
    Entropy {
        cut: u64,
        context_sha256: [u8; 32],
        offset: u64,
        bytes: usize,
    },
    #[serde(rename = "policy_commitment")]
    Commitment {
        cut: u64,
        decision_seq: u64,
        decision_sha256: [u8; 32],
        native_bodies_sha256: [u8; 32],
    },
}

fn custody_request<F>(request: CustodyRequest, writer: &TapeWriter,
    custody: &mut DecisionCustody, mut random: F) -> Result<String, String>
where F: FnMut(&mut [u8]) -> Result<(), String> {
    match request {
        CustodyRequest::Entropy { cut, context_sha256, offset, bytes } => {
            if cut > writer.next_seq().0 || bytes == 0 || bytes > ENTROPY_CHUNK_BYTES {
                return Err("entropy request has a future cut or invalid transport chunk".to_owned());
            }
            let offset = usize::try_from(offset).map_err(|_| "entropy offset exceeds address space")?;
            let end = offset.checked_add(bytes).ok_or("entropy range exceeds address space")?;
            let retained = custody.entropy(Seq(cut), &context_sha256)?.len();
            if offset > retained {
                return Err("entropy request cannot skip the original byte stream".to_owned());
            }
            if end > retained {
                let mut additional = vec![0u8; end - retained];
                random(&mut additional)?;
                let record = Record::DecisionEntropy {
                    cut: Seq(cut), context_sha256,
                    offset: u64::try_from(retained).map_err(|_| "entropy length exceeds u64")?,
                    bytes: additional,
                };
                let envelope = writer.append_durable(record)
                    .map_err(|error| format!("entropy custody write: {error}"))?;
                custody.observe(envelope.seq, &envelope.record)?;
            }
            let retained = custody.entropy(Seq(cut), &context_sha256)?;
            serde_json::to_string(&serde_json::json!({
                "kind":"decision_entropy", "cut":cut, "context_sha256":context_sha256,
                "offset":offset, "bytes":&retained[offset..end]
            })).map_err(|error| error.to_string())
        }
        CustodyRequest::Commitment { cut, decision_seq, decision_sha256, native_bodies_sha256 } => {
            if custody.economic_cut(Seq(decision_seq)) != Some(Seq(cut)) {
                return Err("policy commitment requires its original recorded economic decision".to_owned());
            }
            if let Some(original) = custody.commitment(&decision_sha256) {
                if original.cut != Seq(cut) || original.native_bodies_sha256 != native_bodies_sha256 {
                    return Err("the economic decision already committed a different native plan".to_owned());
                }
                return Ok(format!("committed:{}", original.sequence.0));
            }
            let envelope = writer.append_durable(Record::PolicyCommitment {
                cut: Seq(cut), decision_seq: Seq(decision_seq),
                decision_sha256, native_bodies_sha256,
            }).map_err(|error| format!("policy commitment write: {error}"))?;
            custody.observe(envelope.seq, &envelope.record)?;
            Ok(format!("committed:{}", envelope.seq.0))
        }
    }
}

fn process_request(bytes: &[u8], writer: &TapeWriter, custody: &mut DecisionCustody) -> Result<String, String> {
    let request: Value = serde_json::from_slice(bytes).map_err(|error| format!("invalid custody request: {error}"))?;
    if request.get("kind").and_then(Value::as_str) == Some("economic_decision") {
        let (record, _) = decode_request(bytes, writer.next_seq())?;
        let sequence = persist_request(bytes, writer)?;
        custody.observe(sequence, &record)?;
        Ok(format!("recorded:{}", sequence.0))
    } else {
        let request = serde_json::from_value(request).map_err(|error| format!("invalid custody request: {error}"))?;
        custody_request(request, writer, custody, |output| {
            getrandom::fill(output).map_err(|error| format!("operating-system entropy: {error}"))
        })
    }
}

fn persist(pending: PendingSubmission, writer: &TapeWriter, custody: &mut DecisionCustody) {
    match process_request(&pending.payload, writer, custody) {
        Ok(receipt) => {
            let _ = pending.reply(true, &receipt);
        }
        Err(error) => {
            let _ = pending.reply(false, &error);
        }
    }
}

pub fn serve(submissions: Submissions, writer: Arc<TapeWriter>, stop: StopSignal) {
    let mut custody = match DecisionCustody::open(&writer.directory()) {
        Ok(custody) => custody,
        Err(error) => {
            eprintln!("decision custody recovery failed: {error}");
            stop.trigger("decision_custody_recovery_failed");
            return;
        }
    };
    while !stop.is_stopped() {
        match submissions.try_accept() {
            Ok(Some(pending)) => persist(pending, &writer, &mut custody),
            Ok(None) => stop.sleep_interruptible(Duration::from_millis(5)),
            Err(_) => stop.sleep_interruptible(Duration::from_millis(10)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::fs;
    use std::path::PathBuf;
    use tape::store::{TapeConfig, TapeReader};

    fn entropy_request(cut: u64, offset: u64, bytes: usize) -> CustodyRequest {
        CustodyRequest::Entropy { cut, context_sha256: [71; 32], offset, bytes }
    }

    #[test]
    fn durable_entropy_survives_a_lost_reply_and_cold_restart_without_a_new_draw() {
        let (root, writer) = writer_with_prefix("entropy-restart");
        let directory = root.join("tape");
        let mut custody = DecisionCustody::open(&directory).expect("original permanent prefix");
        // The first caller loses its reply after the exact bytes are already durable.
        let _lost = custody_request(entropy_request(1, 0, 3), &writer, &mut custody, |bytes| {
            bytes.copy_from_slice(&[255, 1, 37]); Ok(())
        }).expect("append before returning bytes");
        let after_draw = writer.next_seq();
        let mut cold = DecisionCustody::open(&directory).expect("cold reconstruction");
        let repeated = custody_request(entropy_request(1, 0, 2), &writer, &mut cold,
            |_| panic!("reconstruction cannot reroll the retained prefix"))
            .expect("original draw survives");
        let repeated: Value = serde_json::from_str(&repeated).expect("receipt");
        assert_eq!(repeated["bytes"], json!([255, 1]));
        assert_eq!(writer.next_seq(), after_draw);
        let extended = custody_request(entropy_request(1, 1, 4), &writer, &mut cold, |bytes| {
            bytes.copy_from_slice(&[8, 9]); Ok(())
        }).expect("extend only the unseen suffix");
        let extended: Value = serde_json::from_str(&extended).expect("receipt");
        assert_eq!(extended["bytes"], json!([1, 37, 8, 9]));
        let before_refusal = writer.next_seq();
        for request in [entropy_request(1, 6, 1), entropy_request(0, 0, 1)] {
            assert!(custody_request(request, &writer, &mut cold,
                |_| panic!("invalid context/range must not acquire randomness")).is_err());
        }
        assert_eq!(writer.next_seq(), before_refusal);
        let original = DecisionCustody::open(&directory).expect("entire durable stream");
        assert_eq!(original.entropy(Seq(1), &[71; 32]).unwrap(), &[255, 1, 37, 8, 9]);
        drop(writer);
        fs::remove_dir_all(root).expect("remove original control tape");
    }

    #[test]
    fn native_plan_commitment_survives_restart_and_refuses_changed_wire_bodies() {
        let (root, writer) = writer_with_prefix("commitment-restart");
        let directory = root.join("tape");
        let mut custody = DecisionCustody::open(&directory).unwrap();
        let economic = json!({"kind":"economic_decision", "schema":1, "cut":1,
            "evidence_seqs":[0], "decision":{"cut":1,"policy_entropy":{"bytes":[]}}});
        let receipt = process_request(&serde_json::to_vec(&economic).unwrap(), &writer, &mut custody)
            .expect("original economic record");
        assert_eq!(receipt, "recorded:1");
        let request = || CustodyRequest::Commitment { cut:1, decision_seq:1,
            decision_sha256:[2;32], native_bodies_sha256:[3;32] };
        let committed = custody_request(request(), &writer, &mut custody,
            |_| panic!("committing a complete plan does not draw again"))
            .expect("durable exact plan");
        assert_eq!(committed,"committed:2");
        let mut cold = DecisionCustody::open(&directory).unwrap();
        assert_eq!(custody_request(request(), &writer, &mut cold,
            |_| panic!("idempotent commitment draws nothing")).unwrap(), committed);
        let before = writer.next_seq();
        let changed = CustodyRequest::Commitment { cut:1, decision_seq:1,
            decision_sha256:[2;32], native_bodies_sha256:[4;32] };
        assert!(custody_request(changed, &writer, &mut cold, |_| unreachable!()).is_err());
        let absent = CustodyRequest::Commitment { cut:1, decision_seq:0,
            decision_sha256:[5;32], native_bodies_sha256:[3;32] };
        assert!(custody_request(absent, &writer, &mut cold, |_| unreachable!()).is_err());
        assert_eq!(writer.next_seq(), before);
        drop(writer);
        fs::remove_dir_all(root).expect("remove original control tape");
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
        let (_, dependencies) = decode_request(&bytes, Seq(9)).expect("record");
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
        let (record, dependencies) = decode_request(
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
}
