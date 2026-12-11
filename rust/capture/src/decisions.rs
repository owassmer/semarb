//! Permanent read-only economic decision records, isolated from order admission.
//!
//! This endpoint records derived output and its retained evidence. It never treats the output as
//! market truth, validates no capital claim, and has no credentials or order-dispatch capability.
//! Deterministic replay re-runs the compiler at `cut` and compares the entire payload, including
//! exact witnesses and native source identities.

use std::sync::Arc;
use std::time::Duration;

use serde_json::Value;
use tape::record::{Record, Seq};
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
    let payload = request
        .get("decision")
        .filter(|v| v.is_object())
        .ok_or("missing_decision")?;
    if payload.get("cut").and_then(Value::as_u64) != Some(cut) {
        return Err("decision_cut_mismatch".to_owned());
    }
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
    let payload = serde_json::to_vec(payload).map_err(|e| format!("encode_decision: {e}"))?;
    Ok((
        Record::EconomicDecision {
            cut: Seq(cut),
            schema,
            payload,
        },
        evidence,
    ))
}

fn persist(pending: PendingSubmission, writer: &TapeWriter) {
    let (record, evidence) = match decode_request(&pending.payload, writer.next_seq()) {
        Ok(value) => value,
        Err(error) => {
            let _ = pending.reply(false, &error);
            return;
        }
    };
    match writer.append_durable_with_deps(record, &evidence) {
        Ok(envelope) => {
            let _ = pending.reply(true, &format!("recorded:{}", envelope.seq.0));
        }
        Err(error) => {
            let _ = pending.reply(false, &format!("decision_wal_failed:{error}"));
        }
    }
}

pub fn serve(submissions: Submissions, writer: Arc<TapeWriter>, stop: StopSignal) {
    while !stop.is_stopped() {
        match submissions.try_accept() {
            Ok(Some(pending)) => persist(pending, &writer),
            Ok(None) => stop.sleep_interruptible(Duration::from_millis(5)),
            Err(_) => stop.sleep_interruptible(Duration::from_millis(10)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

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
}
