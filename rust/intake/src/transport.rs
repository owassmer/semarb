//! Private order transport observations. A write is not an acknowledgement and
//! neither constitutes a fill, release, or admissible predictive input.
use serde::{Deserialize, Deserializer, Serialize};
use tape::record::{Direction, Envelope, Record};

pub const CHANNEL: &str = "order/transport";
const SCHEMA: u16 = 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum WriteOutcome {
    Flushed,
    Error,
}

/// TCP payload range including TLS framing. Kernel software time is on
/// CLOCK_REALTIME. A raw device timestamp has its own, uncalibrated clock.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Transmission {
    pub connection: u64,
    pub first: u64,
    pub last: u64,
    pub software_wall_ns: Option<u64>,
    pub hardware_raw_ns: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Receipt {
    pub schema: u16,
    pub intent_seq: u64,
    pub run_id: u64,
    pub origin: String,
    pub account: String,
    pub client_order_id: String,
    pub write_start_monotonic_ns: u64,
    pub write_end_monotonic_ns: u64,
    pub write_outcome: WriteOutcome,
    /// Absent for paths with no TCP byte witness, including forwarded Unix writes.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub transmission: Option<Transmission>,
    /// Explicit null if no complete corresponding response was observed.
    #[serde(deserialize_with = "response")]
    pub response_monotonic_ns: Option<u64>,
}

// An ordinary serde Option silently accepts a missing field as if it were null.
fn response<'de, D: Deserializer<'de>>(d: D) -> Result<Option<u64>, D::Error> {
    Option::deserialize(d)
}

impl Receipt {
    fn validate(&self) -> Result<(), String> {
        if self.schema != SCHEMA
            || self.run_id == 0
            || self.origin.is_empty()
            || self.account.is_empty()
            || self.client_order_id.is_empty()
        {
            return Err("invalid order transport schema or identity".into());
        }
        if self.transmission.as_ref().is_some_and(|tx| {
            tx.first > tx.last || tx.software_wall_ns == Some(0) || tx.hardware_raw_ns == Some(0)
        }) {
            return Err("invalid TCP byte witness".into());
        }
        if self.write_start_monotonic_ns > self.write_end_monotonic_ns
            || self.response_monotonic_ns.is_some_and(|t| {
                self.write_outcome != WriteOutcome::Flushed || t < self.write_end_monotonic_ns
            })
        {
            return Err("inconsistent order transport clocks or outcome".into());
        }
        Ok(())
    }

    pub fn into_frame(self) -> Result<Record, String> {
        self.validate()?;
        let payload = serde_json::to_vec(&self).map_err(|e| e.to_string())?;
        Ok(Record::Frame {
            stream_id: 0,
            origin: "capture".to_owned(),
            channel: CHANNEL.to_owned(),
            account: self.account,
            direction: Direction::In,
            kind: SCHEMA,
            payload,
        })
    }
}

/// Validates local shape and chronology. The execution journal separately checks
/// the referenced WAL identity and Began run against the ordered physical tape.
pub fn decode(env: &Envelope) -> Result<Receipt, String> {
    let Record::Frame {
        stream_id: 0,
        account,
        direction: Direction::In,
        kind: SCHEMA,
        payload,
        ..
    } = &env.record
    else {
        return Err("invalid order transport frame".into());
    };
    // Which frame is a transport receipt is the caller's to establish: the fold does, from the
    // reader the run's declaration binds the frame's channel to.
    if payload.iter().find(|b| !b.is_ascii_whitespace()) != Some(&b'{') {
        return Err("expected capture order transport object".into());
    }
    let r: Receipt = serde_json::from_slice(payload).map_err(|e| e.to_string())?;
    r.validate()?;
    if &r.account != account
        || r.intent_seq >= env.seq.0
        || r.write_end_monotonic_ns > env.stamp.monotonic_ns
        || r.response_monotonic_ns
            .is_some_and(|t| t > env.stamp.monotonic_ns)
    {
        return Err("order transport receipt conflicts with its envelope".into());
    }
    Ok(r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use tape::{clock::Stamp, record::Seq};

    fn receipt() -> Receipt {
        Receipt {
            schema: 1,
            intent_seq: 3,
            run_id: 7,
            origin: "venue".into(),
            account: "account".into(),
            client_order_id: "test-order".into(),
            transmission: None,
            write_start_monotonic_ns: 20,
            write_end_monotonic_ns: 25,
            write_outcome: WriteOutcome::Flushed,
            response_monotonic_ns: Some(28),
        }
    }

    fn envelope(record: Record) -> Envelope {
        Envelope {
            seq: Seq(5),
            stamp: Stamp {
                wall_ns: 100,
                monotonic_ns: 30,
            },
            record,
        }
    }

    #[test]
    fn transport_advances_without_event_or_prediction() {
        for (write_outcome, response_monotonic_ns) in [
            (WriteOutcome::Flushed, Some(28)),
            (WriteOutcome::Flushed, None),
            (WriteOutcome::Error, None),
        ] {
            let r = Receipt {
                write_outcome,
                response_monotonic_ns,
                ..receipt()
            };
            let env = envelope(r.clone().into_frame().expect("frame"));
            assert_eq!(decode(&env).expect("receipt"), r);
            let mut fold = crate::Fold::declared().expect("checked-in declarations");
            let out = fold.take(&env);
            assert!(
                out.decode_error.is_none()
                    && out.events.is_empty()
                    && out.forecast_receipt.is_none()
            );
            assert_eq!(fold.view().cut_u64(), env.seq.0 + 1);
        }
    }

    #[test]
    fn rejects_malformed_private_receipts_even_when_projected() {
        let valid = receipt().into_frame().expect("frame");
        let mut bad = Vec::new();
        let mut json = serde_json::to_value(receipt()).expect("json");
        let mut missing = json.clone();
        missing
            .as_object_mut()
            .expect("object")
            .remove("response_monotonic_ns");
        let mut docs = vec![missing, serde_json::json!([])];
        for (field, value) in [
            ("schema", serde_json::json!(2)),
            ("intent_seq", serde_json::json!(5)),
            ("run_id", serde_json::json!(0)),
            ("origin", serde_json::json!("")),
            ("account", serde_json::json!("other")),
            ("client_order_id", serde_json::json!("")),
            ("write_start_monotonic_ns", serde_json::json!(26)),
            ("write_end_monotonic_ns", serde_json::json!(31)),
            ("write_outcome", serde_json::json!("error")),
            ("response_monotonic_ns", serde_json::json!(24)),
            ("response_monotonic_ns", serde_json::json!(31)),
            ("body", serde_json::json!("not permitted")),
        ] {
            let mut changed = json.clone();
            changed[field] = value;
            docs.push(changed);
        }
        json["response_monotonic_ns"] = serde_json::Value::Null;
        json["write_end_monotonic_ns"] = 31.into();
        docs.push(json);
        for doc in docs {
            let mut frame = valid.clone();
            let Record::Frame { payload, .. } = &mut frame else {
                unreachable!()
            };
            *payload = serde_json::to_vec(&doc).expect("payload");
            bad.push(frame);
        }
        let mut outbound = valid.clone();
        let Record::Frame { direction, .. } = &mut outbound else {
            unreachable!()
        };
        *direction = Direction::Out;
        bad.push(outbound);
        let mut wrong_stream = valid;
        let Record::Frame { stream_id, .. } = &mut wrong_stream else {
            unreachable!()
        };
        *stream_id = 2;
        bad.push(wrong_stream);
        for frame in bad {
            let env = envelope(frame);
            assert!(decode(&env).is_err());
            assert!(crate::Fold::declared().expect("checked-in declarations")
                .take_projected(&env, |_| false)
                .decode_error
                .is_some());
        }
    }
}
