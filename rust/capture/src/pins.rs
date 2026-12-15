//! The catalog's pins: a fresh `view::PinListing` of a listing custody holds pinned, which the
//! catalog service sends when its fold takes that listing's lifecycle, determination or
//! settlement (#2957), recorded here as `capture:custody/pin-listing`, the same record as a pin
//! capture asked the catalog for itself. Custody applies it as it applies any pin, and order-audit
//! replays it from the tape.
//!
//! A lane of its own beside the order and derived-record lanes (`tape::submission`'s `pins`
//! socket): a pin never occupies order admission, and an order never waits behind a pin. A pin is
//! recorded only whole and holding together (`intake::pin::decode_payload`, which validates it);
//! anything else is refused with why, and nothing is recorded.

use std::sync::Arc;

use tape::store::TapeWriter;
use tape::submission::{PendingSubmission, Submissions};

use crate::StopSignal;

/// Record one pin and say at which receipt, or refuse it and say why.
fn record(pending: PendingSubmission, writer: &TapeWriter) {
    let recorded = intake::pin::decode_payload(&pending.payload).and_then(|pin| {
        writer
            .append_durable(intake::pin::encode_record(&pin))
            .map_err(|e| format!("record the pin: {e}"))
    });
    let replied = match recorded {
        Ok(envelope) => pending.reply(true, &format!("recorded:{}", envelope.seq.0)),
        Err(why) => pending.reply(false, &why),
    };
    if let Err(e) = replied {
        eprintln!("capture: a pin's reply: {e}");
    }
}

pub fn serve(submissions: Submissions, writer: Arc<TapeWriter>, stop: StopSignal) {
    if let Err(err) =
        crate::orders::serve_records(submissions, &stop, |pending| record(pending, &writer))
    {
        eprintln!("capture: pin listener failed: {err}");
        stop.trigger("pin_listener_failed");
    }
}

#[cfg(test)]
mod tests {
    use super::serve;
    use crate::StopSignal;
    use exact::name::{Agreement, Scoped, Source};
    use exact::schema::{Param, ParamValue};
    use std::sync::Arc;
    use std::thread;
    use tape::record::Record;
    use tape::store::{TapeConfig, TapeReader, TapeWriter};
    use tape::submission::{Submissions, Submitter};
    use view::custody::PinListing;
    use view::encoding::Encoded;

    fn agreement(registry: &[u8], code: &[u8]) -> Agreement {
        Agreement::of(Scoped::of(registry, code))
    }

    /// A pin that holds together: a listing under its event, no documents, nothing settled.
    fn pin() -> PinListing {
        let event = agreement(b"kalshi event", b"EV-PIN");
        PinListing {
            origin: "kalshi".to_owned(),
            listing: agreement(b"kalshi market", b"KX-PIN-1"),
            constituting_source: Source::of(Scoped::of(b"source", b"kalshi_markets")),
            params: vec![Param {
                quantity: exact::name::Quantity::of(Scoped::of(b"term", b"event")),
                value: ParamValue::Agreement { agreement: event.clone() },
            }],
            legs: Vec::new(),
            agreements: vec![(event, Vec::new())],
            sources: Vec::new(),
            lifecycle: None,
            payout_fix: None,
            settlement_finalized: false,
            catalog_cut: 7,
            catalog_chain: [3; 32],
        }
    }

    #[test]
    fn a_pin_is_recorded_whole_and_what_does_not_hold_together_is_refused() {
        let root = std::env::temp_dir().join(format!(
            "semarb-pins-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let dir = root.join("tape");
        let writer = Arc::new(TapeWriter::open(&dir, TapeConfig::unbounded()).expect("a tape"));
        let submissions = Submissions::bind_pins(&dir).expect("the pins lane");
        let stop = StopSignal::new();
        let serving = {
            let (writer, stop) = (Arc::clone(&writer), stop.clone());
            thread::spawn(move || serve(submissions, writer, stop))
        };
        let pins = Submitter::pins(&dir);

        let sent = pin();
        let mut bytes = Vec::new();
        sent.encode(&mut bytes);
        let reply = pins.send(&bytes).expect("a whole pin is recorded");

        // Bytes that are not a pin, and a pin that does not hold together, are refused.
        assert!(pins.send(b"not a pin").is_err(), "a payload that is not a pin is refused");
        let mut unchained = pin();
        unchained.agreements.push((agreement(b"kalshi event", b"EV-FOREIGN"), Vec::new()));
        let mut bytes = Vec::new();
        unchained.encode(&mut bytes);
        assert!(pins.send(&bytes).is_err(), "a pin that does not hold together is refused");

        stop.trigger("test_done");
        serving.join().expect("the lane stops");
        writer.close("test").expect("close the tape");

        // The tape holds the one pin, at the receipt the reply named, read back as it was sent.
        let mut reader = TapeReader::open(&dir).expect("read the tape");
        let mut pins_recorded = Vec::new();
        while let Some(envelope) = reader.read_next().expect("a record") {
            if let Record::Frame { origin, channel, payload, .. } = &envelope.record {
                if origin == intake::pin::ORIGIN && channel == intake::pin::CHANNEL {
                    pins_recorded.push((envelope.seq.0, intake::pin::decode_payload(payload).expect("a recorded pin")));
                }
            }
        }
        assert_eq!(pins_recorded.len(), 1, "only the whole pin is recorded");
        let (seq, recorded) = pins_recorded.pop().expect("one pin");
        assert_eq!(reply, format!("recorded:{seq}"), "the reply names the receipt the pin is at");
        assert!(recorded == sent, "the recorded pin is the pin sent");
        std::fs::remove_dir_all(root).expect("clean up");
    }
}
