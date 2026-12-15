//! Contract terms and lifecycle restated by a market stream.
//!
//! A book can state a contract currency or that a listing reopened. The socket
//! records the first such statement and each change with its source receipt.
//! This lets the catalog and custody retain the venue event across restarts
//! without folding every price update.

use tape::record::{Direction, Record};
use view::encoding::{decode_all, Encoded};
use view::Event;

/// Origin recorded on lifecycle frames.
pub const ORIGIN: &str = "capture";

/// Channel recorded on lifecycle frames.
pub const CHANNEL: &str = "catalog/restatement";

// classified(wire_fact): frame kind version 1 for capture:catalog/restatement records
/// Frame kind for `capture:catalog/restatement` records.
pub const FRAME_KIND: u16 = 1;

/// The record of a listing's catalog event `event` that the frame at `source` of stream
/// `stream_id` stated. Permanent: the catalog's fold of it is the exact state's.
pub fn encode_record(stream_id: u64, source: u64, event: &Event) -> Record {
    let mut payload = Vec::new();
    payload.extend_from_slice(&source.to_le_bytes());
    payload.extend_from_slice(&stream_id.to_le_bytes());
    event.encode(&mut payload);
    Record::Frame {
        stream_id: 0,
        origin: ORIGIN.to_owned(),
        channel: CHANNEL.to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind: FRAME_KIND,
        payload,
    }
}

/// A catalog record's statement: the receipt of the frame that stated it, its stream, and the
/// venue's event.
pub struct Stated {
    pub source: u64,
    pub stream_id: u64,
    pub event: Event,
}

/// Read a catalog restatement's payload, refusing anything but one lifecycle or agreement terms event.
pub fn decode_payload(payload: &[u8]) -> Result<Stated, String> {
    let (source, rest) = payload.split_at_checked(8).ok_or("a catalog restatement states no source receipt")?;
    let (stream, rest) = rest.split_at_checked(8).ok_or("a catalog restatement states no stream")?;
    let source = u64::from_le_bytes(source.try_into().map_err(|_| "a catalog restatement's source is no u64")?);
    let stream_id = u64::from_le_bytes(stream.try_into().map_err(|_| "a catalog restatement's stream is no u64")?);
    let event: Event = decode_all(rest).map_err(|err| format!("a catalog restatement's event is malformed: {err}"))?;
    if !matches!(event, Event::LifecycleSignal { .. } | Event::AgreementTerms { .. }) {
        return Err("unexpected event in catalog restatement".to_owned());
    }
    Ok(Stated { source, stream_id, event })
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Agreement, Scoped};
    use view::LifecycleKind;

    /// A record reads back as the event, stream and receipt it was made of, and anything but a
    /// listing's lifecycle event is refused.
    #[test]
    fn a_lifecycle_record_reads_back_as_the_venues_event_with_its_stream_and_receipt() {
        let event = Event::LifecycleSignal {
            origin: "polymarket-us".to_owned(),
            target: Agreement::of(Scoped::of(b"polymarket-us market", b"aec-cs2-x")),
            kind: LifecycleKind::Resumed,
            detail: "MARKET_STATE_OPEN".to_owned(),
            effective_at: None,
        };
        let Record::Frame { origin, channel, kind, payload, .. } = encode_record(7, 1_234, &event) else {
            panic!("a catalog restatement is a frame");
        };
        assert_eq!((origin.as_str(), channel.as_str(), kind), (ORIGIN, CHANNEL, FRAME_KIND));
        let stated = decode_payload(&payload).expect("the record reads back");
        assert_eq!((stated.source, stated.stream_id), (1_234, 7));
        assert!(stated.event == event, "the venue's event, unchanged");
        let mut other = Vec::new();
        other.extend_from_slice(&1_234u64.to_le_bytes());
        other.extend_from_slice(&7u64.to_le_bytes());
        Event::Maintenance { origin: "kalshi".to_owned(), active: true }.encode(&mut other);
        assert!(matches!(decode_payload(&other), Err(why) if why == "unexpected event in catalog restatement"));
        assert!(matches!(decode_payload(&payload[..12]), Err(why) if why == "a catalog restatement states no stream"));
    }
}
