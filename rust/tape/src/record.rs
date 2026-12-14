//! Tape record types and exact little-endian binary framing.

use std::io;

use crate::clock::Stamp;

// classified(measured_machine): bounded single-envelope memory cap preventing untrusted OOM allocation
/// Maximum encoded size of any single record body (64 MiB).
pub const MAX_ENVELOPE_BYTES: usize = 64 * 1024 * 1024;

/// The canonical economic JSON stored directly in a permanent record.
pub const ECONOMIC_INLINE_SCHEMA: u16 = 1;
// classified(wire_fact): SemArb tape economic-record binary schema discriminator v2
/// The same complete JSON stored as an immutable blob, with a fixed-width reference on tape.
pub const ECONOMIC_BLOB_SCHEMA: u16 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EconomicBlobRef {
    pub sha256: [u8; 32],
    pub bytes: u64,
}

impl EconomicBlobRef {
    pub fn encode(&self) -> Vec<u8> {
        let mut encoded = Vec::with_capacity(40);
        encoded.extend_from_slice(&self.sha256);
        encoded.extend_from_slice(&self.bytes.to_le_bytes());
        encoded
    }

    pub fn decode(encoded: &[u8]) -> io::Result<Self> {
        if encoded.len() != 40 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "economic blob reference must contain 32 digest bytes and 8 length bytes",
            ));
        }
        let mut sha256 = [0u8; 32];
        sha256.copy_from_slice(&encoded[..32]);
        let mut length = [0u8; 8];
        length.copy_from_slice(&encoded[32..]);
        Ok(Self {
            sha256,
            bytes: u64::from_le_bytes(length),
        })
    }
}
// classified(measured_machine): wire decode cap on acting-origin count per Word record
/// Maximum number of acting origins in a `Word` record.
const MAX_ACTING_COUNT: usize = 1024;
// classified(measured_machine): wire decode cap on probability cells per Forecast record
/// Maximum number of probability cells in a `Forecast` record.
const MAX_FORECAST_PROBS: usize = 64;

/// Monotonic zero-based sequence number of a record on a tape.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Seq(pub u64);

impl Seq {
    pub fn next(self) -> Seq {
        Seq(self.0.checked_add(1).expect("tape sequence overflow"))
    }
}

/// Direction of a transport frame relative to the custodian.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Direction {
    In,
    Out,
}

/// Positive MECE outcome of an order dispatch attempt.
///
/// Only `PreSendRefused` and `VenueRejected` prove no live exposure exists at the venue;
/// `Accepted` and `WireUncertain` MUST preserve reserves until venue order/balance reconciliation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DispatchStatus {
    /// Refused before any bytes were written to the venue socket.
    PreSendRefused,
    /// Dispatched and accepted by the venue HTTP/WS endpoint (2xx).
    Accepted,
    /// Dispatched and explicitly rejected by the venue (4xx non-ambiguous rejection).
    VenueRejected,
    /// Bytes may have left the wire (timeout, reset, stop, or 5xx); exposure is uncertain.
    WireUncertain,
}

/// One typed record stored on the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Record {
    /// Start of a custodian process run on this tape.
    Began {
        run_id: u64,
        monotonic_clock: String,
        binary_sha256: [u8; 32],
    },
    /// A single raw transport frame received from or sent to a venue or source.
    Frame {
        stream_id: u64,
        origin: String,
        channel: String,
        account: String,
        direction: Direction,
        kind: u16,
        payload: Vec<u8>,
    },
    /// Durable write-ahead intent committed (`F_FULLFSYNC` + `xxHash64` zstd frame trailer)
    /// before a money-moving order leaves the wire.
    OrderIntent {
        client_order_id: String,
        origin: String,
        account: String,
        asset: String,
        worst_debit: String,
        worst_loss: String,
        deadline_monotonic_ns: u64,
        payload: Vec<u8>,
    },
    /// Outcome recorded after attempting or withholding an `OrderIntent`.
    OrderOutcome {
        client_order_id: String,
        origin: String,
        account: String,
        status: DispatchStatus,
        detail: String,
    },
    /// Durable prospective forecast recorded before the outcome's cut, pinning the highest cut
    /// observed by the model weights at training time (`model_training_cut <= cut`) and optionally
    /// referencing an immutable content-addressed manifest blob `(sha256, bytes)` carrying full
    /// model/reader/source lineage.
    Forecast {
        cut: Seq,
        model_training_cut: Seq,
        listing_registry: String,
        listing_code: String,
        probabilities: Vec<String>,
        weights_sha256: [u8; 32],
        manifest_blob: Option<([u8; 32], u64)>,
    },
    /// A derived economic decision at an explicitly identified exclusive evidence cut. The payload is
    /// versioned by the decision compiler, contains exact rational witnesses and their source
    /// identities, and is retained permanently. Recording a decision grants no execution
    /// authority and contributes no new market or account evidence to the canonical view.
    EconomicDecision {
        cut: Seq,
        schema: u16,
        payload: Vec<u8>,
    },
    /// Operator mandate for a live run: what was said, when, where, and the origins it acts on.
    /// The bankroll is every acting account's venue-reported balance, so a word states no amount.
    /// `withdrawn_bound` is the `(asset, loss)` pair that words recorded before 2026-12-13 carried.
    /// It is kept so those records re-encode to their original bytes, and nothing reads it.
    Word {
        said: String,
        at: String,
        given_in: String,
        acting: Vec<String>,
        withdrawn_bound: Option<(String, String)>,
    },
    /// Orderly end of a custodian process run.
    Stopped { reason: String },
}

/// One stamped, sequenced record on the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Envelope {
    pub seq: Seq,
    pub stamp: Stamp,
    pub record: Record,
}

const TAG_BEGAN: u8 = 1;
const TAG_FRAME: u8 = 2; // classified(wire_fact): SemArb tape record tag v1
const TAG_ORDER_INTENT: u8 = 3; // classified(wire_fact): SemArb tape record tag v1
const TAG_ORDER_OUTCOME: u8 = 4; // classified(wire_fact): SemArb tape record tag v1
const TAG_FORECAST: u8 = 5; // classified(wire_fact): SemArb tape record tag v1
const TAG_WORD: u8 = 6; // classified(wire_fact): SemArb tape record tag v1
const TAG_STOPPED: u8 = 7; // classified(wire_fact): SemArb tape record tag v1
const TAG_ECONOMIC_DECISION: u8 = 8; // classified(wire_fact): SemArb tape record tag v1
const TAG_FORECAST_V2: u8 = 9; // classified(wire_fact): SemArb tape record tag v1
const TAG_MANDATE: u8 = 10; // classified(wire_fact): SemArb tape record tag v1

fn put_u16(out: &mut Vec<u8>, val: u16) {
    out.extend_from_slice(&val.to_le_bytes());
}

fn put_u32(out: &mut Vec<u8>, val: u32) {
    out.extend_from_slice(&val.to_le_bytes());
}

fn put_u64(out: &mut Vec<u8>, val: u64) {
    out.extend_from_slice(&val.to_le_bytes());
}

fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) -> io::Result<()> {
    let len = u32::try_from(bytes.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "record field exceeds u32"))?;
    put_u32(out, len);
    out.extend_from_slice(bytes);
    Ok(())
}

fn put_str(out: &mut Vec<u8>, text: &str) -> io::Result<()> {
    put_bytes(out, text.as_bytes())
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }

    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "length overflow"))?;
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or_else(|| io::Error::new(io::ErrorKind::UnexpectedEof, "truncated record"))?;
        self.pos = end;
        Ok(slice)
    }

    fn u8(&mut self) -> io::Result<u8> {
        Ok(self.take(1)?[0])
    }

    fn u16(&mut self) -> io::Result<u16> {
        let mut buf = [0u8; 2];
        buf.copy_from_slice(self.take(2)?);
        Ok(u16::from_le_bytes(buf))
    }

    fn u32(&mut self) -> io::Result<u32> {
        let mut buf = [0u8; 4];
        buf.copy_from_slice(self.take(4)?);
        Ok(u32::from_le_bytes(buf))
    }

    fn u64(&mut self) -> io::Result<u64> {
        let mut buf = [0u8; 8];
        buf.copy_from_slice(self.take(8)?);
        Ok(u64::from_le_bytes(buf))
    }

    fn bytes(&mut self) -> io::Result<Vec<u8>> {
        let len = usize::try_from(self.u32()?)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "length exceeds usize"))?;
        if len > self.remaining() {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "field length exceeds remaining record bytes",
            ));
        }
        Ok(self.take(len)?.to_vec())
    }

    fn string(&mut self) -> io::Result<String> {
        let raw = self.bytes()?;
        String::from_utf8(raw)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, format!("utf8: {err}")))
    }

    fn string_list(&mut self, max_items: usize) -> io::Result<Vec<String>> {
        let count = usize::try_from(self.u32()?)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "list count overflow"))?;
        if count > max_items {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("list count {count} exceeds limit {max_items}"),
            ));
        }
        // Each string requires at least a 4-byte length prefix.
        let min_bytes = count.checked_mul(4).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "list byte bound overflow")
        })?;
        if min_bytes > self.remaining() {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "list count exceeds remaining record bytes",
            ));
        }
        let mut items = Vec::with_capacity(count);
        for _ in 0..count {
            items.push(self.string()?);
        }
        Ok(items)
    }
}

/// Encode an envelope into a self-delimited frame (`[u32 payload_len][body...]`).
pub fn encode_envelope(env: &Envelope) -> io::Result<Vec<u8>> {
    let mut body = Vec::with_capacity(96);
    put_u64(&mut body, env.seq.0);
    put_u64(&mut body, env.stamp.wall_ns);
    put_u64(&mut body, env.stamp.monotonic_ns);
    match &env.record {
        Record::Began {
            run_id,
            monotonic_clock,
            binary_sha256,
        } => {
            body.push(TAG_BEGAN);
            put_u64(&mut body, *run_id);
            put_str(&mut body, monotonic_clock)?;
            body.extend_from_slice(binary_sha256);
        }
        Record::Frame {
            stream_id,
            origin,
            channel,
            account,
            direction,
            kind,
            payload,
        } => {
            body.push(TAG_FRAME);
            put_u64(&mut body, *stream_id);
            put_str(&mut body, origin)?;
            put_str(&mut body, channel)?;
            put_str(&mut body, account)?;
            body.push(match direction {
                Direction::In => 0,
                Direction::Out => 1,
            });
            put_u16(&mut body, *kind);
            put_bytes(&mut body, payload)?;
        }
        Record::OrderIntent {
            client_order_id,
            origin,
            account,
            asset,
            worst_debit,
            worst_loss,
            deadline_monotonic_ns,
            payload,
        } => {
            body.push(TAG_ORDER_INTENT);
            put_str(&mut body, client_order_id)?;
            put_str(&mut body, origin)?;
            put_str(&mut body, account)?;
            put_str(&mut body, asset)?;
            put_str(&mut body, worst_debit)?;
            put_str(&mut body, worst_loss)?;
            put_u64(&mut body, *deadline_monotonic_ns);
            put_bytes(&mut body, payload)?;
        }
        Record::OrderOutcome {
            client_order_id,
            origin,
            account,
            status,
            detail,
        } => {
            body.push(TAG_ORDER_OUTCOME);
            put_str(&mut body, client_order_id)?;
            put_str(&mut body, origin)?;
            put_str(&mut body, account)?;
            body.push(match status {
                DispatchStatus::PreSendRefused => 0,
                DispatchStatus::Accepted => 1,
                DispatchStatus::VenueRejected => 2,
                DispatchStatus::WireUncertain => 3,
            });
            put_str(&mut body, detail)?;
        }
        Record::Forecast {
            cut,
            model_training_cut,
            listing_registry,
            listing_code,
            probabilities,
            weights_sha256,
            manifest_blob,
        } => {
            if probabilities.len() > MAX_FORECAST_PROBS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "forecast probabilities exceed maximum",
                ));
            }
            match manifest_blob {
                None => body.push(TAG_FORECAST),
                Some(_) => body.push(TAG_FORECAST_V2),
            }
            put_u64(&mut body, cut.0);
            put_u64(&mut body, model_training_cut.0);
            put_str(&mut body, listing_registry)?;
            put_str(&mut body, listing_code)?;
            let count = u32::try_from(probabilities.len()).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidInput, "probability count overflow")
            })?;
            put_u32(&mut body, count);
            for p in probabilities {
                put_str(&mut body, p)?;
            }
            body.extend_from_slice(weights_sha256);
            if let Some((manifest_sha, manifest_bytes)) = manifest_blob {
                body.extend_from_slice(manifest_sha);
                put_u64(&mut body, *manifest_bytes);
            }
        }
        Record::Word {
            said,
            at,
            given_in,
            acting,
            withdrawn_bound,
        } => {
            if acting.len() > MAX_ACTING_COUNT {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "acting list exceeds maximum",
                ));
            }
            body.push(match withdrawn_bound {
                Some(_) => TAG_WORD,
                None => TAG_MANDATE,
            });
            put_str(&mut body, said)?;
            put_str(&mut body, at)?;
            put_str(&mut body, given_in)?;
            if let Some((asset, loss)) = withdrawn_bound {
                put_str(&mut body, asset)?;
                put_str(&mut body, loss)?;
            }
            let count = u32::try_from(acting.len())
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "acting list overflow"))?;
            put_u32(&mut body, count);
            for item in acting {
                put_str(&mut body, item)?;
            }
        }
        Record::Stopped { reason } => {
            body.push(TAG_STOPPED);
            put_str(&mut body, reason)?;
        }
        Record::EconomicDecision {
            cut,
            schema,
            payload,
        } => {
            if cut.0 > env.seq.0 || *schema == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "economic decision requires a recorded evidence prefix and nonzero schema",
                ));
            }
            body.push(TAG_ECONOMIC_DECISION);
            put_u64(&mut body, cut.0);
            put_u16(&mut body, *schema);
            put_bytes(&mut body, payload)?;
        }
    }
    if body.len() > MAX_ENVELOPE_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "envelope exceeds MAX_ENVELOPE_BYTES",
        ));
    }
    let len = u32::try_from(body.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "envelope exceeds u32"))?;
    let mut framed = Vec::with_capacity(4 + body.len());
    put_u32(&mut framed, len);
    framed.extend_from_slice(&body);
    Ok(framed)
}

/// Decode one envelope body (after reading its `u32` byte length prefix).
pub fn decode_body(body: &[u8]) -> io::Result<Envelope> {
    if body.len() > MAX_ENVELOPE_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "envelope body exceeds MAX_ENVELOPE_BYTES",
        ));
    }
    let mut cur = Cursor {
        bytes: body,
        pos: 0,
    };
    let seq = Seq(cur.u64()?);
    let stamp = Stamp {
        wall_ns: cur.u64()?,
        monotonic_ns: cur.u64()?,
    };
    let tag = cur.u8()?;
    let record = match tag {
        TAG_BEGAN => {
            let run_id = cur.u64()?;
            let monotonic_clock = cur.string()?;
            let mut binary_sha256 = [0u8; 32];
            binary_sha256.copy_from_slice(cur.take(32)?);
            Record::Began {
                run_id,
                monotonic_clock,
                binary_sha256,
            }
        }
        TAG_FRAME => {
            let stream_id = cur.u64()?;
            let origin = cur.string()?;
            let channel = cur.string()?;
            let account = cur.string()?;
            let direction = match cur.u8()? {
                0 => Direction::In,
                1 => Direction::Out,
                other => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid direction tag {other}"),
                    ));
                }
            };
            let kind = cur.u16()?;
            let payload = cur.bytes()?;
            Record::Frame {
                stream_id,
                origin,
                channel,
                account,
                direction,
                kind,
                payload,
            }
        }
        TAG_ORDER_INTENT => Record::OrderIntent {
            client_order_id: cur.string()?,
            origin: cur.string()?,
            account: cur.string()?,
            asset: cur.string()?,
            worst_debit: cur.string()?,
            worst_loss: cur.string()?,
            deadline_monotonic_ns: cur.u64()?,
            payload: cur.bytes()?,
        },
        TAG_ORDER_OUTCOME => {
            let client_order_id = cur.string()?;
            let origin = cur.string()?;
            let account = cur.string()?;
            let status = match cur.u8()? {
                0 => DispatchStatus::PreSendRefused,
                1 => DispatchStatus::Accepted,
                2 => DispatchStatus::VenueRejected,
                3 => DispatchStatus::WireUncertain,
                other => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid dispatch status tag {other}"),
                    ));
                }
            };
            let detail = cur.string()?;
            Record::OrderOutcome {
                client_order_id,
                origin,
                account,
                status,
                detail,
            }
        }
        TAG_FORECAST | TAG_FORECAST_V2 => {
            let cut = Seq(cur.u64()?);
            let model_training_cut = Seq(cur.u64()?);
            let listing_registry = cur.string()?;
            let listing_code = cur.string()?;
            let probabilities = cur.string_list(MAX_FORECAST_PROBS)?;
            let mut weights_sha256 = [0u8; 32];
            weights_sha256.copy_from_slice(cur.take(32)?);
            let manifest_blob = if tag == TAG_FORECAST_V2 {
                let mut sha = [0u8; 32];
                sha.copy_from_slice(cur.take(32)?);
                let bytes = cur.u64()?;
                Some((sha, bytes))
            } else {
                None
            };
            Record::Forecast {
                cut,
                model_training_cut,
                listing_registry,
                listing_code,
                probabilities,
                weights_sha256,
                manifest_blob,
            }
        }
        tag @ (TAG_WORD | TAG_MANDATE) => {
            let said = cur.string()?;
            let at = cur.string()?;
            let given_in = cur.string()?;
            let withdrawn_bound = if tag == TAG_WORD {
                Some((cur.string()?, cur.string()?))
            } else {
                None
            };
            let acting = cur.string_list(MAX_ACTING_COUNT)?;
            Record::Word {
                said,
                at,
                given_in,
                acting,
                withdrawn_bound,
            }
        }
        TAG_STOPPED => Record::Stopped {
            reason: cur.string()?,
        },
        TAG_ECONOMIC_DECISION => {
            let cut = Seq(cur.u64()?);
            let schema = cur.u16()?;
            let payload = cur.bytes()?;
            if cut.0 > seq.0 || schema == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "economic decision requires a recorded evidence prefix and nonzero schema",
                ));
            }
            Record::EconomicDecision {
                cut,
                schema,
                payload,
            }
        }
        other => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unknown record tag {other}"),
            ));
        }
    };
    if cur.pos != body.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "trailing bytes in record body",
        ));
    }
    Ok(Envelope { seq, stamp, record })
}

#[cfg(test)]
mod economic_decision_tests {
    use super::*;

    #[test]
    fn decision_roundtrip_preserves_exact_payload_and_prior_cut() {
        let env = Envelope {
            seq: Seq(12),
            stamp: Stamp {
                wall_ns: 17,
                monotonic_ns: 19,
            },
            record: Record::EconomicDecision {
                cut: Seq(11),
                schema: 1,
                payload: br#"{"lower":"1/3","upper":"2/3","source":["s",7,3,11]}"#.to_vec(),
            },
        };
        let bytes = encode_envelope(&env).expect("encode decision");
        assert_eq!(decode_body(&bytes[4..]).expect("decode decision"), env);
        let mut future = env.clone();
        if let Record::EconomicDecision { cut, .. } = &mut future.record {
            *cut = Seq(13);
        }
        assert!(encode_envelope(&future).is_err());
        let mut forged = bytes[4..].to_vec();
        // Sequence, two timestamps, tag, then the evidence cut.
        forged[25..33].copy_from_slice(&13u64.to_le_bytes());
        assert!(decode_body(&forged).is_err());
        let mut unknown = env;
        if let Record::EconomicDecision { schema, .. } = &mut unknown.record {
            *schema = 0;
        }
        assert!(encode_envelope(&unknown).is_err());
    }

    #[test]
    fn archived_decision_reference_preserves_digest_and_full_payload_length() {
        let reference = EconomicBlobRef {
            sha256: [173; 32],
            bytes: u64::try_from(MAX_ENVELOPE_BYTES).expect("record bound fits u64") + 1,
        };
        let encoded = reference.encode();
        assert_eq!(
            EconomicBlobRef::decode(&encoded).expect("reference"),
            reference
        );
        assert!(EconomicBlobRef::decode(&encoded[..39]).is_err());
        let mut trailing = encoded.clone();
        trailing.push(0);
        assert!(EconomicBlobRef::decode(&trailing).is_err());
        let envelope = Envelope {
            seq: Seq(12),
            stamp: Stamp {
                wall_ns: 17,
                monotonic_ns: 19,
            },
            record: Record::EconomicDecision {
                cut: Seq(11),
                schema: ECONOMIC_BLOB_SCHEMA,
                payload: encoded,
            },
        };
        let framed = encode_envelope(&envelope).expect("bounded permanent header");
        assert!(framed.len() < 128);
        assert_eq!(
            decode_body(&framed[4..]).expect("read complete header"),
            envelope
        );
    }

    #[test]
    fn forecast_legacy_and_manifest_blob_roundtrip_preserve_wire_compatibility() {
        let legacy = Envelope {
            seq: Seq(7),
            stamp: Stamp {
                wall_ns: 100,
                monotonic_ns: 200,
            },
            record: Record::Forecast {
                cut: Seq(6),
                model_training_cut: Seq(3),
                listing_registry: "kalshi".to_owned(),
                listing_code: "KXBTC-1".to_owned(),
                probabilities: vec!["1/3".to_owned(), "2/3".to_owned()],
                weights_sha256: [0x11; 32],
                manifest_blob: None,
            },
        };
        let legacy_bytes = encode_envelope(&legacy).expect("encode legacy");
        // Tag sits at offset 4 (len) + 24 (seq + wall + mono) = 28.
        assert_eq!(legacy_bytes[28], TAG_FORECAST);
        assert_eq!(decode_body(&legacy_bytes[4..]).expect("decode legacy"), legacy);

        let with_manifest = Envelope {
            seq: Seq(8),
            stamp: Stamp {
                wall_ns: 101,
                monotonic_ns: 201,
            },
            record: Record::Forecast {
                cut: Seq(7),
                model_training_cut: Seq(3),
                listing_registry: "kalshi".to_owned(),
                listing_code: "KXBTC-1".to_owned(),
                probabilities: vec!["1/3".to_owned(), "2/3".to_owned()],
                weights_sha256: [0x11; 32],
                manifest_blob: Some(([0xAB; 32], 4096)),
            },
        };
        let v2_bytes = encode_envelope(&with_manifest).expect("encode v2");
        assert_eq!(v2_bytes[28], TAG_FORECAST_V2);
        assert_eq!(
            decode_body(&v2_bytes[4..]).expect("decode v2"),
            with_manifest
        );
    }
}
