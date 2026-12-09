//! Tape record types and exact little-endian binary framing.

use std::io;

use crate::clock::Stamp;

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
    /// Durable write-ahead intent committed (`F_FULLFSYNC`) before a money-moving order leaves
    /// the wire.
    OrderIntent {
        client_order_id: String,
        origin: String,
        account: String,
        deadline_monotonic_ns: u64,
        payload: Vec<u8>,
    },
    /// Outcome recorded after attempting or withholding an `OrderIntent`.
    OrderOutcome {
        client_order_id: String,
        sent: bool,
        detail: String,
    },
    /// Durable prospective forecast recorded before the outcome's cut.
    Forecast {
        cut: Seq,
        listing_registry: String,
        listing_code: String,
        payload: Vec<u8>,
    },
    /// Operator authorization word binding the worst-case loss cap for a live run.
    Word {
        said: String,
        at: String,
        given_in: String,
        bound_asset: String,
        bound_loss: String,
        acting: Vec<String>,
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
const TAG_FRAME: u8 = 2;
const TAG_ORDER_INTENT: u8 = 3;
const TAG_ORDER_OUTCOME: u8 = 4;
const TAG_FORECAST: u8 = 5;
const TAG_WORD: u8 = 6;
const TAG_STOPPED: u8 = 7;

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
        Ok(self.take(len)?.to_vec())
    }

    fn string(&mut self) -> io::Result<String> {
        let raw = self.bytes()?;
        String::from_utf8(raw)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, format!("utf8: {err}")))
    }
}

/// Encode an envelope into a self-delimited frame (`[u32 payload_len][body...]`).
pub fn encode_envelope(env: &Envelope) -> io::Result<Vec<u8>> {
    let mut body = Vec::with_capacity(64);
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
            deadline_monotonic_ns,
            payload,
        } => {
            body.push(TAG_ORDER_INTENT);
            put_str(&mut body, client_order_id)?;
            put_str(&mut body, origin)?;
            put_str(&mut body, account)?;
            put_u64(&mut body, *deadline_monotonic_ns);
            put_bytes(&mut body, payload)?;
        }
        Record::OrderOutcome {
            client_order_id,
            sent,
            detail,
        } => {
            body.push(TAG_ORDER_OUTCOME);
            put_str(&mut body, client_order_id)?;
            body.push(if *sent { 1 } else { 0 });
            put_str(&mut body, detail)?;
        }
        Record::Forecast {
            cut,
            listing_registry,
            listing_code,
            payload,
        } => {
            body.push(TAG_FORECAST);
            put_u64(&mut body, cut.0);
            put_str(&mut body, listing_registry)?;
            put_str(&mut body, listing_code)?;
            put_bytes(&mut body, payload)?;
        }
        Record::Word {
            said,
            at,
            given_in,
            bound_asset,
            bound_loss,
            acting,
        } => {
            body.push(TAG_WORD);
            put_str(&mut body, said)?;
            put_str(&mut body, at)?;
            put_str(&mut body, given_in)?;
            put_str(&mut body, bound_asset)?;
            put_str(&mut body, bound_loss)?;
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
                    ))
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
            deadline_monotonic_ns: cur.u64()?,
            payload: cur.bytes()?,
        },
        TAG_ORDER_OUTCOME => {
            let client_order_id = cur.string()?;
            let sent = match cur.u8()? {
                0 => false,
                1 => true,
                other => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid bool tag {other}"),
                    ))
                }
            };
            let detail = cur.string()?;
            Record::OrderOutcome {
                client_order_id,
                sent,
                detail,
            }
        }
        TAG_FORECAST => Record::Forecast {
            cut: Seq(cur.u64()?),
            listing_registry: cur.string()?,
            listing_code: cur.string()?,
            payload: cur.bytes()?,
        },
        TAG_WORD => {
            let said = cur.string()?;
            let at = cur.string()?;
            let given_in = cur.string()?;
            let bound_asset = cur.string()?;
            let bound_loss = cur.string()?;
            let count = usize::try_from(cur.u32()?)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "acting count overflow"))?;
            let mut acting = Vec::with_capacity(count);
            for _ in 0..count {
                acting.push(cur.string()?);
            }
            Record::Word {
                said,
                at,
                given_in,
                bound_asset,
                bound_loss,
                acting,
            }
        }
        TAG_STOPPED => Record::Stopped {
            reason: cur.string()?,
        },
        other => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unknown record tag {other}"),
            ))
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
