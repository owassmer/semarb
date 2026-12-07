//! What the tape holds: records, in one order.
//!
//! A world of the desk is a prefix of the tape, and the world changes by one record being
//! appended. A record states one thing that happened at the boundary between the desk and
//! everything else, with when it happened on its writer's two clocks. It is one of seven
//! things:
//!
//! - a writer began: a process that puts records on the tape, and what is known of it;
//! - a writer stopped, and with it every stream it held;
//! - a stream opened: a writer began to read what one origin sends in one grammar;
//! - bytes arrived on a stream;
//! - the writer put bytes on a stream;
//! - reading of a stream ended, after which nothing arrives on it;
//! - a writer stated something of its own (an instruction, a permission, a clock reading, a
//!   keep rule), in the grammar of one of its own channels.
//!
//! The tape keeps bytes exactly and reads none of them. A channel names a grammar, and the
//! codec of that channel says what its bytes establish.
//!
//! # A stream is what its writer states
//!
//! A writer at receipt opens a stream for each transport connection it holds, names the
//! transport once, at the opening, and hands over each frame with the kind that transport
//! gives it. On such a stream bytes arrive in the order the origin sent them, and what was
//! asked for on it is the bytes the writer sent on it. A writer imported from files that state
//! an origin and a channel for each frame, and no connection, has one stream to a channel:
//! everything it received there, over however many connections, and how it was carried is
//! not stated. The tape asserts of a writer what the writer established, and nothing it did
//! not.
//!
//! A transport, a file format and a clock are each named by the name the code or the document
//! that defines it gives it, and the name is what is compared. What a frame's kind means is
//! the transport's to say, or, of a stream whose carriage is not stated, the file format's.
//!
//! # What is live
//!
//! A writer is live from the record at which it began to the record that says it stopped. A
//! stream is open from its opening to its end, or to its writer's stop. So what is live at a
//! place of the tape is a fold of the records before it ([`Live`]), and a tape is lawful when
//! every record names a writer that is live and a stream that is open where the record stands.
//! A writer that stops without saying so is said to have stopped by the writer that takes the
//! tape after it.
//!
//! # A cut and its name
//!
//! A cut is a prefix of the tape: every record before a number. Its digest is a fold of those
//! records and of nothing else ([`Cut::after`]), so it names the same prefix however the tape
//! is stored: in whatever segments, with marks wherever, compressed however, on any machine.

use std::collections::BTreeMap;
use std::fmt;

use sha2::{Digest as _, Sha256};

use crate::encoding::{put_string, put_varint, Fault, In};

/// A record's place in the tape's one order: the number of records before it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Seq(pub u64);

/// One moment on a writing host, on its two clocks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stamp {
    /// Unix nanoseconds on the host's wall clock.
    pub wall_ns: u64,
    /// Nanoseconds on the monotonic clock the record's writer names. Two stamps are comparable
    /// on it when their writers ran in one boot of one host and name the same clock.
    pub monotonic_ns: u64,
}

/// A SHA-256.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Digest(pub [u8; 32]);

impl Digest {
    /// The SHA-256 of some bytes.
    pub fn of(bytes: &[u8]) -> Digest {
        let mut digest = [0u8; 32];
        digest.copy_from_slice(&Sha256::digest(bytes));
        Digest(digest)
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

/// A prefix of the tape: every record before `next`, and the digest that names them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cut {
    pub next: Seq,
    pub digest: Digest,
}

impl Cut {
    /// The cut before any record. Its digest is 32 zero bytes.
    pub fn empty() -> Cut {
        Cut {
            next: Seq(0),
            digest: Digest([0; 32]),
        }
    }

    /// The cut after one more record: `SHA-256(digest ‖ tag ‖ wall ‖ monotonic ‖ fields)`, the
    /// record's tag one byte, its instants 8 bytes each, little-endian, and its fields as a
    /// segment writes them. None where the tape already holds 2^64 - 1 records.
    pub fn after(&self, at: Stamp, what: &What) -> Option<Cut> {
        let mut fields = Vec::new();
        what.put_fields(&mut fields);
        self.then(what.tag(), at, &fields)
    }

    /// [`Cut::after`], of a record whose fields are already bytes.
    pub(crate) fn then(&self, tag: u8, at: Stamp, fields: &[u8]) -> Option<Cut> {
        let next = self.next.0.checked_add(1)?;
        let mut sha256 = Sha256::new();
        sha256.update(self.digest.0);
        sha256.update([tag]);
        sha256.update(at.wall_ns.to_le_bytes());
        sha256.update(at.monotonic_ns.to_le_bytes());
        sha256.update(fields);
        let mut digest = [0u8; 32];
        digest.copy_from_slice(&sha256.finalize());
        Some(Cut {
            next: Seq(next),
            digest: Digest(digest),
        })
    }
}

/// The name of a writer on a tape: the place of the record at which it began.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RunId(pub Seq);

/// The name of a stream on a tape: the place of the record that opened it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StreamId(pub Seq);

/// A writer of records: one process, from its start to its end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Run {
    /// The process, as its host numbers it.
    pub process: u64,
    /// The clock its monotonic instants are on, in the writer's own words.
    pub monotonic_clock: String,
    pub identity: Identity,
}

/// How a writer's records came to this tape, and with that what is known of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Identity {
    /// It appended them to this tape itself, as they happened, and states its host, the boot
    /// of that host it ran in, and the digest of its own executable. One such writer holds the
    /// tape at a time.
    AtReceipt {
        host: String,
        boot: String,
        binary: Digest,
    },
    /// Another writer brought them from files this writer wrote, in a format of this name.
    /// What such files state of their writer is the format's to say; none states its host, its
    /// boot or its program. It begins, on this tape, at the first instant those files show it,
    /// and so does each of its streams.
    Imported { format: String },
}

/// A stream: what one writer reads from one origin in one grammar.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Opened {
    /// The writer that holds the stream.
    pub run: RunId,
    /// Who is at the other end.
    pub origin: String,
    /// The grammar its bytes are in.
    pub channel: String,
    pub carried: Carried,
}

/// How a stream's bytes are carried, as its writer states it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Carried {
    /// By one connection of a transport, opened to an endpoint as the transport names it. A
    /// frame's kind is the transport's own.
    Connection { transport: String, endpoint: String },
    /// Not stated: the writer's files give each frame an origin and a channel, and no
    /// connection. A frame's kind is the file format's own.
    Unstated,
}

/// One unit of a stream, as its transport delivered it or took it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Frame {
    /// The transport's own kind for it, in the transport's own numbering: a message of text, a
    /// ping, the exchange that opens a connection. The tape holds no list of kinds.
    pub kind: u8,
    pub bytes: Vec<u8>,
}

/// Why reading of a stream ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Why {
    /// The writer stopped reading, by its own rule.
    Desk,
    /// The origin closed the stream.
    Origin,
    /// The transport failed, in the transport's words.
    Failed(String),
}

/// What a record states.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum What {
    Began(Run),
    /// A writer puts no more records on the tape, and each of its streams has ended. `by` is
    /// the writer that says so, on whose clocks the record is stamped: the writer itself, as
    /// its last record, or the writer that took the tape after it and found it had not said
    /// so. Then it stopped at an instant no later than the record's.
    Stopped {
        run: RunId,
        by: RunId,
    },
    Opened(Opened),
    Received {
        stream: StreamId,
        frame: Frame,
    },
    Sent {
        stream: StreamId,
        frame: Frame,
    },
    /// Nothing is received on the stream after this record.
    Ended {
        stream: StreamId,
        why: Why,
    },
    /// A writer's own statement, on one of its own channels.
    Stated {
        run: RunId,
        channel: String,
        bytes: Vec<u8>,
    },
}

/// One record of the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Record {
    pub seq: Seq,
    /// When it happened, on the clocks of the writer it belongs to: a frame's receipt, the hand
    /// of bytes to the transport, a statement's making.
    pub at: Stamp,
    pub what: What,
}

/// The writers live and the streams open at a place of the tape: a fold of the records before
/// it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Live {
    pub runs: BTreeMap<RunId, Run>,
    pub streams: BTreeMap<StreamId, Opened>,
}

impl Live {
    /// Whether a record may stand next: the writer it names is live, and the stream it names
    /// is open.
    pub fn admits(&self, what: &What) -> bool {
        match what {
            What::Began(_) => true,
            What::Stopped { run, by } => self.runs.contains_key(run) && self.runs.contains_key(by),
            What::Opened(opened) => self.runs.contains_key(&opened.run),
            What::Received { stream, .. }
            | What::Sent { stream, .. }
            | What::Ended { stream, .. } => self.streams.contains_key(stream),
            What::Stated { run, .. } => self.runs.contains_key(run),
        }
    }

    /// Take in the record at a place. False, with nothing changed, where it may not stand
    /// there.
    pub fn take(&mut self, seq: Seq, what: &What) -> bool {
        if !self.admits(what) {
            return false;
        }
        match what {
            What::Began(run) => {
                self.runs.insert(RunId(seq), run.clone());
            }
            What::Stopped { run, .. } => {
                self.runs.remove(run);
                self.streams.retain(|_, opened| opened.run != *run);
            }
            What::Opened(opened) => {
                self.streams.insert(StreamId(seq), opened.clone());
            }
            What::Ended { stream, .. } => {
                self.streams.remove(stream);
            }
            What::Received { .. } | What::Sent { .. } | What::Stated { .. } => {}
        }
        true
    }

    /// The writers that wrote at receipt and have not stopped. A writer that takes the tape
    /// finds here the ones before it that did not say they stopped.
    pub fn at_receipt(&self) -> Vec<RunId> {
        self.runs
            .iter()
            .filter(|(_, run)| match run.identity {
                Identity::AtReceipt { .. } => true,
                Identity::Imported { .. } => false,
            })
            .map(|(name, _)| *name)
            .collect()
    }
}

// --- a record's fields as bytes -------------------------------------------------------------------
//
// The forms are stated at the head of `segment`. They are here because a cut's digest is over
// them: they are part of what a record is, whatever file holds it.

const BEGAN: u8 = 1;
const STOPPED: u8 = 2;
const OPENED: u8 = 3;
const RECEIVED: u8 = 4;
const SENT: u8 = 5;
const ENDED: u8 = 6;
const STATED: u8 = 7;

pub(crate) fn put_run(out: &mut Vec<u8>, run: &Run) {
    put_varint(out, run.process);
    put_string(out, &run.monotonic_clock);
    match &run.identity {
        Identity::AtReceipt { host, boot, binary } => {
            out.push(0);
            put_string(out, host);
            put_string(out, boot);
            out.extend_from_slice(&binary.0);
        }
        Identity::Imported { format } => {
            out.push(1);
            put_string(out, format);
        }
    }
}

pub(crate) fn put_opened(out: &mut Vec<u8>, opened: &Opened) {
    put_varint(out, opened.run.0 .0);
    put_string(out, &opened.origin);
    put_string(out, &opened.channel);
    match &opened.carried {
        Carried::Connection {
            transport,
            endpoint,
        } => {
            out.push(0);
            put_string(out, transport);
            put_string(out, endpoint);
        }
        Carried::Unstated => out.push(1),
    }
}

pub(crate) fn run_of(input: &mut In<'_>) -> Result<Run, Fault> {
    let process = input.varint()?;
    let monotonic_clock = input.string()?;
    let identity = match input.byte()? {
        0 => Identity::AtReceipt {
            host: input.string()?,
            boot: input.string()?,
            binary: input.digest()?,
        },
        1 => Identity::Imported {
            format: input.string()?,
        },
        other => return Err(Fault::Tag(other)),
    };
    Ok(Run {
        process,
        monotonic_clock,
        identity,
    })
}

pub(crate) fn opened_of(input: &mut In<'_>) -> Result<Opened, Fault> {
    Ok(Opened {
        run: RunId(Seq(input.varint()?)),
        origin: input.string()?,
        channel: input.string()?,
        carried: match input.byte()? {
            0 => Carried::Connection {
                transport: input.string()?,
                endpoint: input.string()?,
            },
            1 => Carried::Unstated,
            other => return Err(Fault::Tag(other)),
        },
    })
}

fn put_frame(out: &mut Vec<u8>, frame: &Frame) {
    out.push(frame.kind);
    out.extend_from_slice(&frame.bytes);
}

fn frame_of(input: &mut In<'_>) -> Result<Frame, Fault> {
    Ok(Frame {
        kind: input.byte()?,
        bytes: input.rest().to_vec(),
    })
}

impl What {
    /// The tag of the record's kind.
    pub(crate) fn tag(&self) -> u8 {
        match self {
            What::Began(_) => BEGAN,
            What::Stopped { .. } => STOPPED,
            What::Opened(_) => OPENED,
            What::Received { .. } => RECEIVED,
            What::Sent { .. } => SENT,
            What::Ended { .. } => ENDED,
            What::Stated { .. } => STATED,
        }
    }

    /// The record's fields, after its tag and its instants.
    pub(crate) fn put_fields(&self, out: &mut Vec<u8>) {
        match self {
            What::Began(run) => put_run(out, run),
            What::Stopped { run, by } => {
                put_varint(out, run.0 .0);
                put_varint(out, by.0 .0);
            }
            What::Opened(opened) => put_opened(out, opened),
            What::Received { stream, frame } | What::Sent { stream, frame } => {
                put_varint(out, stream.0 .0);
                put_frame(out, frame);
            }
            What::Ended { stream, why } => {
                put_varint(out, stream.0 .0);
                match why {
                    Why::Desk => out.push(0),
                    Why::Origin => out.push(1),
                    Why::Failed(words) => {
                        out.push(2);
                        put_string(out, words);
                    }
                }
            }
            What::Stated {
                run,
                channel,
                bytes,
            } => {
                put_varint(out, run.0 .0);
                put_string(out, channel);
                out.extend_from_slice(bytes);
            }
        }
    }

    /// What the fields of a record of a tag state. The fields end where the bytes do.
    pub(crate) fn of_fields(tag: u8, fields: &[u8]) -> Result<What, Fault> {
        let mut input = In { bytes: fields };
        let what = match tag {
            BEGAN => What::Began(run_of(&mut input)?),
            STOPPED => What::Stopped {
                run: RunId(Seq(input.varint()?)),
                by: RunId(Seq(input.varint()?)),
            },
            OPENED => What::Opened(opened_of(&mut input)?),
            RECEIVED => What::Received {
                stream: StreamId(Seq(input.varint()?)),
                frame: frame_of(&mut input)?,
            },
            SENT => What::Sent {
                stream: StreamId(Seq(input.varint()?)),
                frame: frame_of(&mut input)?,
            },
            ENDED => What::Ended {
                stream: StreamId(Seq(input.varint()?)),
                why: match input.byte()? {
                    0 => Why::Desk,
                    1 => Why::Origin,
                    2 => Why::Failed(input.string()?),
                    other => return Err(Fault::Tag(other)),
                },
            },
            STATED => What::Stated {
                run: RunId(Seq(input.varint()?)),
                channel: input.string()?,
                bytes: input.rest().to_vec(),
            },
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(what)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(identity: Identity) -> Run {
        Run {
            process: 7,
            monotonic_clock: "a clock".to_owned(),
            identity,
        }
    }

    fn at_receipt() -> Identity {
        Identity::AtReceipt {
            host: "host".to_owned(),
            boot: "boot".to_owned(),
            binary: Digest::of(b"binary"),
        }
    }

    fn opened(run: RunId) -> What {
        What::Opened(Opened {
            run,
            origin: "origin".to_owned(),
            channel: "channel".to_owned(),
            carried: Carried::Connection {
                transport: "transport".to_owned(),
                endpoint: "endpoint".to_owned(),
            },
        })
    }

    fn imported() -> Identity {
        Identity::Imported {
            format: "a format".to_owned(),
        }
    }

    fn received(stream: StreamId) -> What {
        What::Received {
            stream,
            frame: Frame {
                kind: 1,
                bytes: b"bytes".to_vec(),
            },
        }
    }

    #[test]
    fn what_is_live_is_a_fold_of_the_records() {
        let mut live = Live::default();
        let first = RunId(Seq(0));
        let stream = StreamId(Seq(1));
        // Nothing is live, so nothing but a beginning may stand.
        assert!(!live.take(Seq(0), &opened(first)));
        assert!(!live.take(Seq(0), &received(stream)));
        assert!(live.take(Seq(0), &What::Began(run(at_receipt()))));
        assert!(live.take(Seq(1), &opened(first)));
        assert!(live.take(Seq(2), &received(stream)));
        assert_eq!(live.at_receipt(), [first]);
        // A second writer takes the tape and says the first stopped: its stream goes with it.
        let second = RunId(Seq(3));
        assert!(live.take(Seq(3), &What::Began(run(imported()))));
        assert!(!live.take(
            Seq(4),
            &What::Stopped {
                run: first,
                by: RunId(Seq(9))
            }
        ));
        assert!(live.take(
            Seq(4),
            &What::Stopped {
                run: first,
                by: second
            }
        ));
        assert!(!live.take(Seq(5), &received(stream)));
        assert!(!live.take(
            Seq(5),
            &What::Stated {
                run: first,
                channel: "clock".to_owned(),
                bytes: Vec::new()
            }
        ));
        assert!(live.streams.is_empty());
        // An imported writer is not one that held the tape.
        assert!(live.at_receipt().is_empty());
        assert_eq!(live.runs.keys().collect::<Vec<_>>(), [&second]);
    }

    #[test]
    fn a_cut_s_digest_is_the_chain_of_its_records() {
        let at = Stamp {
            wall_ns: 0x0102_0304_0506_0708,
            monotonic_ns: 9,
        };
        let what = What::Stated {
            run: RunId(Seq(0)),
            channel: "c".to_owned(),
            bytes: b"xy".to_vec(),
        };
        let cut = Cut::empty().after(at, &what).unwrap();
        // The digest of no records, the tag, the two instants, then the run's name, the
        // channel as its length and its bytes, and the statement's bytes.
        let mut bytes = vec![0u8; 32];
        bytes.push(7);
        bytes.extend_from_slice(&[8, 7, 6, 5, 4, 3, 2, 1]);
        bytes.extend_from_slice(&[9, 0, 0, 0, 0, 0, 0, 0]);
        bytes.extend_from_slice(&[0, 1, b'c', b'x', b'y']);
        assert_eq!(cut.next, Seq(1));
        assert_eq!(cut.digest, Digest::of(&bytes));
        // Another instant, another record or another prefix is another digest.
        let later = Stamp {
            wall_ns: at.wall_ns,
            monotonic_ns: 10,
        };
        assert_ne!(Cut::empty().after(later, &what).unwrap().digest, cut.digest);
        assert_ne!(cut.after(at, &what).unwrap().digest, cut.digest);
        let full = Cut {
            next: Seq(u64::MAX),
            digest: cut.digest,
        };
        assert_eq!(full.after(at, &what), None);
    }

    #[test]
    fn a_record_s_fields_are_read_back_and_end_where_they_end() {
        let all = [
            What::Began(run(at_receipt())),
            What::Began(run(imported())),
            What::Stopped {
                run: RunId(Seq(3)),
                by: RunId(Seq(300)),
            },
            opened(RunId(Seq(5))),
            What::Opened(Opened {
                run: RunId(Seq(5)),
                origin: "origin".to_owned(),
                channel: "channel".to_owned(),
                carried: Carried::Unstated,
            }),
            received(StreamId(Seq(6))),
            What::Sent {
                stream: StreamId(Seq(6)),
                frame: Frame {
                    kind: 9,
                    bytes: Vec::new(),
                },
            },
            What::Ended {
                stream: StreamId(Seq(6)),
                why: Why::Failed("reset".to_owned()),
            },
            What::Ended {
                stream: StreamId(Seq(6)),
                why: Why::Origin,
            },
            What::Stated {
                run: RunId(Seq(0)),
                channel: "clock".to_owned(),
                bytes: Vec::new(),
            },
        ];
        for what in all {
            let mut fields = Vec::new();
            what.put_fields(&mut fields);
            assert_eq!(What::of_fields(what.tag(), &fields), Ok(what.clone()));
            // A kind whose fields have a fixed end refuses a byte after them.
            let fixed = !matches!(
                what,
                What::Received { .. } | What::Sent { .. } | What::Stated { .. }
            );
            if fixed {
                fields.push(0);
                assert_eq!(What::of_fields(what.tag(), &fields), Err(Fault::Long));
            }
        }
        assert_eq!(What::of_fields(0, &[]), Err(Fault::Tag(0)));
        assert_eq!(What::of_fields(8, &[]), Err(Fault::Tag(8)));
        assert_eq!(What::of_fields(RECEIVED, &[6]), Err(Fault::Short));
        assert_eq!(What::of_fields(ENDED, &[6, 3]), Err(Fault::Tag(3)));
    }
}
