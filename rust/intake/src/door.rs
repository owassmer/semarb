//! The door: each record the tape's reader delivers, passed as what it is.
//!
//! A record is one of five things, and nothing else:
//!
//! - **a frame of a flow the kernel reads**, made into the kernel's one input
//!   (`exact::evidence::Arrived`): a unit of a stream, whole at its end and read by its
//!   channel's description in its direction (what the origin sent, or the act the desk sent),
//!   or a statement on one of the desk's own channels, read by the kernel's own form;
//! - **a part of a unit**, which is whole at its end;
//! - **one of a transport's own frames**: the connection's addresses, the peer's verification,
//!   a backlog of reads, a session's own exchange;
//! - **the fault a transport recorded**, at the extent it observed;
//! - **the tape's own custody**: a writer's beginning and its stop, a stream's opening and its
//!   end, and the tape's statement that a hand-over waited for room.
//!
//! Every frame has its reader. A stream whose channel the catalog does not describe in both
//! directions, or whose transport is none of the codec's, and a statement on a channel that is
//! neither the desk's nor the custodian's nor the tape's own, are refused, by name: no tape with
//! a channel nobody reads passes the door. What a frame is to its transport is framing's to say
//! (`codec::framing`), from the stream's transport and the frame's kind; what a whole unit
//! establishes is the kernel's.
//!
//! The door reads a tape from its first record, so it sees every stream open.

use std::collections::BTreeMap;

use codec::framing::{Read, SetUp, Stream};
use codec::rows_description::LoadedCatalog;
use codec::Refusal;
use exact::evidence::{Arrived, BootClock, Flow, Projected, Stamp};
use exact::num::Mag;
use exact::opt::Opt;
use exact::text::Text;
use exact::tree::Node;
use tape::directory::Delivered;
use tape::encoding::Fault;
use tape::receipt::{Held, HELD};
use tape::record::{Opened, Run, RunId, StreamId, What, Why};

use crate::statement;

/// The channel the desk states its instructions on, each read by the kernel's own form.
pub const INSTRUCTS_ON: &str = "desk/instructs";

/// The channel the custodian states what it sends on (its tie of a hand-off before the bytes
/// leave, and what came of the write), each read by the kernel's own form.
pub const SENDS_ON: &str = "custodian/sends";

/// Which way a frame on a stream went.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Way {
    /// What the origin sent.
    Received,
    /// What the desk sent the origin.
    Sent,
}

/// How a frame is not of its grammar: the codec's words for a unit of a stream, or the fault of
/// a statement on the desk's own channels against the kernel's own form.
pub enum NotOfItsGrammar {
    Codec(Refusal),
    Statement(Fault),
}

/// What a record is, as the door passes it.
pub enum Passed {
    /// A frame of a flow the kernel reads: its one input, with how it is not of its grammar
    /// where it is not.
    Arrived {
        arrived: Arrived,
        not_of_its_grammar: Option<NotOfItsGrammar>,
    },
    /// What a stream carries beside its whole units.
    Carried(Carried),
    /// The tape's own custody.
    Custody(Custody),
}

/// What a stream carries beside its whole units: a part of one, a frame of its transport's own,
/// or a fault its transport recorded.
pub enum Carried {
    /// A part of a unit on a stream, one way: the unit is whole at its end.
    Part { stream: StreamId, way: Way },
    /// One of a transport's own frames on a stream, one way, of a kind in that direction's
    /// numbering: its tree in the transport's grammar, or the codec's words where its bytes are
    /// not of the transport's form.
    Transport {
        stream: StreamId,
        way: Way,
        kind: u8,
        tree: Result<Node, Refusal>,
    },
    /// The fault a transport recorded on a stream, at the extent it observed: its tree in the
    /// transport's grammar, or the codec's words where its bytes are not of the transport's form.
    Malformed {
        stream: StreamId,
        tree: Result<Node, Refusal>,
    },
}

/// The tape's own custody.
pub enum Custody {
    /// A writer's beginning.
    Began,
    /// A writer stopped, and with it every stream it held.
    Stopped,
    /// A stream opened, with its reader.
    Opened { stream: StreamId, opened: Opened },
    /// A stream ended, and why.
    Ended { stream: StreamId, why: Why },
    /// A hand-over waited for room.
    Held(Held),
}

/// Why the door refuses a record: the tape holds what no reader reads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    /// A stream with no reader in one of its directions, or over no transport the codec
    /// reads: by name, as framing states it. A frame or an end on it is refused the same.
    Stream { stream: StreamId, set_up: SetUp },
    /// A statement on a channel that is neither the desk's, the custodian's nor the tape's.
    Statement { channel: String },
    /// A frame or an end on a stream the door did not see open.
    Unopened { stream: StreamId },
    /// The tape's own statement of a hold, not of its form.
    Hold { fault: Fault },
}

/// A stream being read: whose it is, its flow's names, and its reader.
struct Open {
    run: RunId,
    origin: Text,
    channel: Text,
    reader: Stream,
}

/// The door, over a catalog: the readers of the streams open at the record it is at.
pub struct Door {
    catalog: LoadedCatalog,
    streams: BTreeMap<StreamId, Open>,
    refused: BTreeMap<StreamId, (RunId, SetUp)>,
}

/// When a record happened, as the kernel holds it.
fn stamp_of(at: tape::record::Stamp) -> Stamp {
    Stamp {
        wall_ns: Mag::from_u64(at.wall_ns),
        monotonic_ns: Mag::from_u64(at.monotonic_ns),
    }
}

fn text(name: &str) -> Text {
    Text::from_bytes(name.as_bytes())
}

/// The clock a record's monotonic reading is of: its writer's, by the writer's host, its boot and
/// the clock's name.
fn clock_of(writer: &Run) -> BootClock {
    BootClock {
        host: text(&writer.host),
        boot: text(&writer.boot),
        clock: text(&writer.monotonic_clock),
    }
}

/// What a frame of a stream is, from what framing read of it.
fn passed(
    read: Read,
    stream: StreamId,
    way: Way,
    kind: u8,
    made: impl FnOnce(Projected) -> Arrived,
) -> Passed {
    match read {
        Read::Whole { tree } => match tree {
            Ok(root) => Passed::Arrived {
                arrived: made(Projected::Tree { root }),
                not_of_its_grammar: None,
            },
            Err(refusal) => Passed::Arrived {
                arrived: made(Projected::NotOfItsGrammar),
                not_of_its_grammar: Some(NotOfItsGrammar::Codec(refusal)),
            },
        },
        Read::Part => Passed::Carried(Carried::Part { stream, way }),
        Read::Transport { tree } => Passed::Carried(Carried::Transport {
            stream,
            way,
            kind,
            tree,
        }),
        Read::Malformed { tree } => Passed::Carried(Carried::Malformed { stream, tree }),
    }
}

impl Door {
    /// The door at a tape's first record, reading its streams by this catalog.
    pub fn new(catalog: LoadedCatalog) -> Door {
        Door {
            catalog,
            streams: BTreeMap::new(),
            refused: BTreeMap::new(),
        }
    }

    /// The catalog the door reads streams by.
    pub fn into_catalog(self) -> LoadedCatalog {
        self.catalog
    }

    /// What a record is. Records are given in the tape's order, from its first.
    pub fn take(&mut self, delivered: &Delivered) -> Result<Passed, Refused> {
        let record = &delivered.record;
        let position = Mag::from_u64(record.seq.0);
        let stamp = stamp_of(record.at);
        match &record.what {
            What::Began(_) => Ok(Passed::Custody(Custody::Began)),
            What::Stopped { run, .. } => {
                self.streams.retain(|_, open| open.run != *run);
                self.refused.retain(|_, (of, _)| of != run);
                Ok(Passed::Custody(Custody::Stopped))
            }
            What::Opened(opened) => self.opened(StreamId(record.seq), opened),
            What::Received { stream, frame } => {
                let open = self.open(*stream)?;
                let flow = Flow::Received {
                    origin: open.origin.clone(),
                    channel: open.channel.clone(),
                };
                let read = open.reader.received(frame.kind, &frame.bytes);
                let clock = clock_of(&delivered.writer);
                Ok(passed(read, *stream, Way::Received, frame.kind, |frame| {
                    Arrived::from_delivered(position, flow, stamp, clock, Opt::None, frame)
                }))
            }
            What::Sent { stream, frame } => {
                let open = self.open(*stream)?;
                let flow = Flow::Sent {
                    origin: open.origin.clone(),
                    channel: open.channel.clone(),
                };
                let read = open.reader.sent(record.seq.0, frame.kind, &frame.bytes);
                let clock = clock_of(&delivered.writer);
                Ok(passed(read, *stream, Way::Sent, frame.kind, |frame| {
                    Arrived::from_delivered(position, flow, stamp, clock, Opt::None, frame)
                }))
            }
            What::Ended { stream, why } => {
                self.open(*stream)?;
                self.streams.remove(stream);
                Ok(Passed::Custody(Custody::Ended {
                    stream: *stream,
                    why: why.clone(),
                }))
            }
            What::Stated { channel, bytes, .. } => {
                stated(channel, bytes, position, stamp, &delivered.writer)
            }
        }
    }

    /// A stream opened: its reader, or its refusal by name.
    fn opened(&mut self, stream: StreamId, opened: &Opened) -> Result<Passed, Refused> {
        match Stream::of(
            &self.catalog,
            &opened.origin,
            &opened.channel,
            &opened.transport,
        ) {
            Ok(reader) => {
                self.streams.insert(
                    stream,
                    Open {
                        run: opened.run,
                        origin: text(&opened.origin),
                        channel: text(&opened.channel),
                        reader,
                    },
                );
                Ok(Passed::Custody(Custody::Opened {
                    stream,
                    opened: opened.clone(),
                }))
            }
            Err(set_up) => {
                self.refused.insert(stream, (opened.run, set_up.clone()));
                Err(Refused::Stream { stream, set_up })
            }
        }
    }

    /// The stream a frame or an end is on, being read.
    fn open(&mut self, stream: StreamId) -> Result<&mut Open, Refused> {
        if let Some((_, set_up)) = self.refused.get(&stream) {
            return Err(Refused::Stream {
                stream,
                set_up: set_up.clone(),
            });
        }
        self.streams
            .get_mut(&stream)
            .ok_or(Refused::Unopened { stream })
    }
}

/// What a statement is: a frame of the desk's or the custodian's channel, read by the kernel's
/// own form, on its writer's clock; the tape's own statement of a hold; or on no channel anything
/// reads. An instruction is called by the SHA-256 of its bytes, which the door gives beside it,
/// since the kernel reads trees and not bytes.
fn stated(
    channel: &str,
    bytes: &[u8],
    position: Mag,
    stamp: Stamp,
    writer: &Run,
) -> Result<Passed, Refused> {
    if channel == INSTRUCTS_ON || channel == SENDS_ON {
        let (frame, not_of_its_grammar) = match statement::tree_of(bytes) {
            Ok(root) => (Projected::Tree { root }, None),
            Err(fault) => (
                Projected::NotOfItsGrammar,
                Some(NotOfItsGrammar::Statement(fault)),
            ),
        };
        let identity = if channel == INSTRUCTS_ON {
            Opt::Some {
                value: statement::identity(bytes),
            }
        } else {
            Opt::None
        };
        let flow = Flow::Stated {
            channel: text(channel),
        };
        let clock = clock_of(writer);
        Ok(Passed::Arrived {
            arrived: Arrived::from_delivered(position, flow, stamp, clock, identity, frame),
            not_of_its_grammar,
        })
    } else if channel == HELD {
        match Held::of(bytes) {
            Ok(held) => Ok(Passed::Custody(Custody::Held(held))),
            Err(fault) => Err(Refused::Hold { fault }),
        }
    } else {
        Err(Refused::Statement {
            channel: channel.to_owned(),
        })
    }
}
