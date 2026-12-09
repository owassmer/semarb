//! The door: each record the tape's reader delivers, passed as what it is.
//!
//! A record is one of five things, and nothing else:
//!
//! - **a frame of a flow the kernel reads**, made into the kernel's input for a frame
//!   (`exact::evidence::Arrived`): a unit of a stream, whole at its end and read by its
//!   channel's description in its direction (what the origin sent, or the act the desk sent),
//!   or a statement on one of the desk's own channels, read by the kernel's own form;
//! - **a part of a unit**, which is whole at its end;
//! - **one of a transport's own frames**: the connection's addresses, the peer's verification,
//!   a backlog of reads, a session's own exchange;
//! - **the fault a transport recorded**, at the extent it observed;
//! - **the tape's own custody**: a writer's beginning and its stop, a stream's opening and its
//!   end, the tape's statement that a hand-over waited for room, a writer's statement of why it
//!   stops, and a process's statement of its source (`tape::source`), the writer's own or a desk
//!   process's.
//!
//! Each of the last four is made into the kernel's input for a record that is no frame
//! (`exact::evidence::Unframed`): it establishes nothing of the world, and the view's cut and the
//! time the tape proves still move past it. Either input names its record's writer: the run, by
//! the place of the record that began it, and the clock the record's stamp is on.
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
use exact::evidence::{Arrived, BootClock, Ends, Flow, Projected, Stamp, Unframed, Writer};
use exact::num::Mag;
use exact::opt::Opt;
use exact::schema::Digest;
use exact::text::Text;
use exact::tree::Node;
use tape::directory::Delivered;
use tape::encoding::Fault;
use tape::receipt::{Held, HELD, STOPPING};
use tape::record::{Opened, Run, RunId, StreamId, What, Why};
use tape::source::{Source, SOURCE};

use crate::{forecast, statement};

/// The channel the desk states its instructions on, each read by the kernel's own form.
pub const INSTRUCTS_ON: &str = "desk/instructs";

/// The channel the custodian states what it sends on (its tie of a hand-off before the bytes
/// leave, and what came of the write), each read by the kernel's own form.
pub const SENDS_ON: &str = "custodian/sends";

/// The channel a desk process states its source on (`tape::source`), through the writer's
/// submissions: the program it is, the source it was built from, and every input it reads by.
pub const DESK_SOURCE: &str = "desk/source";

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
    /// A frame of a flow the kernel reads: its input for a frame, with how it is not of its
    /// grammar where it is not.
    Arrived {
        arrived: Arrived,
        not_of_its_grammar: Option<NotOfItsGrammar>,
    },
    /// What a stream carries beside its whole units, with the kernel's input for a record that
    /// is no frame.
    Carried {
        carried: Carried,
        unframed: Unframed,
    },
    /// The tape's own custody, with the kernel's input for a record that is no frame.
    Custody {
        custody: Custody,
        unframed: Unframed,
    },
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
    /// A process's statement of its source, on the channel it was stated on: the writer's own
    /// ([`SOURCE`]) or a desk process's ([`DESK_SOURCE`]).
    Source { channel: String, source: Source },
    /// A desk read submitted to the custodian and decoded in its own grammar.
    Forecast(Result<Box<forecast::Forecast>, Fault>),
    /// A writer's statement of why it stops, stated as its stop began.
    Stopping { why: String },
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
    /// A process's statement of its source, not of its form.
    Source { channel: String, fault: Fault },
    /// A writer's statement of why it stops that is not text.
    Stopping { fault: Fault },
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
pub fn stamp_of(at: tape::record::Stamp) -> Stamp {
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
pub fn clock_of(writer: &Run) -> BootClock {
    BootClock {
        host: text(&writer.host),
        boot: text(&writer.boot),
        clock: text(&writer.monotonic_clock),
    }
}

/// A record's writer as the kernel names it: its run, by the place of the record that began it,
/// and the clock the record's stamp is on.
fn writer_of(delivered: &Delivered) -> Writer {
    Writer {
        run: Mag::from_u64(delivered.run.0 .0),
        clock: clock_of(&delivered.writer),
    }
}

/// Where a record stands for the kernel: its place on the tape, when it happened on its writer's
/// clocks, and its writer.
struct At {
    position: Mag,
    stamp: Stamp,
    writer: Writer,
}

impl At {
    /// The kernel's input for a frame of a flow at this record: the stream it came on, none for a
    /// statement on a writer's own channel; what it is called, where it is a statement of the
    /// desk's own; the public identifier of the key that authenticated its unit, where framing
    /// read one from wire's markers; and what its codec made of its bytes.
    fn arrived(
        self,
        flow: Flow,
        stream: Opt<Mag>,
        identity: Opt<Digest>,
        credential: Opt<Text>,
        frame: Projected,
    ) -> Arrived {
        Arrived::from_delivered(
            self.position,
            flow,
            stream,
            self.stamp,
            self.writer,
            identity,
            credential,
            frame,
        )
    }

    /// The kernel's input for a record that is no frame, at this record: whether it begins its
    /// writer's run, and what it says has ended.
    fn unframed(self, begins: bool, ends: Ends) -> Unframed {
        Unframed::from_delivered(self.position, self.stamp, self.writer, begins, ends)
    }
}

/// A stream, by the kernel's name for it: the place of the record that opened it.
fn stream_name(stream: StreamId) -> Mag {
    Mag::from_u64(stream.0 .0)
}

/// What a frame of a stream is, from what framing read of it: a whole unit, the kernel's input
/// for a frame of its flow; or what the stream carries beside its units.
fn passed(read: Read, stream: StreamId, way: Way, kind: u8, flow: Flow, at: At) -> Passed {
    match read {
        Read::Whole { tree, credential } => {
            let credential = match credential {
                Some(value) => Opt::Some { value },
                None => Opt::None,
            };
            let on = Opt::Some {
                value: stream_name(stream),
            };
            match tree {
                Ok(root) => Passed::Arrived {
                    arrived: at.arrived(flow, on, Opt::None, credential, Projected::Tree { root }),
                    not_of_its_grammar: None,
                },
                Err(refusal) => Passed::Arrived {
                    arrived: at.arrived(
                        flow,
                        on,
                        Opt::None,
                        credential,
                        Projected::NotOfItsGrammar,
                    ),
                    not_of_its_grammar: Some(NotOfItsGrammar::Codec(refusal)),
                },
            }
        }
        Read::Part => Passed::Carried {
            carried: Carried::Part { stream, way },
            unframed: at.unframed(false, Ends::Nothing),
        },
        Read::Transport { tree } => Passed::Carried {
            carried: Carried::Transport {
                stream,
                way,
                kind,
                tree,
            },
            unframed: at.unframed(false, Ends::Nothing),
        },
        Read::Malformed { tree } => Passed::Carried {
            carried: Carried::Malformed { stream, tree },
            unframed: at.unframed(false, Ends::Nothing),
        },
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

    /// The grammar of what the desk sends an origin on a channel, as the catalog describes it,
    /// where it describes it: what an act on that channel is written in.
    pub fn sent_grammar(&self, origin: &str, channel: &str) -> Option<&codec::Grammar> {
        self.catalog
            .sent_channel(origin, channel)
            .map(|described| &described.grammar)
    }

    /// The catalog the door reads streams by.
    pub fn into_catalog(self) -> LoadedCatalog {
        self.catalog
    }

    /// What a record is. Records are given in the tape's order, from its first.
    pub fn take(&mut self, delivered: &Delivered) -> Result<Passed, Refused> {
        let record = &delivered.record;
        let at = At {
            position: Mag::from_u64(record.seq.0),
            stamp: stamp_of(record.at),
            writer: writer_of(delivered),
        };
        match &record.what {
            What::Began(_) => Ok(Passed::Custody {
                custody: Custody::Began,
                unframed: at.unframed(true, Ends::Nothing),
            }),
            What::Stopped { run, .. } => {
                self.streams.retain(|_, open| open.run != *run);
                self.refused.retain(|_, (of, _)| of != run);
                Ok(Passed::Custody {
                    custody: Custody::Stopped,
                    unframed: at.unframed(
                        false,
                        Ends::Run {
                            run: Mag::from_u64(run.0 .0),
                        },
                    ),
                })
            }
            What::Opened(opened) => self.opened(StreamId(record.seq), opened, at),
            What::Received { stream, frame } => {
                let open = self.open(*stream)?;
                let flow = Flow::Received {
                    origin: open.origin.clone(),
                    channel: open.channel.clone(),
                };
                let read = open.reader.received(frame.kind, &frame.bytes);
                Ok(passed(read, *stream, Way::Received, frame.kind, flow, at))
            }
            What::Sent { stream, frame } => {
                let open = self.open(*stream)?;
                let flow = Flow::Sent {
                    origin: open.origin.clone(),
                    channel: open.channel.clone(),
                };
                let read = open.reader.sent(record.seq.0, frame.kind, &frame.bytes);
                Ok(passed(read, *stream, Way::Sent, frame.kind, flow, at))
            }
            What::Ended { stream, why } => {
                self.open(*stream)?;
                self.streams.remove(stream);
                Ok(Passed::Custody {
                    custody: Custody::Ended {
                        stream: *stream,
                        why: why.clone(),
                    },
                    unframed: at.unframed(
                        false,
                        Ends::Stream {
                            stream: stream_name(*stream),
                        },
                    ),
                })
            }
            What::Stated { channel, bytes, .. } => stated(channel, bytes, at),
        }
    }

    /// A stream opened: its reader, or its refusal by name.
    fn opened(&mut self, stream: StreamId, opened: &Opened, at: At) -> Result<Passed, Refused> {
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
                Ok(Passed::Custody {
                    custody: Custody::Opened {
                        stream,
                        opened: opened.clone(),
                    },
                    unframed: at.unframed(false, Ends::Nothing),
                })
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
/// own form; the tape's own statement of a hold; a writer's statement of why it stops; a process's
/// statement of its source; or on no channel anything reads. A statement of the desk's or the
/// custodian's is called by the SHA-256 of its bytes, which the door gives beside it, since the
/// kernel reads trees and not bytes: an instruction's is its identity, and the statement of the
/// word a run acts under roots the desk's chain of acts whose effect outlives their sending.
fn stated(channel: &str, bytes: &[u8], at: At) -> Result<Passed, Refused> {
    if channel == INSTRUCTS_ON || channel == SENDS_ON {
        let (frame, not_of_its_grammar) = match statement::tree_of(bytes) {
            Ok(root) => (Projected::Tree { root }, None),
            Err(fault) => (
                Projected::NotOfItsGrammar,
                Some(NotOfItsGrammar::Statement(fault)),
            ),
        };
        let identity = Opt::Some {
            value: statement::identity(bytes),
        };
        let flow = Flow::Stated {
            channel: text(channel),
        };
        // The desk's own statements are no origin's units: no key authenticated them.
        Ok(Passed::Arrived {
            arrived: at.arrived(flow, Opt::None, identity, Opt::None, frame),
            not_of_its_grammar,
        })
    } else if channel == forecast::CHANNEL {
        Ok(Passed::Custody {
            custody: Custody::Forecast(forecast::Forecast::of(bytes).map(Box::new)),
            unframed: at.unframed(false, Ends::Nothing),
        })
    } else if channel == HELD {
        match Held::of(bytes) {
            Ok(held) => Ok(Passed::Custody {
                custody: Custody::Held(held),
                unframed: at.unframed(false, Ends::Nothing),
            }),
            Err(fault) => Err(Refused::Hold { fault }),
        }
    } else if channel == STOPPING {
        match std::str::from_utf8(bytes) {
            Ok(why) => Ok(Passed::Custody {
                custody: Custody::Stopping {
                    why: why.to_owned(),
                },
                unframed: at.unframed(false, Ends::Nothing),
            }),
            Err(_) => Err(Refused::Stopping { fault: Fault::Utf8 }),
        }
    } else if channel == SOURCE || channel == DESK_SOURCE {
        match Source::of(bytes) {
            Ok(source) => Ok(Passed::Custody {
                custody: Custody::Source {
                    channel: channel.to_owned(),
                    source,
                },
                unframed: at.unframed(false, Ends::Nothing),
            }),
            Err(fault) => Err(Refused::Source {
                channel: channel.to_owned(),
                fault,
            }),
        }
    } else {
        Err(Refused::Statement {
            channel: channel.to_owned(),
        })
    }
}
