//! The count: every record of a tape through the fold, filed under what it is.
//!
//! Each record of a tape is counted once, under exactly one of: what the kernel's fold gave of a
//! frame of a flow (each assertion by its force; a repair owed, by the description that was read;
//! the desk's instruction as the fold judged it, the custodian's tie by its verdict, and its
//! attempts and withholds by how the fold judged each use), a record the fold had taken already,
//! a part of a unit, one of a transport's own frames, the fault a transport recorded, or the
//! tape's own custody. A mark that matched is counted beside them, and so is
//! each act a record's reading expired.
//!
//! A tape with a channel nobody reads is not counted. Its set-up is refused, naming every such
//! channel once, and no record of it is folded: what the tape holds is read whole or not read. A
//! count kept while a tape is followed takes each record as the fold gives it, and it is the
//! count of the tape read whole.

use std::collections::BTreeMap;
use std::fmt;
use std::path::Path;

use codec::rows_description::LoadedCatalog;
use exact::evidence::{Flow, Reading};
use exact::text::Text;
use exact::view::{Force, Gave, Judged, Used, Verdict, View};
use tape::directory::{self, Delivery, Reader};
use tape::record::{StreamId, Why};

use crate::door::{Carried, Custody, Door, Refused, Way};
use crate::fold::{Fold, NotTaken, Took};

/// Which way a flow goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Going {
    /// What an origin sent.
    Received,
    /// What the desk sent an origin: its acts.
    Sent,
    /// What a writer stated on a channel of its own.
    Stated,
}

fn going(way: Way) -> Going {
    match way {
        Way::Received => Going::Received,
        Way::Sent => Going::Sent,
    }
}

/// A flow by its names: which way, the origin (none for a statement), and the channel.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct FlowName {
    pub going: Going,
    pub origin: String,
    pub channel: String,
}

fn name(text: &Text) -> String {
    String::from_utf8_lossy(text.bytes()).into_owned()
}

fn flow_name(flow: &Flow) -> FlowName {
    match flow {
        Flow::Received { origin, channel } => FlowName {
            going: Going::Received,
            origin: name(origin),
            channel: name(channel),
        },
        Flow::Sent { origin, channel } => FlowName {
            going: Going::Sent,
            origin: name(origin),
            channel: name(channel),
        },
        Flow::Stated { channel } => FlowName {
            going: Going::Stated,
            origin: String::new(),
            channel: name(channel),
        },
    }
}

/// The description a repair owed is against.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Against {
    /// The codec's grammar.
    Codec,
    /// The channel's: no description is of the flow, or its telling leads to no row.
    Channel,
    /// A row, by its index.
    Row(usize),
    /// The kernel's own form of a statement on one of the desk's own channels.
    Statement,
}

fn against(reading: &Reading) -> Against {
    match reading {
        Reading::Codec => Against::Codec,
        Reading::Channel => Against::Channel,
        Reading::Row { index } => Against::Row(*index),
        Reading::Statement => Against::Statement,
    }
}

/// How the fold judged the desk's instructions, each at its record.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Judgements {
    pub admitted: u64,
    pub refused: u64,
    pub unmeetable: u64,
    pub again: u64,
}

/// How the fold judged the custodian's ties, each at its place.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Verdicts {
    pub eligible: u64,
    pub late: u64,
    pub not_awaited: u64,
}

/// How the fold judged uses of the right to send an act.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Uses {
    pub permitted: u64,
    pub not_permitted: u64,
    pub no_right: u64,
}

impl Uses {
    fn took(&mut self, used: &Used) {
        match used {
            Used::Permitted => self.permitted += 1,
            Used::NotPermitted => self.not_permitted += 1,
            Used::NoRight => self.no_right += 1,
        }
    }
}

/// What the kernel's fold gave of the frames of one flow.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OfFlow {
    /// Frames of the flow the fold applied.
    pub frames: u64,
    /// Assertions those frames established, by their force.
    pub constitutive: u64,
    pub reportive: u64,
    /// Repairs owed, by the description each was read against.
    pub owed: BTreeMap<Against, u64>,
    /// The desk's instructions, by how the fold judged each.
    pub instructed: Judgements,
    /// The custodian's ties, by verdict.
    pub tied: Verdicts,
    /// The custodian's attempts, and its withholds, by how the fold judged each use.
    pub attempted: Uses,
    pub withheld: Uses,
    /// The custodian's statements of what its run carries.
    pub holdings: u64,
    /// The custodian's statements of the connections its run opens.
    pub openings: u64,
    /// The custodian's statements of the word its run was started on to act.
    pub words: u64,
}

impl OfFlow {
    fn gave(&mut self, gave: &Gave) {
        self.frames += 1;
        match gave {
            Gave::World { held } => {
                for one in held {
                    match one.force() {
                        Force::Constitutive => self.constitutive += 1,
                        Force::Reportive => self.reportive += 1,
                    }
                }
            }
            Gave::Owed { owed } => *self.owed.entry(against(owed.reading())).or_insert(0) += 1,
            Gave::Instructed {
                instruction: _,
                judged,
            } => match judged {
                Judged::Admitted => self.instructed.admitted += 1,
                Judged::Refused { why: _ } => self.instructed.refused += 1,
                Judged::Unmeetable => self.instructed.unmeetable += 1,
                Judged::Again => self.instructed.again += 1,
            },
            Gave::Tied { tie: _, verdict } => match verdict {
                Verdict::Eligible { deadline: _ } => self.tied.eligible += 1,
                Verdict::Late => self.tied.late += 1,
                Verdict::NotAwaited => self.tied.not_awaited += 1,
            },
            Gave::Attempted {
                attempt: _,
                used,
                asks: _,
            } => self.attempted.took(used),
            Gave::Withheld { withhold: _, used } => self.withheld.took(used),
            Gave::Holding { holding: _ } => self.holdings += 1,
            Gave::Opening { opening: _ } => self.openings += 1,
            Gave::Word { word: _ } => self.words += 1,
        }
    }
}

/// A transport's own frames of one kind, or its recorded faults: how many, and how many of them
/// were not of the transport's form.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OfTransport {
    pub frames: u64,
    pub not_of_its_form: u64,
}

/// How streams ended.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Ends {
    /// The desk stopped reading, by its own rule.
    pub desk: u64,
    /// The origin closed the stream.
    pub origin: u64,
    /// The transport failed.
    pub failed: u64,
}

/// The tape's own custody.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OfCustody {
    pub began: u64,
    pub stopped: u64,
    pub opened: u64,
    pub ended: Ends,
    /// Hand-overs that waited for room, and the nanoseconds they waited on the monotonic clock.
    pub held: u64,
    pub held_ns: u64,
    /// Statements a process made of its source.
    pub sources: u64,
    pub forecasts: u64,
    pub malformed_forecasts: u64,
    /// Statements a writer made of why it stops.
    pub stopping: u64,
}

/// Every record of a tape, filed under what it is.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Count {
    /// Every record the tape's reader delivered.
    pub records: u64,
    /// Marks that matched.
    pub marks: u64,
    /// What the fold gave of each flow's frames.
    pub flows: BTreeMap<FlowName, OfFlow>,
    /// Parts of units, by the flow of the stream they are on.
    pub parts: BTreeMap<FlowName, u64>,
    /// A transport's own frames, by the transport, the way they went and the kind.
    pub transport: BTreeMap<(String, Going, u8), OfTransport>,
    /// Faults the transports recorded, by the transport.
    pub malformed: BTreeMap<String, OfTransport>,
    /// The tape's own custody.
    pub custody: OfCustody,
    /// Records before the view's cut, which the fold had taken already: neither the door nor the
    /// view moved for them.
    pub not_after: u64,
    /// Acts of the desk's that a record's reading expired while they awaited a tie: a frame's
    /// reading, or any other record's.
    pub expired: u64,
    /// The stream each frame is on: its received flow's names and its transport.
    streams: BTreeMap<StreamId, (String, String, String)>,
}

/// Why a tape is not counted.
#[derive(Debug)]
pub enum NotCounted {
    /// Its records could not be read.
    Tape(directory::Error),
    /// It holds channels nobody reads: each refusal, each channel named once.
    SetUp(Vec<Refused>),
    /// The fold took one of its records no further.
    Fold(NotTaken),
}

impl fmt::Display for NotCounted {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NotCounted::Tape(error) => write!(f, "the tape could not be read: {error}"),
            NotCounted::SetUp(refused) => {
                writeln!(f, "the tape holds what no reader reads:")?;
                for one in refused {
                    writeln!(f, "  {one:?}")?;
                }
                Ok(())
            }
            NotCounted::Fold(not_taken) => {
                write!(f, "the fold took a record no further: {not_taken}")
            }
        }
    }
}

impl std::error::Error for NotCounted {}

/// Whether two refusals name one channel: two streams refused for one reason are one channel
/// with no reader.
fn one_channel(seen: &Refused, refused: &Refused) -> bool {
    match (seen, refused) {
        (
            Refused::Stream {
                stream: _,
                set_up: seen,
            },
            Refused::Stream {
                stream: _,
                set_up: refused,
            },
        ) => seen == refused,
        (seen, refused) => seen == refused,
    }
}

/// Read every record of a tape through the door, and say whether every channel on it has its
/// reader. The door back, at the tape's end, where every one has.
pub fn set_up(tape: &Path, mut door: Door) -> Result<Door, NotCounted> {
    let mut reader = Reader::open(tape);
    let mut refusals: Vec<Refused> = Vec::new();
    loop {
        match reader.next_delivered().map_err(NotCounted::Tape)? {
            Delivery::Record(delivered) => {
                if let Err(refused) = door.take(&delivered) {
                    if !refusals.iter().any(|seen| one_channel(seen, &refused)) {
                        refusals.push(refused);
                    }
                }
            }
            Delivery::Marked { .. } => {}
            Delivery::End(_) => break,
        }
    }
    if refusals.is_empty() {
        Ok(door)
    } else {
        Err(NotCounted::SetUp(refusals))
    }
}

impl Count {
    /// Every record of a tape, filed under what it is, folded from this view: where every
    /// channel on the tape has its reader. The catalog is the one the door reads streams by.
    pub fn of(tape: &Path, catalog: LoadedCatalog, view: View) -> Result<Count, NotCounted> {
        let door = set_up(tape, Door::new(catalog))?;
        let mut fold = Fold::new(Door::new(door.into_catalog()), view);
        let mut count = Count::default();
        let mut reader = Reader::open(tape);
        loop {
            match reader.next_delivered().map_err(NotCounted::Tape)? {
                Delivery::Record(delivered) => {
                    let took = fold.take(&delivered).map_err(NotCounted::Fold)?;
                    count.took(&took);
                }
                Delivery::Marked { .. } => count.marked(),
                Delivery::End(_) => return Ok(count),
            }
        }
    }

    /// A record, as the fold took it.
    pub fn took(&mut self, took: &Took) {
        self.records += 1;
        match took {
            Took::Gave {
                flow,
                gave,
                expired,
                not_of_its_grammar: _,
            } => {
                self.flows.entry(flow_name(flow)).or_default().gave(gave);
                self.expire(expired);
            }
            Took::Carried { carried, expired } => {
                self.carried(carried);
                self.expire(expired);
            }
            Took::Custody { custody, expired } => {
                self.custody(custody);
                self.expire(expired);
            }
            Took::NotAfter => self.not_after += 1,
        }
    }

    /// Acts a record's reading expired.
    fn expire(&mut self, expired: &[exact::schema::Digest]) {
        self.expired += u64::try_from(expired.len()).expect("a count in memory fits 64 bits");
    }

    /// A mark that matched.
    pub fn marked(&mut self) {
        self.marks += 1;
    }

    /// The records filed under every class: what the fold gave of each flow's frames, the records
    /// it had taken already, the parts, the transports' own frames and faults, and custody. Every
    /// record is filed once, so this is the number of records.
    pub fn filed(&self) -> u64 {
        let flows: u64 = self.flows.values().map(|of| of.frames).sum();
        let parts: u64 = self.parts.values().sum();
        let transport: u64 = self.transport.values().map(|of| of.frames).sum();
        let malformed: u64 = self.malformed.values().map(|of| of.frames).sum();
        let custody = &self.custody;
        let ended = custody.ended.desk + custody.ended.origin + custody.ended.failed;
        let custody = custody.began
            + custody.stopped
            + custody.opened
            + ended
            + custody.held
            + custody.sources
            + custody.forecasts
            + custody.malformed_forecasts
            + custody.stopping;
        flows + self.not_after + parts + transport + malformed + custody
    }

    /// The flow of a frame on a stream, the way it went.
    fn on(&self, stream: StreamId, way: Way) -> FlowName {
        match self.streams.get(&stream) {
            Some((origin, channel, _)) => FlowName {
                going: going(way),
                origin: origin.clone(),
                channel: channel.clone(),
            },
            None => unreachable!("the door passes a frame only on a stream it saw open"),
        }
    }

    /// The transport of the stream a frame is on.
    fn transport_of(&self, stream: StreamId) -> String {
        match self.streams.get(&stream) {
            Some((_, _, transport)) => transport.clone(),
            None => unreachable!("the door passes a frame only on a stream it saw open"),
        }
    }

    fn carried(&mut self, carried: &Carried) {
        match carried {
            Carried::Part { stream, way } => {
                *self.parts.entry(self.on(*stream, *way)).or_insert(0) += 1;
            }
            Carried::Transport {
                stream,
                way,
                kind,
                tree,
            } => {
                let of = self
                    .transport
                    .entry((self.transport_of(*stream), going(*way), *kind))
                    .or_default();
                of.frames += 1;
                if tree.is_err() {
                    of.not_of_its_form += 1;
                }
            }
            Carried::Malformed { stream, tree } => {
                let of = self
                    .malformed
                    .entry(self.transport_of(*stream))
                    .or_default();
                of.frames += 1;
                if tree.is_err() {
                    of.not_of_its_form += 1;
                }
            }
        }
    }

    fn custody(&mut self, custody: &Custody) {
        match custody {
            Custody::Began => self.custody.began += 1,
            Custody::Stopped => self.custody.stopped += 1,
            Custody::Opened { stream, opened } => {
                self.custody.opened += 1;
                let names = (
                    opened.origin.clone(),
                    opened.channel.clone(),
                    opened.transport.clone(),
                );
                self.streams.insert(*stream, names);
            }
            Custody::Ended { stream: _, why } => match why {
                Why::Desk => self.custody.ended.desk += 1,
                Why::Origin => self.custody.ended.origin += 1,
                Why::Failed(_) => self.custody.ended.failed += 1,
            },
            Custody::Held(held) => {
                self.custody.held += 1;
                self.custody.held_ns += held.waited_ns();
            }
            Custody::Source { .. } => self.custody.sources += 1,
            Custody::Forecast(Ok(_)) => self.custody.forecasts += 1,
            Custody::Forecast(Err(_)) => self.custody.malformed_forecasts += 1,
            Custody::Stopping { .. } => self.custody.stopping += 1,
        }
    }
}
