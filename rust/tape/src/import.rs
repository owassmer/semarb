//! Import: what a recorder wrote as JSON lines, onto the tape as what those lines state.
//!
//! The lines state, of each frame, the process that received it, its origin, its channel and
//! its two receipt instants. They state no connection, and nothing of their writer but its
//! process and its clocks. The import asserts that and no more, and reads none of the
//! recorder's own grammar.
//!
//! - A recorder process is a writer imported from files of the format [`jsonl::FORMAT`]. It
//!   begins, on the tape, at its first line.
//! - Each origin and channel it received on is one stream of it, opened at its first frame
//!   there, with its carriage unstated. A frame is received on its channel's stream, with the
//!   kind [`TEXT`] or [`BINARY`], as the line gives it.
//! - A record of the recorder's own (a connection made, a request sent, a keep rule, a count)
//!   is that writer's statement, verbatim, on the channel it wrote it on. What such a statement
//!   establishes of a connection or of coverage is for the reader of the recorder's own
//!   grammar to say.
//! - An availability marker is that writer's statement on the channel [`AVAILABLE`], with no
//!   bytes, at the marker's instants: what the writer wrote before it was readable from its
//!   file by then.
//!
//! So one line is one record, and every line can be rebuilt from the tape. A line the tape
//! could not state so (a record of the recorder's own that is binary, or on the channel of the
//! markers) is refused before anything is appended.
//!
//! # What the importer states
//!
//! A source file is known by the digest of what it states ([`jsonl::SegmentDigest`]), and its
//! name says where it was found. Before a file's first line the importer states [`IMPORTING`]:
//! the file's name, its digest, its header, and, of a file with lines, how many, the writer on
//! the tape they are that writer's lines of, and the boot the importer takes them to be of.
//! After its last line it states [`IMPORTED`]. Each is true at every cut. A file's lines are
//! the records of its writer between the two.
//!
//! An import that stops part of the way through a file, by a fault or by being killed, is gone
//! on with by the next: the tape says which files are begun and how many of each one's lines it
//! holds. Every run reads every file of the source again, and holds each one the tape knows to
//! what the tape states of it; a file that is no longer that, or is gone, is a fault, and
//! nothing is appended. Nothing is ever removed. [`verify`] rebuilds every imported file's
//! lines from the tape and holds each to its digest, and an import does the same before it
//! appends.
//!
//! # The order across recorder processes
//!
//! Each process's own order is kept. Across processes the order is the host's receipt clock.
//! Within one boot of the host that is the monotonic clock itself, which every process reads
//! from the same source. (Wall time less monotonic time is not constant within a boot: this
//! monotonic clock stands still while the host sleeps.)
//!
//! Which processes shared a boot the lines do not state. The importer infers it, on a premise
//! its caller gives: that the files of the source are one host's. Processes that ran at the
//! same wall time then ran in one boot. A process that began after the others had ended is in
//! their boot unless its monotonic clock reads less than theirs had reached, which a new boot
//! makes it do; where it reads more after a new boot all the same, the order is theirs first
//! either way. Boots follow one another. What it inferred it states: a boot is named by the
//! first segment found of it, and every file's statement names its boot.
//!
//! A process number is a writer's name only within a boot, and numbers recur: where a file's
//! first monotonic instant is less than the one before it of the same number had reached, it
//! is another writer. Two processes of one number in one boot, one after the other, the lines
//! do not tell apart, and they are one writer here.
//!
//! A segment is imported once it reads as closed, and no line is imported that a segment still
//! open could yet precede: one that has a line, from that line on; one that has none, from the
//! instant in its name on. Nor is a file imported whose first line the lines already on the
//! tape come after. Each file left is reported with why.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};

use crate::directory::{self, Appender, Reader};
use crate::encoding::{put_string, put_varint, In};
use crate::jsonl::{self, SegmentDigest};
use crate::record::{
    Carried, Cut, Digest, Frame, Identity, Opened, Run, RunId, Seq, Stamp, StreamId, What,
};
use crate::segment::Fault;

/// The channel on which an importing writer states that a file's lines follow. The statement
/// is an [`Importing`], in the forms stated at the head of `segment`: the file's name (string),
/// its digest (digest), then a byte: 0 for a file with no line, or 1 followed by its number of
/// records (varint), of availability markers (varint), the name of its writer on the tape
/// (varint) and its boot (string). The rest is the file's header line.
pub const IMPORTING: &str = "tape/importing";

/// The channel on which an importing writer states that a file's lines are all on the tape.
/// The statement is an [`Imported`]: the file's name (string) and its digest (digest).
pub const IMPORTED: &str = "tape/imported";

/// The channel of an imported writer's availability markers.
pub const AVAILABLE: &str = "jsonl/available";

/// The kind of a frame of an imported writer of the format [`jsonl::FORMAT`]: one its line
/// gives as text, and one it gives as binary.
pub const TEXT: u8 = 1;
pub const BINARY: u8 = 2;

/// A mark is written once this many bytes of lines have been appended since the last.
const MARK_BYTES: u64 = 1 << 20;

/// Why a record of the recorder's own could not stand on the tape as its statement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unstatable {
    /// It is a binary frame, and a statement of the recorder's own is text.
    Binary,
    /// It is on the channel the import states availability markers on.
    Channel,
}

/// Why bytes on a channel of the importer's are not what an importer states there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotAStatement {
    /// Its bytes are not in the statement's form.
    Form(Fault),
    /// It says the file has lines, and counts none.
    NoLine,
    /// The header line is not a header.
    Header(jsonl::HeaderFault),
    /// It names a writer that is not an imported writer of this format live on the tape, or
    /// is of another process than the file's header states.
    Writer,
    /// It says a file's lines follow, of a name already stated.
    Twice,
    /// It says a file's lines follow while another file of its writer is under way.
    UnderWay,
    /// It says a file's lines are all on the tape, and no file of that name and digest is
    /// under way.
    NotUnderWay,
}

/// Why a record of an imported writer, among a file's lines, is not a line an import writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NotALine {
    /// A frame of a kind that is neither text nor binary.
    Kind(u8),
    /// A text frame or a statement whose bytes are not UTF-8.
    NotText,
    /// An availability marker with bytes.
    Marker,
}

#[derive(Debug)]
pub enum Error {
    Io(io::Error),
    Tape(directory::Error),
    /// A source file could not be read as a segment of JSON lines.
    Source {
        name: String,
        error: jsonl::Error,
    },
    /// A source file is not what the tape states of it, or is no longer what it was when this
    /// import first read it.
    Changed {
        name: String,
    },
    /// The tape holds a file's lines, and the source holds no file of its name.
    Missing {
        name: String,
    },
    /// A line of a source file is a record of the recorder's own that the tape could not state.
    Own {
        name: String,
        line: u64,
        why: Unstatable,
    },
    /// A statement on a channel of the importer's is not one an importer writes.
    Statement {
        seq: Seq,
        fault: NotAStatement,
    },
    /// A record of an imported writer stands outside every file an importer said was under way.
    Unfiled {
        seq: Seq,
    },
    /// The lines the tape holds of a file are not the lines its importer stated.
    Differs {
        name: String,
    },
    /// The source's files group into writers and boots otherwise than the tape states of
    /// those among them that it holds.
    Regrouped {
        name: String,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(error) => write!(f, "{error}"),
            Error::Tape(error) => write!(f, "the tape: {error}"),
            Error::Source { name, error } => write!(f, "{name}: {error}"),
            Error::Changed { name } => write!(f, "{name}: it is not what the tape states of it, or it changed while it was read"),
            Error::Missing { name } => write!(f, "{name}: the tape holds its lines and the source no longer holds it"),
            Error::Own { name, line, why } => write!(
                f,
                "{name}: line {line} is a record of the recorder's own that the tape cannot state: {why:?}"
            ),
            Error::Statement { seq, fault } => {
                write!(f, "record {}: not an importer's statement: {fault:?}", seq.0)
            }
            Error::Unfiled { seq } => write!(
                f,
                "record {}: an imported writer's, outside every file under way",
                seq.0
            ),
            Error::Differs { name } => write!(f, "{name}: the tape's lines of it are not the lines stated"),
            Error::Regrouped { name } => write!(
                f,
                "{name}: the source groups it with other writers or boots than the tape states"
            ),
        }
    }
}

impl std::error::Error for Error {}

impl From<directory::Error> for Error {
    fn from(error: directory::Error) -> Self {
        Error::Tape(error)
    }
}

// --- what the importer states ---------------------------------------------------------------------

/// What an importer states of the lines of a file that has lines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatedLines {
    pub records: u64,
    pub markers: u64,
    /// The writer on the tape whose lines they are.
    pub writer: RunId,
    /// The boot the importer takes them to be of: the name of the first segment found of it.
    pub boot: String,
}

/// The statement that a file's lines follow.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Importing {
    pub name: String,
    pub digest: Digest,
    /// None of a file that holds a header and no line.
    pub lines: Option<StatedLines>,
    /// The file's header line, as it stands in the file.
    pub header: Vec<u8>,
}

impl Importing {
    /// The statement's bytes.
    pub fn statement(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.name);
        out.extend_from_slice(&self.digest.0);
        match &self.lines {
            None => out.push(0),
            Some(lines) => {
                out.push(1);
                put_varint(&mut out, lines.records);
                put_varint(&mut out, lines.markers);
                put_varint(&mut out, lines.writer.0 .0);
                put_string(&mut out, &lines.boot);
            }
        }
        out.extend_from_slice(&self.header);
        out
    }

    /// The statement these bytes are.
    pub fn of(bytes: &[u8]) -> Result<Importing, NotAStatement> {
        let mut input = In { bytes };
        let form = NotAStatement::Form;
        let name = input.string().map_err(form)?;
        let digest = input.digest().map_err(form)?;
        let lines = match input.byte().map_err(form)? {
            0 => None,
            1 => {
                let lines = StatedLines {
                    records: input.varint().map_err(form)?,
                    markers: input.varint().map_err(form)?,
                    writer: RunId(Seq(input.varint().map_err(form)?)),
                    boot: input.string().map_err(form)?,
                };
                if lines.records == 0 && lines.markers == 0 {
                    return Err(NotAStatement::NoLine);
                }
                Some(lines)
            }
            other => return Err(form(Fault::Tag(other))),
        };
        Ok(Importing {
            name,
            digest,
            lines,
            header: input.rest().to_vec(),
        })
    }

    /// The numbers of records and of availability markers it states.
    pub fn counts(&self) -> (u64, u64) {
        match &self.lines {
            Some(lines) => (lines.records, lines.markers),
            None => (0, 0),
        }
    }
}

/// The statement that a file's lines are all on the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Imported {
    pub name: String,
    pub digest: Digest,
}

impl Imported {
    /// The statement's bytes.
    pub fn statement(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.name);
        out.extend_from_slice(&self.digest.0);
        out
    }

    /// The statement these bytes are.
    pub fn of(bytes: &[u8]) -> Result<Imported, NotAStatement> {
        let mut input = In { bytes };
        let stated = Imported {
            name: input.string().map_err(NotAStatement::Form)?,
            digest: input.digest().map_err(NotAStatement::Form)?,
        };
        input.end().map_err(NotAStatement::Form)?;
        Ok(stated)
    }
}

// --- a line, both ways ----------------------------------------------------------------------------

/// What a record line is on the tape.
enum Line {
    /// The recorder's own statement, on the channel it wrote it on.
    Own { channel: String, bytes: Vec<u8> },
    /// A frame received from an origin on a channel.
    Frame {
        origin: String,
        channel: String,
        frame: Frame,
    },
}

/// A record line's instants, and what it is on the tape.
fn line_of(record: jsonl::Record) -> Result<(Stamp, Line), Unstatable> {
    let at = Stamp {
        wall_ns: record.received_wall_ns,
        monotonic_ns: record.received_monotonic_ns,
    };
    if record.origin == jsonl::OWN {
        if record.channel == AVAILABLE {
            return Err(Unstatable::Channel);
        }
        return match record.frame {
            jsonl::Frame::Text(text) => Ok((
                at,
                Line::Own {
                    channel: record.channel,
                    bytes: text.into_bytes(),
                },
            )),
            jsonl::Frame::Binary(_) => Err(Unstatable::Binary),
        };
    }
    let frame = match record.frame {
        jsonl::Frame::Text(text) => Frame {
            kind: TEXT,
            bytes: text.into_bytes(),
        },
        jsonl::Frame::Binary(bytes) => Frame {
            kind: BINARY,
            bytes,
        },
    };
    Ok((
        at,
        Line::Frame {
            origin: record.origin,
            channel: record.channel,
            frame,
        },
    ))
}

/// A line as it is rebuilt from a record of the tape.
enum Was {
    Record(jsonl::Record),
    Marker(jsonl::Available),
}

// --- what the tape holds of imports ---------------------------------------------------------------

/// A file's lines as rebuilt from the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lines {
    pub records: u64,
    pub markers: u64,
    /// The digest of the header the importer stated and of the lines, in order.
    pub digest: Digest,
}

/// One file's check: what was stated of it, and its lines as rebuilt, or the first record
/// among them that is not a line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Checked {
    pub stated: Importing,
    pub rebuilt: Result<Lines, (Seq, NotALine)>,
}

impl Checked {
    pub fn holds(&self) -> bool {
        match &self.rebuilt {
            Ok(lines) => {
                (lines.records, lines.markers) == self.stated.counts()
                    && lines.digest == self.stated.digest
            }
            Err(_) => false,
        }
    }
}

/// A file's lines as they are rebuilt.
struct Rebuilding {
    stated: Importing,
    digest: SegmentDigest,
    records: u64,
    markers: u64,
    /// The first record of it that is not a line an import writes.
    fault: Option<(Seq, NotALine)>,
}

impl Rebuilding {
    fn rebuilt(&self) -> Result<Lines, (Seq, NotALine)> {
        match self.fault {
            Some(fault) => Err(fault),
            None => Ok(Lines {
                records: self.records,
                markers: self.markers,
                digest: self.digest.so_far(),
            }),
        }
    }
}

/// An imported writer on the tape.
struct Recorder {
    process: u64,
    /// Its streams, by origin and channel.
    streams: BTreeMap<(String, String), StreamId>,
    /// The monotonic instant of its last record.
    reached: u64,
    /// The file whose lines its records now are.
    under_way: Option<Rebuilding>,
}

/// What the tape holds of imports.
#[derive(Default)]
struct Held {
    /// The files whose lines are all on the tape, in the order that was stated, each checked.
    whole: Vec<Checked>,
    /// The files begun and not ended where the tape stops.
    begun: Vec<Rebuilding>,
    writers: BTreeMap<RunId, Recorder>,
}

/// Read the tape through, and rebuild what it holds of each file an importer stated.
fn held(tape: &Path) -> Result<Held, Error> {
    let mut held = Held::default();
    match tape.try_exists() {
        Ok(true) => {}
        Ok(false) => return Ok(held),
        Err(error) => return Err(Error::Io(error)),
    }
    let mut streams: BTreeMap<StreamId, (RunId, String, String)> = BTreeMap::new();
    let mut names: BTreeSet<String> = BTreeSet::new();
    // The files under way: those with no line, and of those with lines, whose they are.
    let mut silent: BTreeMap<String, Rebuilding> = BTreeMap::new();
    let mut speaking: BTreeMap<String, RunId> = BTreeMap::new();
    let mut reader = Reader::open(tape);
    loop {
        let record = match reader.next_item()? {
            directory::Next::Record(record) => record,
            directory::Next::Marked { .. } => continue,
            directory::Next::End(_) => break,
        };
        let (seq, at) = (record.seq, record.at);
        let fault = |fault| Error::Statement { seq, fault };
        let line = |origin: String, channel: String, frame: jsonl::Frame| {
            Was::Record(jsonl::Record {
                received_wall_ns: at.wall_ns,
                received_monotonic_ns: at.monotonic_ns,
                origin,
                channel,
                frame,
            })
        };
        // The line the record was, if it is an imported writer's: whose, and the line or why
        // it is not one.
        let was: Option<(RunId, Result<Was, NotALine>)> = match record.what {
            What::Began(began) => {
                match began.identity {
                    Identity::Imported { format } if format == jsonl::FORMAT => {
                        let recorder = Recorder {
                            process: began.process,
                            streams: BTreeMap::new(),
                            reached: at.monotonic_ns,
                            under_way: None,
                        };
                        held.writers.insert(RunId(seq), recorder);
                    }
                    Identity::Imported { .. } | Identity::AtReceipt { .. } => {}
                }
                None
            }
            What::Opened(opened) => {
                // A stream of a writer that is not an imported one of this format is not a
                // channel of a recorder's.
                if let Some(recorder) = held.writers.get_mut(&opened.run) {
                    let key = (opened.origin, opened.channel);
                    streams.insert(StreamId(seq), (opened.run, key.0.clone(), key.1.clone()));
                    recorder.streams.insert(key, StreamId(seq));
                }
                None
            }
            What::Received { stream, frame } => {
                streams.get(&stream).map(|(run, origin, channel)| {
                    let frame = match frame.kind {
                        TEXT => String::from_utf8(frame.bytes)
                            .map(jsonl::Frame::Text)
                            .map_err(|_| NotALine::NotText),
                        BINARY => Ok(jsonl::Frame::Binary(frame.bytes)),
                        other => Err(NotALine::Kind(other)),
                    };
                    let rebuilt = frame.map(|frame| line(origin.clone(), channel.clone(), frame));
                    (*run, rebuilt)
                })
            }
            What::Stated {
                run,
                channel,
                bytes,
            } => {
                if held.writers.contains_key(&run) {
                    let rebuilt = if channel == AVAILABLE {
                        if bytes.is_empty() {
                            Ok(Was::Marker(jsonl::Available {
                                wall_ns: at.wall_ns,
                                monotonic_ns: at.monotonic_ns,
                            }))
                        } else {
                            Err(NotALine::Marker)
                        }
                    } else {
                        String::from_utf8(bytes)
                            .map(|text| {
                                line(jsonl::OWN.to_owned(), channel, jsonl::Frame::Text(text))
                            })
                            .map_err(|_| NotALine::NotText)
                    };
                    Some((run, rebuilt))
                } else if channel == IMPORTING {
                    let stated = Importing::of(&bytes).map_err(fault)?;
                    if !names.insert(stated.name.clone()) {
                        return Err(fault(NotAStatement::Twice));
                    }
                    let header = jsonl::header_of(&stated.header)
                        .map_err(|error| fault(NotAStatement::Header(error)))?;
                    let digest = SegmentDigest::of(&header);
                    let writer = stated.lines.as_ref().map(|lines| lines.writer);
                    let name = stated.name.clone();
                    let rebuilding = Rebuilding {
                        stated,
                        digest,
                        records: 0,
                        markers: 0,
                        fault: None,
                    };
                    match writer {
                        None => {
                            silent.insert(name, rebuilding);
                        }
                        Some(writer) => {
                            let Some(recorder) = held.writers.get_mut(&writer) else {
                                return Err(fault(NotAStatement::Writer));
                            };
                            if recorder.process != header.host_pid {
                                return Err(fault(NotAStatement::Writer));
                            }
                            if recorder.under_way.is_some() {
                                return Err(fault(NotAStatement::UnderWay));
                            }
                            recorder.under_way = Some(rebuilding);
                            speaking.insert(name, writer);
                        }
                    }
                    None
                } else if channel == IMPORTED {
                    let stated = Imported::of(&bytes).map_err(fault)?;
                    let under_way =
                        match (silent.remove(&stated.name), speaking.remove(&stated.name)) {
                            (Some(rebuilding), None) => Some(rebuilding),
                            (None, Some(writer)) => held
                                .writers
                                .get_mut(&writer)
                                .and_then(|recorder| recorder.under_way.take()),
                            (None, None) | (Some(_), Some(_)) => None,
                        };
                    let Some(rebuilding) = under_way else {
                        return Err(fault(NotAStatement::NotUnderWay));
                    };
                    if rebuilding.stated.digest != stated.digest {
                        return Err(fault(NotAStatement::NotUnderWay));
                    }
                    let rebuilt = rebuilding.rebuilt();
                    held.whole.push(Checked {
                        stated: rebuilding.stated,
                        rebuilt,
                    });
                    None
                } else {
                    // A statement of a writer at receipt on another channel is not an import's.
                    None
                }
            }
            What::Stopped { .. } | What::Sent { .. } | What::Ended { .. } => None,
        };
        if let Some((run, line)) = was {
            let Some(recorder) = held.writers.get_mut(&run) else {
                return Err(Error::Unfiled { seq });
            };
            recorder.reached = at.monotonic_ns;
            let Some(rebuilding) = &mut recorder.under_way else {
                return Err(Error::Unfiled { seq });
            };
            match line {
                Ok(Was::Record(record)) => {
                    rebuilding.digest.record(&record);
                    rebuilding.records += 1;
                }
                Ok(Was::Marker(available)) => {
                    rebuilding.digest.available(&available);
                    rebuilding.markers += 1;
                }
                Err(why) => {
                    if rebuilding.fault.is_none() {
                        rebuilding.fault = Some((seq, why));
                    }
                }
            }
        }
    }
    held.begun.extend(silent.into_values());
    for recorder in held.writers.values_mut() {
        held.begun.extend(recorder.under_way.take());
    }
    Ok(held)
}

/// Rebuild every imported file's lines from the tape, its header included, and hold each to
/// the numbers and the digest its importer stated. A file begun and not ended is not among
/// them.
pub fn verify(tape: &Path) -> Result<Vec<Checked>, Error> {
    Ok(held(tape)?.whole)
}

// --- the source -----------------------------------------------------------------------------------

/// What reading a source file through found, of one whose writer has flushed its header.
struct Surveyed {
    name: String,
    path: PathBuf,
    process: u64,
    header: Vec<u8>,
    records: u64,
    markers: u64,
    digest: Digest,
    /// The instants of its first line after the header and of its last, if it has a line.
    span: Option<(Stamp, Stamp)>,
    closed: bool,
}

impl Surveyed {
    /// Whether this is the file the tape states.
    fn is(&self, stated: &Importing) -> bool {
        self.digest == stated.digest
            && self.header == stated.header
            && (self.records, self.markers) == stated.counts()
    }
}

/// Read a source file through. None when its writer has flushed no line yet, the header
/// included.
fn survey(name: &str, path: &Path) -> Result<Option<Surveyed>, Error> {
    let fault = |error| Error::Source {
        name: name.to_owned(),
        error,
    };
    let mut segment = match jsonl::open(path).map_err(fault)? {
        jsonl::Opened::Empty => return Ok(None),
        jsonl::Opened::Segment(segment) => segment,
    };
    let mut digest = SegmentDigest::of(segment.header());
    let (mut records, mut markers) = (0u64, 0u64);
    let mut span: Option<(Stamp, Stamp)> = None;
    let closed = loop {
        let at = match segment.next_line().map_err(fault)? {
            jsonl::Next::Record(record) => {
                digest.record(&record);
                records += 1;
                // The line is read as it will be when it is imported, so that one the tape
                // could not state is refused before anything is appended.
                let (at, _) = line_of(record).map_err(|why| Error::Own {
                    name: name.to_owned(),
                    line: records + markers,
                    why,
                })?;
                at
            }
            jsonl::Next::Available(available) => {
                digest.available(&available);
                markers += 1;
                Stamp {
                    wall_ns: available.wall_ns,
                    monotonic_ns: available.monotonic_ns,
                }
            }
            jsonl::Next::End(jsonl::End::Closed) => break true,
            jsonl::Next::End(jsonl::End::Open) => break false,
        };
        span = Some(match span {
            Some((first, _)) => (first, at),
            None => (at, at),
        });
    };
    Ok(Some(Surveyed {
        name: name.to_owned(),
        path: path.to_owned(),
        process: segment.header().host_pid,
        header: segment.header_line().to_vec(),
        records,
        markers,
        digest: digest.so_far(),
        span,
        closed,
    }))
}

/// A file with a line.
struct Speaking {
    file: Surveyed,
    first: Stamp,
    last: Stamp,
}

/// One writer's files that have lines, in order: a process number through files whose
/// monotonic clock goes on.
struct Writer {
    process: u64,
    /// The instants of its first line and of its last.
    first: Stamp,
    last: Stamp,
    files: Vec<Speaking>,
}

impl Writer {
    fn of(process: u64, file: Speaking) -> Writer {
        Writer {
            process,
            first: file.first,
            last: file.last,
            files: vec![file],
        }
    }

    fn open(&self) -> bool {
        self.files.iter().any(|speaking| !speaking.file.closed)
    }
}

/// When a writer was last known to be running.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Until {
    /// Its last line's wall instant: its segments are all closed.
    At(u64),
    /// Now: a segment of it is open.
    Running,
}

/// Where something stands in the order of an import.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Place {
    /// What the importer states with nothing to wait for: before every line.
    Importer,
    /// A line: its writer's boot, then its monotonic instant.
    Line(u64, u64),
}

/// How far the tape holds a file.
#[derive(Debug, Clone, Copy)]
enum Stage {
    Whole,
    /// That its lines follow, and this many of them.
    Lines(u64),
}

/// Why a file was left for a later import.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Left {
    /// Its writer has flushed no line, the header included.
    NoLine,
    /// It is still open.
    Open,
    /// A file of its writer before it is left.
    AfterLeft,
    /// A segment still open could yet precede its lines.
    CouldBePreceded,
    /// The lines already on the tape come after its first.
    Precedes,
}

impl fmt::Display for Left {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Left::NoLine => "its writer has flushed no line",
            Left::Open => "it is still open",
            Left::AfterLeft => "a file of its writer before it is left",
            Left::CouldBePreceded => "a segment still open could yet precede its lines",
            Left::Precedes => "the lines already on the tape come after its first",
        })
    }
}

/// What an import did.
#[derive(Debug)]
pub struct Report {
    /// The files whose last line this import appended, in the order their ends were reached.
    pub imported: Vec<Imported>,
    /// The files the tape already held whole, each read again and found to be what it states.
    pub held: Vec<String>,
    /// The files left for a later import, each with why.
    pub left: Vec<(String, Left)>,
    /// The records appended, the importer's own included.
    pub appended: u64,
    /// The cut the tape stops at.
    pub closed: Cut,
}

/// The earlier of a horizon and an instant.
fn earlier<T: Ord + Copy>(horizon: Option<T>, at: T) -> Option<T> {
    Some(match horizon {
        Some(horizon) => horizon.min(at),
        None => at,
    })
}

/// Import the segments of JSON lines in a directory that the tape does not hold yet. The
/// caller says of `source` that its segments are one host's. `importer` is the importing
/// writer, and `now` its clock.
pub fn import(
    source: &Path,
    tape: &Path,
    importer: Run,
    level: i32,
    segment_bytes: u64,
    now: &dyn Fn() -> Stamp,
) -> Result<Report, Error> {
    let held = held(tape)?;
    // An import goes on only from a tape whose imported lines are the lines stated.
    let mut on_tape: BTreeMap<String, (Importing, Stage)> = BTreeMap::new();
    for file in &held.whole {
        if !file.holds() {
            return Err(Error::Differs {
                name: file.stated.name.clone(),
            });
        }
        on_tape.insert(
            file.stated.name.clone(),
            (file.stated.clone(), Stage::Whole),
        );
    }
    for file in &held.begun {
        if file.fault.is_some() {
            return Err(Error::Differs {
                name: file.stated.name.clone(),
            });
        }
        let stage = Stage::Lines(file.records + file.markers);
        on_tape.insert(file.stated.name.clone(), (file.stated.clone(), stage));
    }

    // Read every segment of the source through, before anything is appended. A file not named
    // as the recorder names a segment is not one.
    let mut found = Vec::new();
    for entry in fs::read_dir(source).map_err(Error::Io)? {
        let entry = entry.map_err(Error::Io)?;
        if let Some(name) = entry.file_name().to_str() {
            if let Some(begun) = jsonl::begun(name) {
                found.push((begun, name.to_owned(), entry.path()));
            }
        }
    }
    found.sort();
    let mut already = Vec::new();
    let mut left = Vec::new();
    // An open segment with no line yet could precede anything at or after the instant in its
    // name.
    let mut wall_horizon: Option<u64> = None;
    let mut silent: Vec<(Surveyed, bool)> = Vec::new();
    let mut by_process: BTreeMap<u64, Vec<Speaking>> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for (begun, name, path) in found {
        seen.insert(name.clone());
        let stated = on_tape.get(&name);
        let Some(file) = survey(&name, &path)? else {
            if stated.is_some() {
                return Err(Error::Changed { name });
            }
            wall_horizon = earlier(wall_horizon, begun);
            left.push((name, Left::NoLine));
            continue;
        };
        if let Some((stated, _)) = stated {
            if !file.closed || !file.is(stated) {
                return Err(Error::Changed { name });
            }
        }
        match (file.span, stated) {
            (None, _) if !file.closed => {
                wall_horizon = earlier(wall_horizon, begun);
                left.push((name, Left::Open));
            }
            (None, Some((_, Stage::Whole))) => already.push(name),
            (None, Some((_, Stage::Lines(_)))) => silent.push((file, true)),
            (None, None) => silent.push((file, false)),
            (Some((first, last)), _) => {
                let speaking = Speaking { file, first, last };
                by_process
                    .entry(speaking.file.process)
                    .or_default()
                    .push(speaking);
            }
        }
    }
    if let Some(name) = on_tape.keys().find(|name| !seen.contains(*name)) {
        return Err(Error::Missing { name: name.clone() });
    }

    // A process number's files are one writer's while their monotonic clock goes on.
    let mut writers: Vec<Writer> = Vec::new();
    for (process, files) in by_process {
        let mut current: Option<Writer> = None;
        for file in files {
            current = Some(match current.take() {
                Some(mut writer) if file.first.monotonic_ns >= writer.last.monotonic_ns => {
                    writer.last = file.last;
                    writer.files.push(file);
                    writer
                }
                Some(writer) => {
                    writers.push(writer);
                    Writer::of(process, file)
                }
                None => Writer::of(process, file),
            });
        }
        writers.extend(current);
    }

    // The boot of each writer, in the order of their first wall instants.
    writers.sort_by_key(|writer| writer.first.wall_ns);
    let mut booted: Vec<(Writer, u64)> = Vec::new();
    let mut boot = 0u64;
    // When the boot's writers were last known to be running, and the greatest monotonic
    // instant they reached.
    let mut reached: Option<(Until, u64)> = None;
    for writer in writers {
        if let Some((until, monotonic)) = reached {
            if Until::At(writer.first.wall_ns) > until && writer.first.monotonic_ns < monotonic {
                boot += 1;
                reached = None;
            }
        }
        let until = if writer.open() {
            Until::Running
        } else {
            Until::At(writer.last.wall_ns)
        };
        reached = Some(match reached {
            Some((before, monotonic)) => {
                (before.max(until), monotonic.max(writer.last.monotonic_ns))
            }
            None => (until, writer.last.monotonic_ns),
        });
        booted.push((writer, boot));
    }

    // A boot is named by the first segment found of it: as the tape already names it, where
    // the tape holds a file of it.
    let mut anchors: BTreeMap<u64, String> = BTreeMap::new();
    for (writer, boot) in &booted {
        for speaking in &writer.files {
            let name = &speaking.file.name;
            if let Some((
                Importing {
                    lines: Some(lines), ..
                },
                _,
            )) = on_tape.get(name)
            {
                match anchors.entry(*boot) {
                    Entry::Vacant(place) => {
                        place.insert(lines.boot.clone());
                    }
                    Entry::Occupied(named) if *named.get() != lines.boot => {
                        return Err(Error::Regrouped { name: name.clone() });
                    }
                    Entry::Occupied(_) => {}
                }
            }
        }
    }
    for (writer, boot) in &booted {
        if let (Entry::Vacant(place), Some(first)) = (anchors.entry(*boot), writer.files.first()) {
            place.insert(first.file.name.clone());
        }
    }

    // The lines the tape holds reach this far, and an open segment could precede from here on.
    let mut held_reach: Option<Place> = None;
    let mut horizon: Option<Place> = None;
    let mut grouped = Vec::new();
    for (writer, boot) in booted {
        // The writer on the tape whose files these are, as the tape states of those it holds.
        let mut run: Option<RunId> = None;
        for speaking in &writer.files {
            let name = &speaking.file.name;
            if let Some((
                Importing {
                    lines: Some(lines), ..
                },
                _,
            )) = on_tape.get(name)
            {
                match run {
                    None => run = Some(lines.writer),
                    Some(run) if run != lines.writer => {
                        return Err(Error::Regrouped { name: name.clone() });
                    }
                    Some(_) => {}
                }
            }
            if !speaking.file.closed {
                horizon = earlier(horizon, Place::Line(boot, speaking.first.monotonic_ns));
            }
        }
        let tracked = match run {
            None => None,
            Some(run) => {
                let Some(recorder) = held.writers.get(&run) else {
                    return Err(Error::Regrouped {
                        name: writer
                            .files
                            .first()
                            .map(|speaking| speaking.file.name.clone())
                            .into_iter()
                            .collect(),
                    });
                };
                let reach = Place::Line(boot, recorder.reached);
                held_reach = Some(match held_reach {
                    Some(before) => before.max(reach),
                    None => reach,
                });
                Some(Tracked {
                    run,
                    streams: recorder.streams.clone(),
                })
            }
        };
        grouped.push((writer, boot, tracked));
    }

    let mut cursors = Vec::new();
    for (writer, boot, tracked) in grouped {
        let Some(anchor) = anchors.get(&boot) else {
            continue;
        };
        let mut files = VecDeque::new();
        let mut stopped = false;
        for speaking in writer.files {
            let name = speaking.file.name.clone();
            let lines_held = match on_tape.get(&name) {
                Some((_, Stage::Whole)) => {
                    already.push(name);
                    continue;
                }
                Some((_, Stage::Lines(lines))) => Some(*lines),
                None => None,
            };
            let last = Place::Line(boot, speaking.last.monotonic_ns);
            let held_back = horizon.is_some_and(|horizon| last >= horizon)
                || wall_horizon.is_some_and(|horizon| speaking.last.wall_ns >= horizon);
            let precedes = lines_held.is_none()
                && held_reach
                    .is_some_and(|reach| Place::Line(boot, speaking.first.monotonic_ns) < reach);
            let why = if stopped {
                Some(Left::AfterLeft)
            } else if !speaking.file.closed {
                Some(Left::Open)
            } else if held_back {
                Some(Left::CouldBePreceded)
            } else if precedes {
                Some(Left::Precedes)
            } else {
                None
            };
            match why {
                Some(why) => {
                    stopped = true;
                    left.push((name, why));
                }
                None => files.push_back((speaking, lines_held)),
            }
        }
        if !files.is_empty() {
            cursors.push(Cursor {
                process: writer.process,
                boot,
                anchor: anchor.clone(),
                recorder: tracked,
                files,
                reading: None,
            });
        }
    }
    already.sort();
    left.sort();

    let mut appender = Appender::open(tape, level, segment_bytes)?;
    if cursors.is_empty() && silent.is_empty() {
        let closed = appender.close(now())?;
        return Ok(Report {
            imported: Vec::new(),
            held: already,
            left,
            appended: 0,
            closed,
        });
    }
    let began = appender.next();
    let me = RunId(began);
    for what in appender.beginning(importer) {
        appender.append(now(), &what)?;
    }
    let appended = append_all(&mut appender, silent, cursors, me, now);
    // Whatever stopped the import, the importer says it has stopped, and what it appended
    // stands: the next import goes on from there.
    let stopped = appender.append(now(), &What::Stopped { run: me, by: me });
    let count = appender.next().0 - began.0;
    let closed = appender.close(now());
    let imported = appended?;
    stopped?;
    Ok(Report {
        imported,
        held: already,
        left,
        appended: count,
        closed: closed?,
    })
}

/// An imported writer as the import goes on with it: its name on the tape, and its streams.
struct Tracked {
    run: RunId,
    streams: BTreeMap<(String, String), StreamId>,
}

/// What is next of a writer's files.
enum Item {
    /// A file's lines follow. It stands where the file's first line does.
    Begin {
        file: Surveyed,
        first: Stamp,
    },
    Line {
        at: Stamp,
        line: Line,
    },
    Marker(Stamp),
    /// A file's lines are all appended.
    End(Imported),
}

/// What a file being read gives next.
enum Read {
    Record(jsonl::Record),
    Marker(jsonl::Available),
    /// Its end, as the file that was surveyed.
    End,
}

/// A file being read.
struct Reading {
    segment: Box<jsonl::Segment<File>>,
    /// The lines read of it so far, and the digest of them.
    lines: u64,
    digest: SegmentDigest,
    /// The number of its lines when it was surveyed.
    total: u64,
    /// What is stated of it once they are all appended.
    stated: Imported,
}

impl Reading {
    fn next(&mut self) -> Result<Read, Error> {
        let name = &self.stated.name;
        let next = self.segment.next_line().map_err(|error| Error::Source {
            name: name.clone(),
            error,
        })?;
        match next {
            jsonl::Next::Record(record) => {
                self.digest.record(&record);
                self.lines += 1;
                Ok(Read::Record(record))
            }
            jsonl::Next::Available(available) => {
                self.digest.available(&available);
                self.lines += 1;
                Ok(Read::Marker(available))
            }
            jsonl::Next::End(jsonl::End::Closed)
                if self.lines == self.total && self.digest.so_far() == self.stated.digest =>
            {
                Ok(Read::End)
            }
            jsonl::Next::End(jsonl::End::Closed | jsonl::End::Open) => {
                Err(Error::Changed { name: name.clone() })
            }
        }
    }
}

/// A writer's files being read, in order.
struct Cursor {
    process: u64,
    boot: u64,
    /// The name of its boot.
    anchor: String,
    /// The writer on the tape, once it has begun there.
    recorder: Option<Tracked>,
    /// Each file to import, with the number of its lines the tape already holds where it is
    /// begun there.
    files: VecDeque<(Speaking, Option<u64>)>,
    reading: Option<Reading>,
}

impl Cursor {
    /// What is next of the writer's files. None when they are all appended.
    fn next(&mut self) -> Result<Option<Item>, Error> {
        loop {
            let Some(reading) = &mut self.reading else {
                let Some((speaking, lines_held)) = self.files.pop_front() else {
                    return Ok(None);
                };
                let Speaking { file, first, .. } = speaking;
                let opened = jsonl::open(&file.path).map_err(|error| Error::Source {
                    name: file.name.clone(),
                    error,
                })?;
                let segment = match opened {
                    jsonl::Opened::Segment(segment) => segment,
                    jsonl::Opened::Empty => return Err(Error::Changed { name: file.name }),
                };
                let mut reading = Reading {
                    digest: SegmentDigest::of(segment.header()),
                    segment,
                    lines: 0,
                    total: file.records + file.markers,
                    stated: Imported {
                        name: file.name.clone(),
                        digest: file.digest,
                    },
                };
                match lines_held {
                    None => {
                        self.reading = Some(reading);
                        return Ok(Some(Item::Begin { file, first }));
                    }
                    Some(lines) => {
                        // The lines the tape holds are passed over. The file's digest is what
                        // the tape states, so they are the lines that were appended.
                        for _ in 0..lines {
                            match reading.next()? {
                                Read::Record(_) | Read::Marker(_) => {}
                                Read::End => return Err(Error::Changed { name: file.name }),
                            }
                        }
                        self.reading = Some(reading);
                        continue;
                    }
                }
            };
            return match reading.next()? {
                Read::Record(record) => {
                    let (at, line) = line_of(record).map_err(|why| Error::Own {
                        name: reading.stated.name.clone(),
                        line: reading.lines,
                        why,
                    })?;
                    Ok(Some(Item::Line { at, line }))
                }
                Read::Marker(available) => Ok(Some(Item::Marker(Stamp {
                    wall_ns: available.wall_ns,
                    monotonic_ns: available.monotonic_ns,
                }))),
                Read::End => {
                    let stated = reading.stated.clone();
                    self.reading = None;
                    Ok(Some(Item::End(stated)))
                }
            };
        }
    }

    /// Where an item of this writer stands. That a file's lines are all on the tape is stated
    /// as soon as the last of them is appended, so of one writer one file is under way at a
    /// time.
    fn place(&self, item: &Item) -> Place {
        match item {
            Item::Begin { first: at, .. } | Item::Line { at, .. } | Item::Marker(at) => {
                Place::Line(self.boot, at.monotonic_ns)
            }
            Item::End(_) => Place::Importer,
        }
    }
}

/// The imported writer of a cursor, begun on the tape at an instant if it has not yet.
fn recorder_of<'a>(
    slot: &'a mut Option<Tracked>,
    appender: &mut Appender,
    process: u64,
    at: Stamp,
) -> Result<&'a mut Tracked, Error> {
    match slot {
        Some(recorder) => Ok(recorder),
        empty => {
            let began = Run {
                process,
                monotonic_clock: jsonl::MONOTONIC_CLOCK.to_owned(),
                identity: Identity::Imported {
                    format: jsonl::FORMAT.to_owned(),
                },
            };
            let run = RunId(appender.append(at, &What::Began(began))?);
            Ok(empty.insert(Tracked {
                run,
                streams: BTreeMap::new(),
            }))
        }
    }
}

/// Append what the importer states of each file with no line, then every line of the files
/// that have them, in the order across processes.
fn append_all(
    appender: &mut Appender,
    silent: Vec<(Surveyed, bool)>,
    cursors: Vec<Cursor>,
    me: RunId,
    now: &dyn Fn() -> Stamp,
) -> Result<Vec<Imported>, Error> {
    let state = |channel: &str, bytes: Vec<u8>| What::Stated {
        run: me,
        channel: channel.to_owned(),
        bytes,
    };
    let mut imported = Vec::new();
    for (file, begun) in silent {
        if !begun {
            let stated = Importing {
                name: file.name.clone(),
                digest: file.digest,
                lines: None,
                header: file.header,
            };
            appender.append(now(), &state(IMPORTING, stated.statement()))?;
        }
        let stated = Imported {
            name: file.name,
            digest: file.digest,
        };
        let at = now();
        appender.append(at, &state(IMPORTED, stated.statement()))?;
        appender.mark(at)?;
        imported.push(stated);
    }

    // Each writer with the next of its files, in a fixed order, so that of two that stand at
    // one place the same one goes first.
    let mut heads: Vec<(Cursor, Item)> = Vec::new();
    for mut cursor in cursors {
        if let Some(item) = cursor.next()? {
            heads.push((cursor, item));
        }
    }
    // The bytes of lines appended since the last mark.
    let mut unmarked = 0u64;
    let weight = |bytes: &[u8]| 64 + u64::try_from(bytes.len()).expect("a length fits 64 bits");
    loop {
        let mut first: Option<(Place, usize)> = None;
        for (index, (cursor, item)) in heads.iter().enumerate() {
            let place = cursor.place(item);
            if first.is_none_or(|(least, _)| place < least) {
                first = Some((place, index));
            }
        }
        let Some((_, index)) = first else {
            return Ok(imported);
        };
        let (mut cursor, item) = heads.remove(index);
        match item {
            Item::Begin { file, first } => {
                let recorder = recorder_of(&mut cursor.recorder, appender, cursor.process, first)?;
                let stated = Importing {
                    name: file.name,
                    digest: file.digest,
                    lines: Some(StatedLines {
                        records: file.records,
                        markers: file.markers,
                        writer: recorder.run,
                        boot: cursor.anchor.clone(),
                    }),
                    header: file.header,
                };
                appender.append(now(), &state(IMPORTING, stated.statement()))?;
            }
            Item::End(stated) => {
                let at = now();
                appender.append(at, &state(IMPORTED, stated.statement()))?;
                appender.mark(at)?;
                unmarked = 0;
                imported.push(stated);
            }
            Item::Marker(at) => {
                let recorder = recorder_of(&mut cursor.recorder, appender, cursor.process, at)?;
                let marker = What::Stated {
                    run: recorder.run,
                    channel: AVAILABLE.to_owned(),
                    bytes: Vec::new(),
                };
                appender.append(at, &marker)?;
                unmarked += weight(&[]);
            }
            Item::Line { at, line } => {
                let recorder = recorder_of(&mut cursor.recorder, appender, cursor.process, at)?;
                let what = match line {
                    Line::Own { channel, bytes } => {
                        unmarked += weight(&bytes);
                        What::Stated {
                            run: recorder.run,
                            channel,
                            bytes,
                        }
                    }
                    Line::Frame {
                        origin,
                        channel,
                        frame,
                    } => {
                        unmarked += weight(&frame.bytes);
                        let key = (origin, channel);
                        let stream = match recorder.streams.get(&key) {
                            Some(stream) => *stream,
                            None => {
                                let opened = What::Opened(Opened {
                                    run: recorder.run,
                                    origin: key.0.clone(),
                                    channel: key.1.clone(),
                                    carried: Carried::Unstated,
                                });
                                let stream = StreamId(appender.append(at, &opened)?);
                                recorder.streams.insert(key, stream);
                                stream
                            }
                        };
                        What::Received { stream, frame }
                    }
                };
                appender.append(at, &what)?;
            }
        }
        // A mark falls between lines, so what is with the drive is whole lines.
        if unmarked >= MARK_BYTES {
            appender.mark(now())?;
            unmarked = 0;
        }
        if let Some(item) = cursor.next()? {
            heads.insert(index, (cursor, item));
        }
    }
}
