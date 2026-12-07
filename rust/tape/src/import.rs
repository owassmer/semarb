//! Import: what a recorder wrote as JSON lines, onto the tape as what those lines state.
//!
//! The lines state, of each frame, the process that received it, its origin, its channel and
//! its two receipt instants. They state no connection, and nothing of their writer but its
//! process and its clocks. The import asserts that and no more, and reads none of the
//! recorder's own grammar.
//!
//! - A recorder process is a writer imported. It begins, on the tape, at its first line.
//! - Each origin and channel it received on is one stream of it, opened at its first frame
//!   there, with [`TRANSPORT`] as its transport and no endpoint. A frame is received on its
//!   channel's stream, with the kind [`TEXT`] or [`BINARY`], as the line gives it.
//! - A record of the recorder's own (a connection made, a request sent, a keep rule, a count)
//!   is that writer's statement, verbatim, on the channel it wrote it on. What such a statement
//!   establishes of a connection or of coverage is for the reader of the recorder's own
//!   grammar to say.
//! - An availability marker is that writer's statement on the channel [`AVAILABLE`], with no
//!   bytes, at the marker's instants: what the writer wrote before it was readable from its
//!   file by then.
//!
//! So one line is one record, and every line can be rebuilt from the tape: [`verify`] does, and
//! holds each file to the digest of everything a reader reads of it. A line the tape could not
//! state so (a record of the recorder's own that is binary, or on the channel of the markers)
//! is refused before anything is appended.
//!
//! The importing writer states [`IMPORTING`] before a file's first line and [`IMPORTED`] after
//! its last, so each statement is true at every cut. An import that stops part of the way
//! through a file, by a fault or by being killed, is gone on with by the next: the tape says
//! which files are begun and how many of each one's lines it holds. Nothing is ever removed.
//!
//! # The order across recorder processes
//!
//! Each process's own order is kept. Across processes the order is the host's receipt clock.
//! Within one boot of the host that is the monotonic clock itself, which every process reads
//! from the same source. (Wall time less monotonic time is not constant within a boot: this
//! monotonic clock stands still while the host sleeps.) Which processes shared a boot the
//! lines do not state, and this is what establishes it. Processes that ran at the same wall
//! time ran in one boot, there being one host. A process that began after the others had
//! ended is in their boot unless its monotonic clock reads less than theirs had reached, which
//! a new boot makes it do; where it reads more after a new boot all the same, the order is
//! theirs first either way. Boots follow one another.
//!
//! A process number is a writer's name only within a boot, and numbers recur: where a file's
//! first monotonic instant is less than the one before it of the same number had reached, it
//! is another writer.
//!
//! A segment is imported once it reads as closed, and no line is imported that a segment still
//! open could yet precede: one that has a line, from that line on; one that has none, from the
//! instant in its name on.

use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};

use crate::directory::{self, Appender, Reader};
use crate::jsonl::{self, SegmentDigest};
use crate::record::{Cut, Frame, Identity, Opened, Run, RunId, Seq, Stamp, StreamId, What};

/// The channel on which an importing writer states that a file's lines follow. The statement is
/// the file's name, a newline, its writer's process, a newline, and the file's header line.
pub const IMPORTING: &str = "tape/importing";

/// The channel on which an importing writer states that a file's lines are all on the tape.
/// The statement is five lines: the file's name, its writer's process, its number of records,
/// its number of availability markers, and its digest ([`SegmentDigest`]).
pub const IMPORTED: &str = "tape/imported";

/// The channel of an imported writer's availability markers.
pub const AVAILABLE: &str = "jsonl/available";

/// The transport of an imported writer's stream.
pub const TRANSPORT: &str = "a recorder's channel, as its JSON lines state it";

/// The kind of a frame the lines give as text, and of one they give as binary: the numbers a
/// WebSocket gives a message of each.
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
    /// A part of it is missing, or there is a part too many.
    Parts,
    /// The file's name is not UTF-8, or the digest is not.
    Text,
    /// A number is not decimal digits, or does not fit 64 bits.
    Number,
    /// The header line is not a header.
    Header(jsonl::HeaderFault),
    /// It says a file's lines follow while another file of that process number is under way.
    UnderWay,
    /// It says a file's lines are all on the tape, and that file is not the one under way.
    NotUnderWay,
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
    /// A source file is no longer what it was when it was first read through.
    Changed {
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
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(error) => write!(f, "{error}"),
            Error::Tape(error) => write!(f, "the tape: {error}"),
            Error::Source { name, error } => write!(f, "{name}: {error}"),
            Error::Changed { name } => write!(f, "{name}: it is no longer what it was"),
            Error::Own { name, line, why } => write!(
                f,
                "{name}: line {line} is a record of the recorder's own that the tape cannot state: {why:?}"
            ),
            Error::Statement { seq, fault } => {
                write!(f, "record {}: not an importer's statement: {fault:?}", seq.0)
            }
        }
    }
}

impl std::error::Error for Error {}

impl From<directory::Error> for Error {
    fn from(error: directory::Error) -> Self {
        Error::Tape(error)
    }
}

/// The number a run of decimal digits writes.
fn number(digits: &[u8]) -> Result<u64, NotAStatement> {
    if digits.is_empty() {
        return Err(NotAStatement::Number);
    }
    let mut number = 0u64;
    for digit in digits {
        if !digit.is_ascii_digit() {
            return Err(NotAStatement::Number);
        }
        number = number
            .checked_mul(10)
            .and_then(|tens| tens.checked_add(u64::from(digit - b'0')))
            .ok_or(NotAStatement::Number)?;
    }
    Ok(number)
}

fn text(bytes: &[u8]) -> Result<String, NotAStatement> {
    String::from_utf8(bytes.to_vec()).map_err(|_| NotAStatement::Text)
}

/// The statement that a file's lines follow.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Importing {
    pub name: String,
    pub process: u64,
    /// The file's header line, as it stands in the file.
    pub header: Vec<u8>,
}

impl Importing {
    fn statement(&self) -> Vec<u8> {
        let mut bytes = format!("{}\n{}\n", self.name, self.process).into_bytes();
        bytes.extend_from_slice(&self.header);
        bytes
    }

    fn of(bytes: &[u8]) -> Result<Importing, NotAStatement> {
        let mut parts = bytes.splitn(3, |byte| *byte == b'\n');
        let mut part = || parts.next().ok_or(NotAStatement::Parts);
        Ok(Importing {
            name: text(part()?)?,
            process: number(part()?)?,
            header: part()?.to_vec(),
        })
    }
}

/// The statement that a file's lines are all on the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Imported {
    pub name: String,
    pub process: u64,
    pub records: u64,
    pub markers: u64,
    pub digest: String,
}

impl Imported {
    fn statement(&self) -> Vec<u8> {
        format!(
            "{}\n{}\n{}\n{}\n{}",
            self.name, self.process, self.records, self.markers, self.digest
        )
        .into_bytes()
    }

    fn of(bytes: &[u8]) -> Result<Imported, NotAStatement> {
        let mut parts = bytes.split(|byte| *byte == b'\n');
        let mut part = || parts.next().ok_or(NotAStatement::Parts);
        let stated = Imported {
            name: text(part()?)?,
            process: number(part()?)?,
            records: number(part()?)?,
            markers: number(part()?)?,
            digest: text(part()?)?,
        };
        match parts.next() {
            None => Ok(stated),
            Some(_) => Err(NotAStatement::Parts),
        }
    }
}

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

/// An imported writer on the tape.
#[derive(Debug, Clone)]
struct Recorder {
    run: RunId,
    /// Its streams, by origin and channel.
    streams: BTreeMap<(String, String), StreamId>,
    /// The monotonic instant of its last line on the tape.
    reached: u64,
}

/// What the tape holds of earlier imports.
#[derive(Default)]
struct Held {
    /// The files whose lines are all on the tape.
    imported: BTreeMap<String, Imported>,
    /// The files begun and not ended: the number of their lines the tape holds.
    begun: BTreeMap<String, u64>,
    /// The latest imported writer of each process number.
    recorders: BTreeMap<u64, Recorder>,
}

fn already_held(tape: &Path) -> Result<Held, Error> {
    let mut held = Held::default();
    if !tape.exists() {
        return Ok(held);
    }
    // Every imported writer, with its process number, and the latest of each number.
    let mut writers: BTreeMap<RunId, (u64, Recorder)> = BTreeMap::new();
    let mut latest: BTreeMap<u64, RunId> = BTreeMap::new();
    let mut streams: BTreeMap<StreamId, RunId> = BTreeMap::new();
    // The file each process number's lines belong to, where one is under way.
    let mut under_way: BTreeMap<u64, String> = BTreeMap::new();
    let mut reader = Reader::open(tape);
    loop {
        let record = match reader.next_item()? {
            directory::Next::Record(record) => record,
            directory::Next::Marked { .. } => continue,
            directory::Next::End(_) => break,
        };
        let seq = record.seq;
        let fault = |fault| Error::Statement { seq, fault };
        // The imported writer whose line the record is, if it is one.
        let line_of = match record.what {
            What::Began(began) => {
                if began.identity == Identity::Imported {
                    let recorder = Recorder {
                        run: RunId(seq),
                        streams: BTreeMap::new(),
                        reached: record.at.monotonic_ns,
                    };
                    writers.insert(RunId(seq), (began.process, recorder));
                    latest.insert(began.process, RunId(seq));
                }
                None
            }
            What::Opened(opened) => {
                if let Some((_, recorder)) = writers.get_mut(&opened.run) {
                    streams.insert(StreamId(seq), opened.run);
                    recorder
                        .streams
                        .insert((opened.origin, opened.channel), StreamId(seq));
                }
                None
            }
            What::Received { stream, .. } => streams.get(&stream).copied(),
            What::Stated {
                run,
                channel,
                bytes,
            } => {
                if writers.contains_key(&run) {
                    Some(run)
                } else if channel == IMPORTING {
                    let stated = Importing::of(&bytes).map_err(fault)?;
                    held.begun.insert(stated.name.clone(), 0);
                    if under_way.insert(stated.process, stated.name).is_some() {
                        return Err(fault(NotAStatement::UnderWay));
                    }
                    None
                } else if channel == IMPORTED {
                    let stated = Imported::of(&bytes).map_err(fault)?;
                    if under_way.remove(&stated.process).as_ref() != Some(&stated.name) {
                        return Err(fault(NotAStatement::NotUnderWay));
                    }
                    held.begun.remove(&stated.name);
                    held.imported.insert(stated.name.clone(), stated);
                    None
                } else {
                    None
                }
            }
            What::Stopped { .. } | What::Sent { .. } | What::Ended { .. } => None,
        };
        if let Some((process, recorder)) = line_of.and_then(|run| writers.get_mut(&run)) {
            recorder.reached = record.at.monotonic_ns;
            if let Some(lines) = under_way
                .get(process)
                .and_then(|name| held.begun.get_mut(name))
            {
                *lines += 1;
            }
        }
    }
    for (process, run) in latest {
        if let Some((_, recorder)) = writers.remove(&run) {
            held.recorders.insert(process, recorder);
        }
    }
    Ok(held)
}

/// What reading a source file through found, of one whose writer has flushed its header.
struct Surveyed {
    name: String,
    path: PathBuf,
    process: u64,
    header: Vec<u8>,
    records: u64,
    markers: u64,
    digest: String,
    /// The instants of its first line after the header, and of its last.
    first: Option<Stamp>,
    last: Option<Stamp>,
    closed: bool,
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
    let (mut first, mut last) = (None, None);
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
            jsonl::Next::End(end) => break end == jsonl::End::Closed,
        };
        if first.is_none() {
            first = Some(at);
        }
        last = Some(at);
    };
    Ok(Some(Surveyed {
        name: name.to_owned(),
        path: path.to_owned(),
        process: segment.header().host_pid,
        header: segment.header_line().to_vec(),
        records,
        markers,
        digest: digest.hex(),
        first,
        last,
        closed,
    }))
}

/// One writer's files, in order: a process number through files whose monotonic clock goes on.
struct Writer {
    process: u64,
    files: Vec<Surveyed>,
}

impl Writer {
    /// The instants of its first line and of its last, if any of its files has a line.
    fn span(&self) -> Option<(Stamp, Stamp)> {
        let first = self.files.iter().find_map(|file| file.first)?;
        let last = self.files.iter().rev().find_map(|file| file.last)?;
        Some((first, last))
    }

    fn open(&self) -> bool {
        self.files.iter().any(|file| !file.closed)
    }
}

/// Where something stands in the order of an import.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Place {
    /// What the importer states of a file with nothing to wait for: before every line.
    Importer,
    /// A line: its writer's boot, then its monotonic instant.
    Line(u64, u64),
}

/// What is next of a writer's files.
enum Item {
    /// A file's lines follow. It stands where the file's first line does.
    Begin {
        stated: Importing,
        at: Place,
    },
    Line {
        at: Stamp,
        line: Line,
    },
    Marker(Stamp),
    /// A file's lines are all appended.
    End(Imported),
}

/// A file being read.
struct Reading {
    segment: Box<jsonl::Segment<File>>,
    /// The lines read of it so far.
    lines: u64,
    /// What is stated of it once they are all appended.
    stated: Imported,
}

/// How far a file to import is on the tape.
#[derive(Debug, Clone, Copy)]
enum OnTape {
    /// Nothing of it: that its lines follow is yet to be stated.
    NotBegun,
    /// That its lines follow, and this many of them.
    Lines(u64),
}

/// A writer's files being read, in order.
struct Cursor {
    process: u64,
    /// The boot its lines are in. None for a writer none of whose files has a line.
    boot: Option<u64>,
    /// The writer on the tape, once it has begun there.
    recorder: Option<Recorder>,
    files: VecDeque<(Surveyed, OnTape)>,
    reading: Option<Reading>,
    head: Option<Item>,
}

/// The boot of a writer that has a line. Every such writer was given one where the boots were
/// told apart, from its first line and its last.
fn boot_of(boot: Option<u64>) -> u64 {
    boot.expect("a writer with a line is in a boot")
}

impl Cursor {
    fn advance(&mut self) -> Result<(), Error> {
        let reading = match &mut self.reading {
            Some(reading) => reading,
            empty => {
                let Some((file, on_tape)) = self.files.pop_front() else {
                    self.head = None;
                    return Ok(());
                };
                let name = file.name.clone();
                let fault = |error| Error::Source {
                    name: name.clone(),
                    error,
                };
                let jsonl::Opened::Segment(mut segment) = jsonl::open(&file.path).map_err(fault)?
                else {
                    return Err(Error::Changed { name });
                };
                let stated = Imported {
                    name: file.name.clone(),
                    process: file.process,
                    records: file.records,
                    markers: file.markers,
                    digest: file.digest,
                };
                match on_tape {
                    OnTape::NotBegun => {
                        let at = match file.first {
                            Some(first) => Place::Line(boot_of(self.boot), first.monotonic_ns),
                            None => Place::Importer,
                        };
                        let begin = Importing {
                            name: file.name,
                            process: file.process,
                            header: file.header,
                        };
                        self.head = Some(Item::Begin { stated: begin, at });
                        *empty = Some(Reading {
                            segment,
                            lines: 0,
                            stated,
                        });
                        return Ok(());
                    }
                    OnTape::Lines(lines) => {
                        // The lines the tape holds are passed over.
                        for _ in 0..lines {
                            match segment.next_line().map_err(fault)? {
                                jsonl::Next::Record(_) | jsonl::Next::Available(_) => {}
                                jsonl::Next::End(_) => return Err(Error::Changed { name }),
                            }
                        }
                        empty.insert(Reading {
                            segment,
                            lines,
                            stated,
                        })
                    }
                }
            }
        };
        let name = reading.stated.name.clone();
        let changed = || Error::Changed { name: name.clone() };
        let next = reading.segment.next_line().map_err(|error| Error::Source {
            name: name.clone(),
            error,
        })?;
        let item = match next {
            jsonl::Next::Record(record) => {
                reading.lines += 1;
                // The survey read this line as one the tape can state.
                let (at, line) = line_of(record).map_err(|_| changed())?;
                Item::Line { at, line }
            }
            jsonl::Next::Available(available) => {
                reading.lines += 1;
                Item::Marker(Stamp {
                    wall_ns: available.wall_ns,
                    monotonic_ns: available.monotonic_ns,
                })
            }
            jsonl::Next::End(jsonl::End::Closed)
                if reading.lines == reading.stated.records + reading.stated.markers =>
            {
                let stated = reading.stated.clone();
                self.reading = None;
                Item::End(stated)
            }
            jsonl::Next::End(jsonl::End::Closed | jsonl::End::Open) => return Err(changed()),
        };
        self.head = Some(item);
        Ok(())
    }

    /// Where the head stands. That a file's lines are all on the tape is stated as soon as the
    /// last of them is appended, so of one process number one file is under way at a time.
    fn place(&self) -> Option<Place> {
        Some(match self.head.as_ref()? {
            Item::Begin { at, .. } => *at,
            Item::Line { at, .. } | Item::Marker(at) => {
                Place::Line(boot_of(self.boot), at.monotonic_ns)
            }
            Item::End(_) => Place::Importer,
        })
    }
}

/// What an import did.
#[derive(Debug)]
pub struct Report {
    /// The files whose last line this import appended, in the order their ends were reached.
    pub imported: Vec<Imported>,
    /// The files left for a later import, each with why.
    pub left: Vec<(String, &'static str)>,
    /// The records appended, the importer's own included.
    pub appended: u64,
    /// The cut the tape stops at.
    pub closed: Cut,
}

/// Import the segments of JSON lines in a directory that the tape does not hold yet.
/// `importer` is the importing writer, and `now` its clock.
pub fn import(
    source: &Path,
    tape: &Path,
    importer: Run,
    level: i32,
    segment_bytes: u64,
    now: &dyn Fn() -> Stamp,
) -> Result<Report, Error> {
    let held = already_held(tape)?;

    // Read every segment not wholly on the tape through, before anything is appended. A file
    // not named as the recorder names a segment is not one.
    let mut names = Vec::new();
    for entry in fs::read_dir(source).map_err(Error::Io)? {
        let entry = entry.map_err(Error::Io)?;
        if let Some(name) = entry.file_name().to_str() {
            if let Some(begun) = jsonl::begun(name) {
                if !held.imported.contains_key(name) {
                    names.push((name.to_owned(), begun, entry.path()));
                }
            }
        }
    }
    names.sort();
    let mut left = Vec::new();
    let mut by_process: BTreeMap<u64, Vec<Surveyed>> = BTreeMap::new();
    // No line is imported that a segment still open could yet precede. An open segment with no
    // line yet could precede anything at or after the instant in its name.
    let mut wall_horizon: Option<u64> = None;
    let mut hold_from = |begun: u64| {
        wall_horizon = Some(match wall_horizon {
            Some(horizon) => horizon.min(begun),
            None => begun,
        });
    };
    for (name, begun, path) in &names {
        match survey(name, path)? {
            Some(file) => {
                if !file.closed && file.first.is_none() {
                    hold_from(*begun);
                }
                by_process.entry(file.process).or_default().push(file);
            }
            None => {
                hold_from(*begun);
                left.push((name.clone(), "its writer has flushed no line"));
            }
        }
    }

    // A process number's files are one writer's while their monotonic clock goes on.
    let mut writers: Vec<Writer> = Vec::new();
    for (process, files) in by_process {
        let mut reached: Option<u64> = None;
        let mut writer = Writer {
            process,
            files: Vec::new(),
        };
        for file in files {
            let another = matches!(
                (file.first, reached),
                (Some(first), Some(reached)) if first.monotonic_ns < reached
            );
            if another {
                writers.push(std::mem::replace(
                    &mut writer,
                    Writer {
                        process,
                        files: Vec::new(),
                    },
                ));
            }
            if let Some(last) = file.last {
                reached = Some(last.monotonic_ns);
            }
            writer.files.push(file);
        }
        writers.push(writer);
    }

    // The boot of each writer that has a line, in the order of their first wall instants.
    let mut spans: Vec<(usize, Stamp, Stamp)> = writers
        .iter()
        .enumerate()
        .filter_map(|(index, writer)| writer.span().map(|(first, last)| (index, first, last)))
        .collect();
    spans.sort_by_key(|(_, first, _)| first.wall_ns);
    let mut boots: Vec<Option<u64>> = vec![None; writers.len()];
    let mut boot = 0u64;
    // The latest wall instant and the greatest monotonic instant the boot's writers reached.
    let mut reached: Option<(u64, u64)> = None;
    for (index, first, last) in spans {
        if let Some((wall, monotonic)) = reached {
            if first.wall_ns > wall && first.monotonic_ns < monotonic {
                boot += 1;
                reached = None;
            }
        }
        boots[index] = Some(boot);
        // A writer whose segment is open is running now.
        let until = if writers[index].open() {
            u64::MAX
        } else {
            last.wall_ns
        };
        reached = Some(match reached {
            Some((wall, monotonic)) => (wall.max(until), monotonic.max(last.monotonic_ns)),
            None => (until, last.monotonic_ns),
        });
    }
    // An open segment with a line could precede anything from that line on.
    let mut horizon: Option<(u64, u64)> = None;
    for (writer, boot) in writers.iter().zip(&boots) {
        for file in writer.files.iter().filter(|file| !file.closed) {
            if let Some(first) = file.first {
                let from = (boot_of(*boot), first.monotonic_ns);
                horizon = Some(match horizon {
                    Some(horizon) => horizon.min(from),
                    None => from,
                });
            }
        }
    }

    let mut cursors = Vec::new();
    for (writer, boot) in writers.into_iter().zip(boots) {
        // The writer goes on from the one of its number on the tape where its first file is
        // begun there, or its monotonic clock goes on from where that one reached.
        let goes_on = held.recorders.get(&writer.process).filter(|recorder| {
            let begun = writer
                .files
                .first()
                .is_some_and(|file| held.begun.contains_key(&file.name));
            begun
                || writer
                    .span()
                    .is_none_or(|(first, _)| first.monotonic_ns >= recorder.reached)
        });
        let mut cursor = Cursor {
            process: writer.process,
            boot,
            recorder: goes_on.cloned(),
            files: VecDeque::new(),
            reading: None,
            head: None,
        };
        let mut stopped = false;
        for file in writer.files {
            let held_back = match file.last {
                Some(last) => {
                    let at = (boot_of(boot), last.monotonic_ns);
                    horizon.is_some_and(|horizon| at >= horizon)
                        || wall_horizon.is_some_and(|horizon| last.wall_ns >= horizon)
                }
                // A file with no line has nothing an open segment could precede.
                None => false,
            };
            let why = if stopped {
                Some("a file of its writer before it is left")
            } else if !file.closed {
                Some("it is still open")
            } else if held_back {
                Some("a segment still open could yet precede its lines")
            } else {
                None
            };
            match why {
                Some(why) => {
                    stopped = true;
                    left.push((file.name, why));
                }
                None => {
                    let on_tape = match held.begun.get(&file.name) {
                        Some(lines) => OnTape::Lines(*lines),
                        None => OnTape::NotBegun,
                    };
                    cursor.files.push_back((file, on_tape));
                }
            }
        }
        if !cursor.files.is_empty() {
            cursors.push(cursor);
        }
    }
    left.sort();

    let mut appender = Appender::open(tape, level, segment_bytes)?;
    if cursors.is_empty() {
        let closed = appender.close(now())?;
        return Ok(Report {
            imported: Vec::new(),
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
    let merged = merge(&mut appender, cursors, me, now);
    // Whatever stopped the import, the importer says it has stopped, and what it appended
    // stands: the next import goes on from there.
    let stopped = appender.append(now(), &What::Stopped { run: me, by: me });
    let appended = appender.next().0 - began.0;
    let closed = appender.close(now());
    let imported = merged?;
    stopped?;
    Ok(Report {
        imported,
        left,
        appended,
        closed: closed?,
    })
}

/// The imported writer of a cursor, begun on the tape at an instant if it has not yet.
fn recorder_of<'a>(
    slot: &'a mut Option<Recorder>,
    appender: &mut Appender,
    process: u64,
    at: Stamp,
) -> Result<&'a mut Recorder, Error> {
    match slot {
        Some(recorder) => Ok(recorder),
        empty => {
            let began = Run {
                process,
                monotonic_clock: jsonl::MONOTONIC_CLOCK.to_owned(),
                identity: Identity::Imported,
            };
            let run = RunId(appender.append(at, &What::Began(began))?);
            Ok(empty.insert(Recorder {
                run,
                streams: BTreeMap::new(),
                reached: at.monotonic_ns,
            }))
        }
    }
}

/// Append every line of the files to import, in the order across processes.
fn merge(
    appender: &mut Appender,
    mut cursors: Vec<Cursor>,
    me: RunId,
    now: &dyn Fn() -> Stamp,
) -> Result<Vec<Imported>, Error> {
    let mut imported = Vec::new();
    for cursor in &mut cursors {
        cursor.advance()?;
    }
    // The bytes of lines appended since the last mark.
    let mut unmarked = 0u64;
    let weight = |bytes: &[u8]| 64 + u64::try_from(bytes.len()).expect("a length fits 64 bits");
    loop {
        // The writer whose head stands first.
        let mut first: Option<(Place, usize)> = None;
        for (index, cursor) in cursors.iter().enumerate() {
            if let Some(place) = cursor.place() {
                if first.is_none_or(|(least, _)| place < least) {
                    first = Some((place, index));
                }
            }
        }
        let Some((_, index)) = first else {
            return Ok(imported);
        };
        let cursor = &mut cursors[index];
        let Some(item) = cursor.head.take() else {
            return Ok(imported);
        };
        let process = cursor.process;
        match item {
            Item::Begin { stated, .. } => {
                let statement = What::Stated {
                    run: me,
                    channel: IMPORTING.to_owned(),
                    bytes: stated.statement(),
                };
                appender.append(now(), &statement)?;
            }
            Item::End(stated) => {
                let statement = What::Stated {
                    run: me,
                    channel: IMPORTED.to_owned(),
                    bytes: stated.statement(),
                };
                let at = now();
                appender.append(at, &statement)?;
                appender.mark(at)?;
                unmarked = 0;
                imported.push(stated);
            }
            Item::Marker(at) => {
                let recorder = recorder_of(&mut cursor.recorder, appender, process, at)?;
                let statement = What::Stated {
                    run: recorder.run,
                    channel: AVAILABLE.to_owned(),
                    bytes: Vec::new(),
                };
                appender.append(at, &statement)?;
                unmarked += weight(&[]);
            }
            Item::Line { at, line } => {
                let recorder = recorder_of(&mut cursor.recorder, appender, process, at)?;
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
                                    transport: TRANSPORT.to_owned(),
                                    endpoint: String::new(),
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
        cursor.advance()?;
    }
}

/// A file's lines as rebuilt from the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lines {
    pub records: u64,
    pub markers: u64,
    /// The digest of the header the importer stated and of the lines, in order.
    pub digest: String,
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
    /// The file's header is of another process than the importer stated.
    Process,
}

/// One file's check: what was stated of it, and its lines as rebuilt, or the first record
/// among them that is not a line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Checked {
    pub stated: Imported,
    pub rebuilt: Result<Lines, (Seq, NotALine)>,
}

impl Checked {
    pub fn holds(&self) -> bool {
        match &self.rebuilt {
            Ok(lines) => {
                lines.records == self.stated.records
                    && lines.markers == self.stated.markers
                    && lines.digest == self.stated.digest
            }
            Err(_) => false,
        }
    }
}

/// A line as it is rebuilt from a record of the tape.
enum Was {
    Record(jsonl::Record),
    Marker(jsonl::Available),
}

/// A file's lines as they are rebuilt.
struct Rebuilding {
    name: String,
    digest: SegmentDigest,
    records: u64,
    markers: u64,
    /// The first record of it that is not a line an import writes.
    fault: Option<(Seq, NotALine)>,
}

/// Rebuild every imported file's lines from the tape, its header included, and hold each to
/// the numbers and the digest its importer stated. A file begun and not ended is not among
/// them.
pub fn verify(tape: &Path) -> Result<Vec<Checked>, Error> {
    let mut processes: BTreeMap<RunId, u64> = BTreeMap::new();
    let mut streams: BTreeMap<StreamId, (u64, String, String)> = BTreeMap::new();
    let mut under_way: BTreeMap<u64, Rebuilding> = BTreeMap::new();
    let mut checked = Vec::new();
    let mut reader = Reader::open(tape);
    loop {
        let record = match reader.next_item()? {
            directory::Next::Record(record) => record,
            directory::Next::Marked { .. } => continue,
            directory::Next::End(_) => return Ok(checked),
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
        // The line the record was, if it was an imported writer's: its process, and the line
        // or why it is not one.
        let was: Option<(u64, Result<Was, NotALine>)> = match record.what {
            What::Began(began) => {
                if began.identity == Identity::Imported {
                    processes.insert(RunId(seq), began.process);
                }
                None
            }
            What::Opened(opened) => {
                if let Some(process) = processes.get(&opened.run) {
                    streams.insert(StreamId(seq), (*process, opened.origin, opened.channel));
                }
                None
            }
            What::Received { stream, frame } => {
                streams.get(&stream).map(|(process, origin, channel)| {
                    let frame = match frame.kind {
                        TEXT => String::from_utf8(frame.bytes)
                            .map(jsonl::Frame::Text)
                            .map_err(|_| NotALine::NotText),
                        BINARY => Ok(jsonl::Frame::Binary(frame.bytes)),
                        other => Err(NotALine::Kind(other)),
                    };
                    let rebuilt = frame.map(|frame| line(origin.clone(), channel.clone(), frame));
                    (*process, rebuilt)
                })
            }
            What::Stated {
                run,
                channel,
                bytes,
            } => match processes.get(&run) {
                Some(process) if channel == AVAILABLE => {
                    let marker = if bytes.is_empty() {
                        Ok(Was::Marker(jsonl::Available {
                            wall_ns: at.wall_ns,
                            monotonic_ns: at.monotonic_ns,
                        }))
                    } else {
                        Err(NotALine::Marker)
                    };
                    Some((*process, marker))
                }
                Some(process) => {
                    let rebuilt = String::from_utf8(bytes)
                        .map(|text| line(jsonl::OWN.to_owned(), channel, jsonl::Frame::Text(text)))
                        .map_err(|_| NotALine::NotText);
                    Some((*process, rebuilt))
                }
                None if channel == IMPORTING => {
                    let stated = Importing::of(&bytes).map_err(fault)?;
                    let header = jsonl::header_of(&stated.header)
                        .map_err(|error| fault(NotAStatement::Header(error)))?;
                    let rebuilding = Rebuilding {
                        name: stated.name,
                        digest: SegmentDigest::of(&header),
                        records: 0,
                        markers: 0,
                        fault: (header.host_pid != stated.process)
                            .then_some((seq, NotALine::Process)),
                    };
                    // A second file of a process number while the first is under way is lines
                    // on the tape twice.
                    if under_way.insert(stated.process, rebuilding).is_some() {
                        return Err(fault(NotAStatement::UnderWay));
                    }
                    None
                }
                None if channel == IMPORTED => {
                    let stated = Imported::of(&bytes).map_err(fault)?;
                    let rebuilding = match under_way.remove(&stated.process) {
                        Some(rebuilding) if rebuilding.name == stated.name => rebuilding,
                        Some(_) | None => return Err(fault(NotAStatement::NotUnderWay)),
                    };
                    let rebuilt = match rebuilding.fault {
                        Some(fault) => Err(fault),
                        None => Ok(Lines {
                            records: rebuilding.records,
                            markers: rebuilding.markers,
                            digest: rebuilding.digest.hex(),
                        }),
                    };
                    checked.push(Checked { stated, rebuilt });
                    None
                }
                None => None,
            },
            What::Stopped { .. } | What::Sent { .. } | What::Ended { .. } => None,
        };
        if let Some((process, line)) = was {
            if let Some(rebuilding) = under_way.get_mut(&process) {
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
    }
}
