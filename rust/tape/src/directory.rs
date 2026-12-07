//! The tape as a directory of segments.
//!
//! A segment's file is named for the number of its first record, in twenty decimal digits, with
//! the extension `tape`. In name order the files are the tape in order. Each segment's header
//! holds the cut it continues from, digest and all, so a reader checks that each file continues
//! from where the one before it stopped.
//!
//! One process appends at a time. It holds an exclusive lock on the file `lock` in the
//! directory for as long as it lives.
//!
//! No segment is rewritten. A writer that stops without closing leaves a segment whose bytes run
//! out after its last mark. The next writer continues, in a new segment, from that mark, and
//! what follows the mark in the old file is never read. The one file a writer removes is a last
//! segment that gives a reader no record (its writer stopped before its first mark covered
//! one): its name is the name the next segment takes.
//!
//! A reader gives the tape from any record on, and goes on giving as the tape grows: where it
//! says the tape gives no more, asking again gives what has been written since. It gives only
//! records a mark has covered. A cut of the tape for a decision is a record's number; reading
//! up to it is reading a prefix every record of which was checked, and the digest that names
//! that prefix is the first mark's at or after it.

use std::collections::BTreeMap;
use std::fmt;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io;
use std::path::{Path, PathBuf};

use crate::record::{ConnectionId, Cut, Opened, Record, Run, RunId, Seq, Stamp, What};
use crate::segment::{self, Header, Opening};

#[derive(Debug)]
pub enum Error {
    Io(io::Error),
    /// Another process is appending to the tape.
    Locked,
    /// A segment could not be read.
    Segment {
        name: String,
        error: segment::Error,
    },
    /// A segment's name is not the number of its first record.
    Named {
        name: String,
    },
    /// A segment does not continue from where the one before it stopped.
    Chain {
        name: String,
    },
    /// The tape does not hold the record a reader was asked to begin from: its first segment
    /// begins later.
    Before {
        first: Seq,
    },
    /// A record names a writer that has not begun, or a connection that is not open.
    Dangling {
        seq: Seq,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(error) => write!(f, "{error}"),
            Error::Locked => write!(f, "another process is appending to the tape"),
            Error::Segment { name, error } => write!(f, "{name}: {error}"),
            Error::Named { name } => write!(f, "{name}: not named for its first record"),
            Error::Chain { name } => {
                write!(f, "{name}: does not continue from the segment before it")
            }
            Error::Before { first } => {
                write!(f, "the tape's first segment begins at record {}", first.0)
            }
            Error::Dangling { seq } => write!(
                f,
                "record {} names a writer that has not begun or a connection that is not open",
                seq.0
            ),
        }
    }
}

impl std::error::Error for Error {}

fn name_of(first: Seq) -> String {
    format!("{:020}.tape", first.0)
}

/// The segments of a directory, by the number each is named for.
fn segments(directory: &Path) -> io::Result<Vec<(Seq, PathBuf)>> {
    let mut found = Vec::new();
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(digits) = name.to_str().and_then(|name| name.strip_suffix(".tape")) else {
            continue;
        };
        if digits.len() != 20 || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
            continue;
        }
        if let Ok(number) = digits.parse() {
            found.push((Seq(number), entry.path()));
        }
    }
    found.sort();
    Ok(found)
}

/// Give a file's bytes to the drive. This is the plain `fsync`: it survives a crash of the
/// process or of the operating system. The standard library's sync asks the drive to empty its
/// own cache as well, which on macOS takes milliseconds and waits behind every other process's
/// unwritten data.
fn sync(file: &File) -> io::Result<()> {
    rustix::fs::fsync(file).map_err(io::Error::from)
}

/// What a segment's file gives: its header, the number of records, and how its bytes stopped.
struct Through {
    header: Header,
    records: u64,
    end: segment::End,
}

/// Read a segment's file through. None when it holds no whole header.
fn through(name: &str, path: &Path) -> Result<Option<Through>, Error> {
    let fault = |error| Error::Segment {
        name: name.to_owned(),
        error,
    };
    let file = File::open(path).map_err(Error::Io)?;
    let mut reader = match segment::read(file).map_err(fault)? {
        Opening::Unwritten => return Ok(None),
        Opening::Segment(reader) => reader,
    };
    let mut records = 0;
    loop {
        match reader.next_item().map_err(fault)? {
            segment::Next::Record(_) => records += 1,
            segment::Next::Marked { .. } => {}
            segment::Next::End(end) => {
                return Ok(Some(Through {
                    header: reader.header().clone(),
                    records,
                    end,
                }))
            }
        }
    }
}

/// The one writer of a tape's directory, on one thread.
pub struct Appender {
    directory: PathBuf,
    /// Held for as long as the appender lives.
    _lock: File,
    level: i32,
    segment_bytes: u64,
    /// The segment being written. None before the first record after a segment closed.
    writer: Option<segment::Writer<File>>,
    /// The cut the next segment continues from.
    start: Cut,
    /// The cut of the last mark, which is with the drive.
    marked: Cut,
    /// The record the next append is.
    next: Seq,
    /// The writers a later segment restates, and the connections that are open.
    runs: BTreeMap<RunId, Run>,
    connections: BTreeMap<ConnectionId, Opened>,
}

impl Appender {
    /// Take the tape's directory to append to it, at a zstd level, in segments of about a size.
    /// The appender continues from the last record a reader of the directory is given.
    pub fn open(directory: &Path, level: i32, segment_bytes: u64) -> Result<Appender, Error> {
        fs::create_dir_all(directory).map_err(Error::Io)?;
        let lock = OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(directory.join("lock"))
            .map_err(Error::Io)?;
        match lock.try_lock() {
            Ok(()) => {}
            Err(TryLockError::WouldBlock) => return Err(Error::Locked),
            Err(TryLockError::Error(error)) => return Err(Error::Io(error)),
        }
        let mut start = Cut::empty();
        let mut found = segments(directory).map_err(Error::Io)?;
        while let Some((first, path)) = found.pop() {
            let name = name_of(first);
            let reached = match through(&name, &path)? {
                None => None,
                Some(through) if through.header.start.next != first => {
                    return Err(Error::Named { name })
                }
                Some(through) if through.records == 0 => None,
                Some(through) => Some(match through.end {
                    segment::End::Closed(cut) | segment::End::Open(cut) => cut,
                }),
            };
            match reached {
                Some(cut) => {
                    start = cut;
                    break;
                }
                // It gives a reader no record, and the next segment takes its name.
                None => fs::remove_file(&path).map_err(Error::Io)?,
            }
        }
        Ok(Appender {
            directory: directory.to_owned(),
            _lock: lock,
            level,
            segment_bytes,
            writer: None,
            start,
            marked: start,
            next: start.next,
            runs: BTreeMap::new(),
            connections: BTreeMap::new(),
        })
    }

    /// The record the next append is.
    pub fn next(&self) -> Seq {
        self.next
    }

    /// The cut of the last mark: everything before it is with the drive.
    pub fn marked(&self) -> Cut {
        self.marked
    }

    /// A writer that began on the tape before this appender took it, and a connection of its
    /// that is still open, go on in what this appender writes: the next segment restates them.
    /// An appender begins with none, which is right for a writer that is a new process.
    pub fn carry(&mut self, run: RunId, began: Run, connections: Vec<(ConnectionId, Opened)>) {
        self.runs.insert(run, began);
        self.connections.extend(connections);
    }

    /// Append a record, and say which record of the tape it is.
    pub fn append(&mut self, at: Stamp, what: &What) -> Result<Seq, Error> {
        let writer = match &mut self.writer {
            Some(writer) => writer,
            empty => {
                let header = Header {
                    start: self.start,
                    runs: self
                        .runs
                        .iter()
                        .map(|(name, run)| (*name, run.clone()))
                        .collect(),
                    connections: self
                        .connections
                        .iter()
                        .map(|(name, opened)| (*name, opened.clone()))
                        .collect(),
                };
                let file = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(self.directory.join(name_of(self.start.next)))
                    .map_err(Error::Io)?;
                let writer =
                    segment::Writer::create(file, &header, self.level).map_err(Error::Io)?;
                // The file's place in the directory is with the drive before any record is.
                sync(&File::open(&self.directory).map_err(Error::Io)?).map_err(Error::Io)?;
                empty.insert(writer)
            }
        };
        let seq = writer.append(at, what).map_err(Error::Io)?;
        match what {
            What::Began(run) => {
                self.runs.insert(RunId(seq), run.clone());
            }
            What::Opened(opened) => {
                self.connections.insert(ConnectionId(seq), opened.clone());
            }
            What::Ended { connection, .. } => {
                self.connections.remove(connection);
            }
            What::Received { .. } | What::Sent { .. } | What::Stated { .. } => {}
        }
        self.next = Seq(seq.0 + 1);
        Ok(seq)
    }

    /// A writer will state nothing more and hold no connection: later segments need not restate
    /// it.
    pub fn retire(&mut self, run: RunId) {
        self.runs.remove(&run);
    }

    /// Mark, and give everything appended so far to the drive. `written` is the stamp of this
    /// moment. A segment that has reached its size is closed, and the next record begins a new
    /// one.
    pub fn mark(&mut self, written: Stamp) -> Result<Cut, Error> {
        let Some(writer) = &mut self.writer else {
            return Ok(self.marked);
        };
        let cut = writer.mark(written).map_err(Error::Io)?;
        sync(writer.sink()).map_err(Error::Io)?;
        self.marked = cut;
        let length = writer.sink().metadata().map_err(Error::Io)?.len();
        if length >= self.segment_bytes {
            self.close_segment(written)?;
        }
        Ok(self.marked)
    }

    /// Close the tape for this writer: a last mark, the end of the segment, and the lock given
    /// up. The cut the tape stops at.
    pub fn close(mut self, written: Stamp) -> Result<Cut, Error> {
        self.close_segment(written)?;
        Ok(self.marked)
    }

    fn close_segment(&mut self, written: Stamp) -> Result<(), Error> {
        if let Some(writer) = self.writer.take() {
            let (file, cut) = writer.close(written).map_err(Error::Io)?;
            sync(&file).map_err(Error::Io)?;
            self.start = cut;
            self.marked = cut;
        }
        Ok(())
    }
}

/// What a reader of the directory gives next.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Next {
    Record(Record),
    /// A mark matched: every record before `cut` is as it was written.
    Marked {
        cut: Cut,
        written: Stamp,
    },
    /// The tape as it stands gives no more. Asking again gives what is written after.
    End(End),
}

/// Where the tape stops for now, and how its last segment's bytes stand.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum End {
    /// Its writer closed it. A tape with no segment stops so at the cut before any record.
    Closed(Cut),
    /// Its writer is still writing, or stopped without closing.
    Open(Cut),
}

/// The segment a reader is in.
struct Current {
    name: String,
    reader: Box<segment::Reader<File>>,
}

/// The tape of a directory, read from one of its records on, and followed as it grows.
pub struct Reader {
    directory: PathBuf,
    /// Records before this one are passed over.
    from: Seq,
    current: Option<Current>,
    /// The cut the segments read so far reach. None before the first.
    at: Option<Cut>,
    /// The writers that have begun, and the connections that are open, at the reader's place.
    runs: BTreeMap<RunId, Run>,
    connections: BTreeMap<ConnectionId, Opened>,
}

impl Reader {
    /// Read the tape from its first record.
    pub fn open(directory: &Path) -> Result<Reader, Error> {
        Reader::from(directory, Seq(0))
    }

    /// Read the tape from one of its records on. Reading begins at the segment that holds the
    /// record, and takes that segment's header as given for what came before it: every segment
    /// after is checked against the one before, and a check of the whole tape begins at its
    /// first record.
    pub fn from(directory: &Path, from: Seq) -> Result<Reader, Error> {
        Ok(Reader {
            directory: directory.to_owned(),
            from,
            current: None,
            at: None,
            runs: BTreeMap::new(),
            connections: BTreeMap::new(),
        })
    }

    /// The connection of a name, if it is open at the reader's place.
    pub fn connection(&self, name: ConnectionId) -> Option<&Opened> {
        self.connections.get(&name)
    }

    /// The writer of a name, if it has begun before the reader's place.
    pub fn run(&self, name: RunId) -> Option<&Run> {
        self.runs.get(&name)
    }

    /// The segment to read next: the one that holds the first record wanted, or the one that
    /// continues from the cut reached.
    fn following(&self) -> Result<Option<(Seq, PathBuf)>, Error> {
        let found = segments(&self.directory).map_err(Error::Io)?;
        match self.at {
            Some(cut) => Ok(found.into_iter().find(|(first, _)| *first == cut.next)),
            None => match found.iter().rposition(|(first, _)| *first <= self.from) {
                Some(place) => Ok(found.into_iter().nth(place)),
                None => match found.first() {
                    Some((first, _)) => Err(Error::Before { first: *first }),
                    None => Ok(None),
                },
            },
        }
    }

    /// Take a record into the reader's account of who has begun and what is open.
    fn pass(&mut self, record: &Record) -> Result<(), Error> {
        let known = match &record.what {
            What::Began(run) => {
                self.runs.insert(RunId(record.seq), run.clone());
                true
            }
            What::Opened(opened) => {
                self.connections
                    .insert(ConnectionId(record.seq), opened.clone());
                self.runs.contains_key(&opened.run)
            }
            What::Received { connection, .. } | What::Sent { connection, .. } => {
                self.connections.contains_key(connection)
            }
            What::Ended { connection, .. } => self.connections.remove(connection).is_some(),
            What::Stated { run, .. } => self.runs.contains_key(run),
        };
        if known {
            Ok(())
        } else {
            Err(Error::Dangling { seq: record.seq })
        }
    }

    /// The next record or matched mark, or where the tape stops for now.
    pub fn next_item(&mut self) -> Result<Next, Error> {
        loop {
            let Some(current) = &mut self.current else {
                let Some((first, path)) = self.following()? else {
                    return Ok(Next::End(End::Closed(match self.at {
                        Some(cut) => cut,
                        None => Cut::empty(),
                    })));
                };
                let name = name_of(first);
                let file = File::open(&path).map_err(Error::Io)?;
                let opening = segment::read(file).map_err(|error| Error::Segment {
                    name: name.clone(),
                    error,
                })?;
                let reader = match opening {
                    // Its writer has created the file and written nothing whole to it yet.
                    Opening::Unwritten => {
                        return Ok(Next::End(End::Open(match self.at {
                            Some(cut) => cut,
                            None => Cut::empty(),
                        })))
                    }
                    Opening::Segment(reader) => reader,
                };
                let header = reader.header();
                if header.start.next != first {
                    return Err(Error::Named { name });
                }
                if self.at.is_some_and(|cut| cut != header.start) {
                    return Err(Error::Chain { name });
                }
                // What a segment restates is what is live at its start: a writer that stopped
                // took its connections with it.
                self.runs = header.runs.iter().cloned().collect();
                self.connections = header.connections.iter().cloned().collect();
                self.current = Some(Current { name, reader });
                continue;
            };
            let next = current.reader.next_item().map_err(|error| Error::Segment {
                name: current.name.clone(),
                error,
            })?;
            match next {
                segment::Next::Record(record) => {
                    self.pass(&record)?;
                    if record.seq >= self.from {
                        return Ok(Next::Record(record));
                    }
                }
                segment::Next::Marked { cut, written } => {
                    if cut.next > self.from {
                        return Ok(Next::Marked { cut, written });
                    }
                }
                segment::Next::End(segment::End::Closed(cut)) => {
                    self.at = Some(cut);
                    self.current = None;
                }
                segment::Next::End(segment::End::Open(cut)) => {
                    // If another segment continues from this one's last mark, its writer
                    // stopped there. Otherwise it may yet write more.
                    let continued = segments(&self.directory)
                        .map_err(Error::Io)?
                        .into_iter()
                        .any(|(first, _)| {
                            first == cut.next && cut.next != current.reader.header().start.next
                        });
                    if !continued {
                        return Ok(Next::End(End::Open(cut)));
                    }
                    self.at = Some(cut);
                    self.current = None;
                }
            }
        }
    }
}
