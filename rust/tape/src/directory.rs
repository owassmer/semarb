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
    /// A mark matched: every record before `cut` has been given and is as it was written.
    Marked {
        cut: Cut,
        written: Stamp,
    },
    /// The tape as it stands gives no more.
    End(End),
}

/// Where the tape stops, and how its last segment's bytes stopped.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum End {
    /// Its writer closed it.
    Closed(Cut),
    /// Its writer is still writing, or stopped without closing.
    Open(Cut),
}

/// The tape of a directory, read from its first record.
pub struct Reader {
    /// The segments not yet begun, last first.
    rest: Vec<(Seq, PathBuf)>,
    current: Option<(String, Box<segment::Reader<File>>)>,
    /// The cut the records given so far reach, and how the segment that held them stopped.
    reached: End,
}

impl Reader {
    pub fn open(directory: &Path) -> Result<Reader, Error> {
        let mut rest = segments(directory).map_err(Error::Io)?;
        rest.reverse();
        Ok(Reader {
            rest,
            current: None,
            reached: End::Closed(Cut::empty()),
        })
    }

    /// The next record or matched mark, or where the tape stops.
    pub fn next_item(&mut self) -> Result<Next, Error> {
        loop {
            let Some((name, reader)) = &mut self.current else {
                let Some((first, path)) = self.rest.pop() else {
                    return Ok(Next::End(self.reached));
                };
                let name = name_of(first);
                let file = File::open(&path).map_err(Error::Io)?;
                let opening = segment::read(file).map_err(|error| Error::Segment {
                    name: name.clone(),
                    error,
                })?;
                let reader = match opening {
                    // A file with no whole header: its writer has written nothing yet. Only
                    // the last file of a tape can be one.
                    Opening::Unwritten if self.rest.is_empty() => {
                        return Ok(Next::End(match self.reached {
                            End::Closed(cut) | End::Open(cut) => End::Open(cut),
                        }))
                    }
                    Opening::Unwritten => return Err(Error::Chain { name }),
                    Opening::Segment(reader) => reader,
                };
                if reader.header().start.next != first {
                    return Err(Error::Named { name });
                }
                let before = match self.reached {
                    End::Closed(cut) | End::Open(cut) => cut,
                };
                if reader.header().start != before {
                    return Err(Error::Chain { name });
                }
                self.current = Some((name, reader));
                continue;
            };
            let next = reader.next_item().map_err(|error| Error::Segment {
                name: name.clone(),
                error,
            })?;
            match next {
                segment::Next::Record(record) => return Ok(Next::Record(record)),
                segment::Next::Marked { cut, written } => return Ok(Next::Marked { cut, written }),
                segment::Next::End(end) => {
                    self.reached = match end {
                        segment::End::Closed(cut) => End::Closed(cut),
                        segment::End::Open(cut) => End::Open(cut),
                    };
                    self.current = None;
                }
            }
        }
    }
}
