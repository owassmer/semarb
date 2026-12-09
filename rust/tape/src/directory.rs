//! The tape as a directory of segments.
//!
//! A segment's file is named for the number of its first record, in twenty decimal digits, with
//! the extension `tape`. In name order the files are the tape in order. Each segment's header
//! holds the cut it continues from, and restates the writers live and the streams open there,
//! so a reader checks that each file continues from where the one before it stopped and
//! restates what the records before it make.
//!
//! One process appends at a time. It holds an exclusive lock on the file `lock` in the
//! directory for as long as it lives.
//!
//! The tape is lawful: the appender refuses a record that names a writer that is not live or a
//! stream that is not open, and a reader that meets one says so.
//!
//! No segment is rewritten. A writer that stops without closing leaves a segment whose bytes
//! run out after its last mark. The next writer continues, in a new segment, from that mark,
//! and what follows the mark in the old file is never read. The one file a writer removes is a
//! last segment that gives a reader no record (its writer stopped before a mark covered one):
//! its name is the name the next segment takes. A last segment that is faulty is another
//! matter. Its marks before the fault may have been followed by others, whose records were
//! with the drive, so no writer continues from it: opening the tape to append says what the
//! fault is.
//!
//! A reader gives the tape from any record on, and goes on giving as the tape grows: where it
//! says the tape gives no more, asking again gives what has been written since. It gives only
//! records a mark has covered. A cut of the tape for a decision is a record's number, and its
//! digest names every record before it.

use std::fmt;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io;
use std::path::{Path, PathBuf};

use crate::record::{Cut, Live, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What};
use crate::segment::{self, First, Header, Opening, Refusal, WriteError};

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
    /// A segment restates other writers or streams than the records before it make.
    Restated {
        name: String,
    },
    /// The tape stops before a record, and a later segment does not continue from there.
    Gap {
        at: Seq,
    },
    /// The tape does not hold the record a reader was asked to begin from: its first segment
    /// begins later.
    Before {
        first: Seq,
    },
    /// A record names a writer that is not live, or a stream that is not open.
    Unlawful {
        seq: Seq,
    },
    /// The record that would stand at `seq` is one a segment has no place for.
    Refused {
        seq: Seq,
        why: Refusal,
    },
    /// The reader came to a fault before this call, and reads no further.
    AfterFault,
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
            Error::Restated { name } => write!(
                f,
                "{name}: restates other writers or streams than the records before it make"
            ),
            Error::Gap { at } => write!(
                f,
                "the tape stops before record {} and a later segment does not continue from there",
                at.0
            ),
            Error::Before { first } => {
                write!(f, "the tape's first segment begins at record {}", first.0)
            }
            Error::Unlawful { seq } => write!(
                f,
                "record {} names a writer that is not live or a stream that is not open",
                seq.0
            ),
            Error::Refused { seq, why } => {
                write!(f, "record {}: {}", seq.0, WriteError::Refused(*why))
            }
            Error::AfterFault => write!(f, "the reader came to a fault and reads no further"),
        }
    }
}

impl std::error::Error for Error {}

fn name_of(first: Seq) -> String {
    format!("{:020}.tape", first.0)
}

/// The segments of a tape's directory, by the number each is named for. A file not named as a
/// segment is named is not one.
pub fn segments(directory: &Path) -> io::Result<Vec<(Seq, PathBuf)>> {
    let mut found = Vec::new();
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        // A segment's name is twenty digits, a period, and `tape`: it is cut at its period, and
        // each part is compared whole.
        let name = entry.file_name();
        let Some((digits, extension)) = name.to_str().and_then(|name| name.split_once('.')) else {
            continue;
        };
        if extension != "tape"
            || digits.len() != 20
            || !digits.bytes().all(|byte| byte.is_ascii_digit())
        {
            continue;
        }
        // Twenty digits that are over 2^64 - 1 number no record.
        if let Ok(number) = digits.parse() {
            found.push((Seq(number), entry.path()));
        }
    }
    found.sort();
    Ok(found)
}

/// How far a sync gives what was appended to the drive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Grade {
    /// The plain `fsync`: what it gave survives the death of the process. On macOS the drive may
    /// keep it in its own cache and write it late or out of order, so a crash of the operating
    /// system or a loss of power can lose it (fsync(2)).
    Process,
    /// The drive's own cache emptied as well, so a crash of the host or a loss of power cannot
    /// lose it either: `F_FULLFSYNC` on macOS (fcntl(2)), which takes milliseconds and waits
    /// behind every other process's unwritten data; `fsync` elsewhere, which on Linux asks the
    /// device to flush its volatile cache on the file systems the tape is kept on (ext4, xfs).
    Drive,
}

/// Give a file's bytes to the drive. This is the plain `fsync`: what it gave survives the death of
/// the process (`Grade::Process`).
fn sync(file: &File) -> io::Result<()> {
    rustix::fs::fsync(file).map_err(io::Error::from)
}

/// Give a file's bytes to the drive and empty the drive's cache of them (`Grade::Drive`). The
/// flush is the device's, so it carries every write given to the drive before it: the segment's
/// place in its directory, synced when the segment was made, with it.
#[cfg(target_vendor = "apple")]
fn sync_drive(file: &File) -> io::Result<()> {
    rustix::fs::fcntl_fullfsync(file).map_err(io::Error::from)
}

/// Give a file's bytes to the drive and empty the drive's cache of them (`Grade::Drive`): `fsync`
/// itself, outside macOS.
#[cfg(not(target_vendor = "apple"))]
fn sync_drive(file: &File) -> io::Result<()> {
    rustix::fs::fsync(file).map_err(io::Error::from)
}

/// What a segment's file gives a reader.
struct Through {
    /// The cut it continues from.
    start: Cut,
    /// The number of records its marks cover.
    records: u64,
    /// The cut of its last mark.
    reached: Cut,
    /// What is live there.
    live: Live,
}

/// Read a segment's file through. None when no mark of it has matched: it gives a reader
/// nothing.
fn through(name: &str, path: &Path) -> Result<Option<Through>, Error> {
    let fault = |error| Error::Segment {
        name: name.to_owned(),
        error,
    };
    let file = File::open(path).map_err(Error::Io)?;
    let unmarked = match segment::read(file).map_err(fault)? {
        Opening::Unwritten => return Ok(None),
        Opening::Segment(unmarked) => unmarked,
    };
    let (header, mut reader) = match unmarked.first_mark().map_err(fault)? {
        First::NotYet(_) => return Ok(None),
        First::Marked(header, reader) => (header, reader),
    };
    let mut through = Through {
        start: header.start,
        records: 0,
        reached: header.start,
        live: header.live,
    };
    loop {
        match reader.next_item().map_err(fault)? {
            segment::Next::Record(record) => {
                if !through.live.take(record.seq, &record.what) {
                    return Err(Error::Unlawful { seq: record.seq });
                }
                through.records += 1;
            }
            segment::Next::Marked { cut, .. } => through.reached = cut,
            segment::Next::End(_) => return Ok(Some(through)),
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
    /// The cut the records appended so far make.
    cut: Cut,
    /// The writers live and the streams open after them.
    live: Live,
}

impl Appender {
    /// Take the tape's directory to append to it, at a zstd level, in segments of about a size.
    /// The appender continues from the last record a reader of the directory is given, with
    /// what is live there.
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
        let mut live = Live::default();
        let mut found = segments(directory).map_err(Error::Io)?;
        while let Some((first, path)) = found.pop() {
            let name = name_of(first);
            match through(&name, &path)? {
                Some(through) if through.start.next != first => return Err(Error::Named { name }),
                Some(through) if through.records > 0 => {
                    start = through.reached;
                    live = through.live;
                    break;
                }
                // It gives a reader no record, and the next segment takes its name.
                Some(_) | None => fs::remove_file(&path).map_err(Error::Io)?,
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
            cut: start,
            live,
        })
    }

    /// The record the next append is.
    pub fn next(&self) -> Seq {
        self.cut.next
    }

    /// The cut the records appended so far make.
    pub fn cut(&self) -> Cut {
        self.cut
    }

    /// The cut of the last mark: everything before it is with the drive.
    pub fn marked(&self) -> Cut {
        self.marked
    }

    /// The writers live and the streams open after the records appended so far.
    pub fn live(&self) -> &Live {
        &self.live
    }

    /// What a writer that takes the tape appends first: its own beginning, whose place is its
    /// name, and, of each writer before it that did not say it stopped, that it has.
    pub fn beginning(&self, run: Run) -> Vec<What> {
        let by = RunId(self.cut.next);
        let mut records = vec![What::Began(run)];
        for run in self.live.runs.keys().copied() {
            records.push(What::Stopped { run, by });
        }
        records
    }

    /// Append a record, and say which record of the tape it is. A record that names a writer
    /// that is not live or a stream that is not open is refused, and so is one a segment has no
    /// place for; nothing of either is written.
    pub fn append(&mut self, at: Stamp, what: &What) -> Result<Seq, Error> {
        let seq = self.cut.next;
        if !self.live.admits(what) {
            return Err(Error::Unlawful { seq });
        }
        let refused = |error| match error {
            WriteError::Io(error) => Error::Io(error),
            WriteError::Refused(why) => Error::Refused { seq, why },
        };
        let writer = match &mut self.writer {
            Some(writer) => writer,
            empty => {
                let header = Header {
                    start: self.start,
                    live: self.live.clone(),
                };
                let file = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(self.directory.join(name_of(self.start.next)))
                    .map_err(Error::Io)?;
                let writer = segment::Writer::create(file, &header, self.level).map_err(refused)?;
                // The file's place in the directory is with the drive before any record is.
                sync(&File::open(&self.directory).map_err(Error::Io)?).map_err(Error::Io)?;
                empty.insert(writer)
            }
        };
        let seq = writer.append(at, what).map_err(refused)?;
        self.cut = writer.cut();
        self.live.take(seq, what);
        Ok(seq)
    }

    /// Mark, and give everything appended so far to the drive, at a grade. `written` is the stamp
    /// of this moment. A segment that has reached its size is closed, and the next record begins a
    /// new one.
    pub fn mark(&mut self, written: Stamp, grade: Grade) -> Result<Cut, Error> {
        let Some(writer) = &mut self.writer else {
            // Everything appended is in segments closed and synced as each closed. The drive's
            // cache is emptied through the directory, since the flush is the device's.
            if grade == Grade::Drive {
                let directory = File::open(&self.directory).map_err(Error::Io)?;
                sync_drive(&directory).map_err(Error::Io)?;
            }
            return Ok(self.marked);
        };
        let cut = writer.mark(written).map_err(Error::Io)?;
        match grade {
            Grade::Process => sync(writer.sink()),
            Grade::Drive => sync_drive(writer.sink()),
        }
        .map_err(Error::Io)?;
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

/// A record of the tape, with the stream it is on as that stream was open at the record's place,
/// and the writer whose clocks stamped it, by its name and as it began. Two things make one: a
/// reader, of a record a matched mark covers, and the writer's own feed (`receipt::Feed`), of each
/// record the writer hands over, before any mark covers it. Both read a record's place the one
/// way, so a record fed is delivered exactly as a reader of a tape that holds it delivers it, and
/// whatever holds one holds a record of the tape, in the tape's order.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Delivered {
    pub record: Record,
    /// The stream a frame or an end is on, or the one an opening opens. None for a writer's
    /// beginning, its stop and its statements, which are on no stream.
    pub stream: Option<Opened>,
    /// The name of the writer whose clocks the record's stamp is on: the place of the record that
    /// began it. Of a beginning, the writer that began, so the record's own place; of a stop, the
    /// writer that says so; of anything else, the writer it names or that holds the stream it is
    /// on.
    pub run: RunId,
    /// That writer, as it began.
    pub writer: Run,
}

/// What a reader delivers next.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the caller; a box \
              would add an allocation to every record delivered"
)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Delivery {
    Record(Delivered),
    /// A mark matched: every record before `cut` has been delivered and is as it was written.
    Marked {
        cut: Cut,
        written: Stamp,
    },
    /// The tape as it stands delivers no more. Asking again delivers what is written after.
    End(End),
}

/// The stream a record is on, where `live` is what is live at its place: a frame's or an end's,
/// or the one an opening opens.
fn stream_at(live: &Live, what: &What) -> Option<Opened> {
    match what {
        What::Opened(opened) => Some(opened.clone()),
        What::Received { stream, .. } | What::Sent { stream, .. } | What::Ended { stream, .. } => {
            live.streams.get(stream).cloned()
        }
        What::Began(_) | What::Stopped { .. } | What::Stated { .. } => None,
    }
}

/// The writer whose clocks stamp a record, by its name and as it began, where the record stands
/// at `seq` and `live` is what is live at its place. A beginning names its writer by its own
/// place. None where the record names a writer that is not live or a stream that is not open.
fn writer_at(live: &Live, seq: Seq, what: &What) -> Option<(RunId, Run)> {
    let named = |name: RunId| live.runs.get(&name).map(|run| (name, run.clone()));
    match what {
        What::Began(run) => Some((RunId(seq), run.clone())),
        What::Stopped { by, .. } => named(*by),
        What::Opened(opened) => named(opened.run),
        What::Received { stream, .. } | What::Sent { stream, .. } | What::Ended { stream, .. } => {
            named(live.streams.get(stream)?.run)
        }
        What::Stated { run, .. } => named(*run),
    }
}

/// What a reader takes of a record's place, before it takes the record in: an end takes its
/// stream away, and a stop its writer.
trait AtPlace: Sized {
    /// What is taken of a record where `live` is what is live at its place. None where the record
    /// names a writer that is not live or a stream that is not open.
    fn at(live: &Live, record: &Record) -> Option<Self>;
}

/// A record given alone.
impl AtPlace for () {
    fn at(_live: &Live, _record: &Record) -> Option<()> {
        Some(())
    }
}

/// The stream a record is on, and its writer by name and as it began.
struct Place {
    stream: Option<Opened>,
    run: RunId,
    writer: Run,
}

impl AtPlace for Place {
    fn at(live: &Live, record: &Record) -> Option<Place> {
        let (run, writer) = writer_at(live, record.seq, &record.what)?;
        Some(Place {
            stream: stream_at(live, &record.what),
            run,
            writer,
        })
    }
}

/// A record delivered at its place, where `live` is what is live there. None where the record
/// names a writer that is not live or a stream that is not open.
pub(crate) fn delivered_at(live: &Live, record: Record) -> Option<Delivered> {
    let Place {
        stream,
        run,
        writer,
    } = Place::at(live, &record)?;
    Some(Delivered {
        record,
        stream,
        run,
        writer,
    })
}

/// What reading on comes to: a record, with what was taken of its place; a mark that matched;
/// or where the tape stops for now.
enum Item<A> {
    Record(Record, A),
    Marked { cut: Cut, written: Stamp },
    End(End),
}

/// Where the tape stops for now, and how its last segment's bytes stand.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum End {
    /// Its last writer said it stopped, at this cut, and no segment follows: no writer is live
    /// there. Nothing more is written until another writer takes the tape up, which any may, so
    /// this says where the tape stands and not that it is finished. A tape with no segment stops
    /// so at the cut before any record.
    Closed(Cut),
    /// Its writer is still writing, or stopped without closing. The cut of the last mark the
    /// reader has passed, if it has passed one or the tape has no record before it.
    Open(Option<Cut>),
}

/// The segment a reader is in, and how far.
enum State {
    /// None of its marks has matched yet.
    Unmarked(Box<segment::Unmarked<File>>),
    Marked(Box<segment::Reader<File>>),
}

struct Current {
    name: String,
    first: Seq,
    state: State,
    /// Its bytes ran out while a later segment was there, and it is being asked once more.
    asked_again: bool,
}

/// The tape of a directory, read from one of its records on, and followed as it grows.
pub struct Reader {
    directory: PathBuf,
    /// Records before this one are passed over.
    from: Seq,
    current: Option<Current>,
    /// The cut of the last mark passed. None before the first.
    at: Option<Cut>,
    /// The writers live and the streams open at the reader's place.
    live: Live,
    /// It has come to a fault, and reads no further.
    faulted: bool,
}

impl Reader {
    /// Read the tape from its first record.
    pub fn open(directory: &Path) -> Reader {
        Reader::from(directory, Seq(0))
    }

    /// Read the tape from one of its records on. Reading begins at the segment that holds the
    /// record, and takes what that segment's header restates as given: every segment after is
    /// checked against the records before it, and a check of the whole tape begins at its
    /// first record.
    pub fn from(directory: &Path, from: Seq) -> Reader {
        Reader {
            directory: directory.to_owned(),
            from,
            current: None,
            at: None,
            live: Live::default(),
            faulted: false,
        }
    }

    /// The writers live and the streams open at the reader's place.
    pub fn live(&self) -> &Live {
        &self.live
    }

    /// The stream of a name, if it is open at the reader's place.
    pub fn stream(&self, name: StreamId) -> Option<&Opened> {
        self.live.streams.get(&name)
    }

    /// The writer of a name, if it is live at the reader's place.
    pub fn run(&self, name: RunId) -> Option<&Run> {
        self.live.runs.get(&name)
    }

    /// The segment to read next among those found: the one that holds the first record
    /// wanted, or the one that continues from the cut reached.
    fn following(&self, found: &[(Seq, PathBuf)]) -> Result<Option<(Seq, PathBuf)>, Error> {
        let place = match self.at {
            Some(cut) => found.iter().position(|(first, _)| *first == cut.next),
            None => match found.iter().rposition(|(first, _)| *first <= self.from) {
                Some(place) => Some(place),
                None => match found.first() {
                    Some((first, _)) => return Err(Error::Before { first: *first }),
                    None => None,
                },
            },
        };
        Ok(place.map(|place| found[place].clone()))
    }

    /// Where the tape stands in a segment whose bytes have run out: at the last mark passed,
    /// or, in a tape's first segment before any mark, at the cut before any record.
    fn stands(&self, first: Seq) -> Option<Cut> {
        match self.at {
            Some(cut) => Some(cut),
            None if first == Seq(0) => Some(Cut::empty()),
            None => None,
        }
    }

    /// The bytes of the segment the reader is in have run out. Either another segment
    /// continues from its last mark, and the reader goes on to it (true); or the tape stops
    /// here for now (false); or a later segment is there that the tape does not lead to.
    fn ran_out(&mut self, mut current: Current) -> Result<bool, Error> {
        let found = segments(&self.directory).map_err(Error::Io)?;
        let first = current.first;
        // If another segment continues from this one's last mark, its writer stopped there.
        let continued = self.at.is_some_and(|cut| {
            cut.next != first && found.iter().any(|(later, _)| *later == cut.next)
        });
        if continued {
            return Ok(true);
        }
        if found.iter().any(|(later, _)| *later > first) {
            // A later segment is there and does not continue from the last mark. This one may
            // have been written on and closed since its bytes ran out, so it is asked once more.
            if current.asked_again {
                return Err(Error::Gap {
                    at: match self.at {
                        Some(cut) => cut.next,
                        None => first,
                    },
                });
            }
            current.asked_again = true;
            self.current = Some(current);
            return Ok(true);
        }
        self.current = Some(current);
        Ok(false)
    }

    /// The next record or matched mark, or where the tape stops for now. After a fault every
    /// call says that there was one.
    pub fn next_item(&mut self) -> Result<Next, Error> {
        self.step::<()>().map(|item| match item {
            Item::Record(record, ()) => Next::Record(record),
            Item::Marked { cut, written } => Next::Marked { cut, written },
            Item::End(end) => Next::End(end),
        })
    }

    /// What `next_item` gives, with each record delivered beside the stream it is on as that
    /// stream was open at the record's place, and the writer whose clocks stamped it, by its name
    /// and as it began: what intake takes.
    pub fn next_delivered(&mut self) -> Result<Delivery, Error> {
        self.step::<Place>().map(|item| match item {
            Item::Record(
                record,
                Place {
                    stream,
                    run,
                    writer,
                },
            ) => Delivery::Record(Delivered {
                record,
                stream,
                run,
                writer,
            }),
            Item::Marked { cut, written } => Delivery::Marked { cut, written },
            Item::End(end) => Delivery::End(end),
        })
    }

    /// The next item, with what is taken of a record's place.
    fn step<A: AtPlace>(&mut self) -> Result<Item<A>, Error> {
        if self.faulted {
            return Err(Error::AfterFault);
        }
        let next = self.read_on::<A>();
        self.faulted = next.is_err();
        next
    }

    fn read_on<A: AtPlace>(&mut self) -> Result<Item<A>, Error> {
        loop {
            let Some(mut current) = self.current.take() else {
                let found = segments(&self.directory).map_err(Error::Io)?;
                let Some((first, path)) = self.following(&found)? else {
                    return match self.at {
                        // Nothing continues from the cut reached. A segment beyond it is one
                        // the tape does not lead to.
                        Some(cut) if found.iter().any(|(later, _)| *later > cut.next) => {
                            Err(Error::Gap { at: cut.next })
                        }
                        // A segment its writer closed because it was full ends with that writer
                        // live, and the writer's next record begins the next one: the tape is
                        // closed only where no writer is live.
                        Some(cut) if self.live.runs.is_empty() => Ok(Item::End(End::Closed(cut))),
                        Some(cut) => Ok(Item::End(End::Open(Some(cut)))),
                        None => Ok(Item::End(End::Closed(Cut::empty()))),
                    };
                };
                let name = name_of(first);
                let file = File::open(&path).map_err(Error::Io)?;
                let opening = segment::read(file).map_err(|error| Error::Segment {
                    name: name.clone(),
                    error,
                })?;
                match opening {
                    Opening::Unwritten => {
                        // A segment after it was there when this one was found, so this one
                        // was whole by then.
                        if found.iter().any(|(later, _)| *later > first) {
                            return Err(Error::Gap { at: first });
                        }
                        // Its writer has created the file and written nothing whole to it yet.
                        return Ok(Item::End(End::Open(self.stands(first))));
                    }
                    Opening::Segment(unmarked) => {
                        self.current = Some(Current {
                            name,
                            first,
                            state: State::Unmarked(unmarked),
                            asked_again: false,
                        });
                    }
                }
                continue;
            };
            let fault = |name: &str, error| Error::Segment {
                name: name.to_owned(),
                error,
            };
            match current.state {
                State::Unmarked(unmarked) => {
                    match unmarked
                        .first_mark()
                        .map_err(|error| fault(&current.name, error))?
                    {
                        First::NotYet(unmarked) => {
                            current.state = State::Unmarked(unmarked);
                            let first = current.first;
                            if !self.ran_out(current)? {
                                return Ok(Item::End(End::Open(self.stands(first))));
                            }
                        }
                        First::Marked(header, reader) => {
                            if header.start.next != current.first {
                                return Err(Error::Named { name: current.name });
                            }
                            match self.at {
                                Some(cut) if cut != header.start => {
                                    return Err(Error::Chain { name: current.name })
                                }
                                Some(_) if header.live != self.live => {
                                    return Err(Error::Restated { name: current.name })
                                }
                                Some(_) => {}
                                // Reading begins here, and what the segment restates is taken
                                // as given.
                                None => self.live = header.live,
                            }
                            current.state = State::Marked(reader);
                            current.asked_again = false;
                            self.current = Some(current);
                        }
                    }
                }
                State::Marked(mut reader) => {
                    let next = reader
                        .next_item()
                        .map_err(|error| fault(&current.name, error))?;
                    current.state = State::Marked(reader);
                    match next {
                        segment::Next::Record(record) => {
                            current.asked_again = false;
                            self.current = Some(current);
                            let unlawful = Error::Unlawful { seq: record.seq };
                            if record.seq < self.from {
                                if !self.live.take(record.seq, &record.what) {
                                    return Err(unlawful);
                                }
                                continue;
                            }
                            // What is taken of the record's place is read before the record is
                            // taken in.
                            let Some(at) = A::at(&self.live, &record) else {
                                return Err(unlawful);
                            };
                            if !self.live.take(record.seq, &record.what) {
                                return Err(unlawful);
                            }
                            return Ok(Item::Record(record, at));
                        }
                        segment::Next::Marked { cut, written } => {
                            current.asked_again = false;
                            self.current = Some(current);
                            self.at = Some(cut);
                            if cut.next > self.from {
                                return Ok(Item::Marked { cut, written });
                            }
                        }
                        // The reader goes on to the segment that continues from its cut.
                        segment::Next::End(segment::End::Closed(_)) => {}
                        segment::Next::End(segment::End::Open(_)) => {
                            let first = current.first;
                            if !self.ran_out(current)? {
                                return Ok(Item::End(End::Open(self.stands(first))));
                            }
                        }
                    }
                }
            }
        }
    }
}
