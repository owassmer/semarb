//! A segment: one file of the tape, holding consecutive records.
//!
//! # Layout
//!
//! Every number is unsigned. A `u32` and a `u64` are 4 and 8 bytes, little-endian. A *byte* is
//! one byte. A *digest* is 32 bytes. A *varint* is a number below 2^64 as an unsigned LEB128:
//! seven bits to a byte, the least significant first, every byte but the last with its high
//! bit set. It has one form, the shortest: its last byte is 0x00 only when it is its only
//! byte, a tenth byte is 0x01, and there is no eleventh. A *string* is a varint, its length in
//! bytes, then that many bytes of UTF-8.
//!
//! ```text
//! segment  := magic layout header-length header body
//! magic    := the 8 bytes "semtape\n"
//! layout   := u32, the number 2
//! header-length := u32, the length of header in bytes, at most 2^24
//! header   := next digest runs streams, and nothing after them
//!   next       varint: the number of the segment's first record
//!   digest     digest: the digest of the cut before that record (below)
//!   runs       varint n, then n times: a name (varint), then a run
//!   streams    varint n, then n times: a name (varint), then a stream
//! body     := one zstd frame, whose content is items, one after another
//! item     := varint length, from 1 to 2^28, then that many bytes: a tag (byte), then the
//!             tag's fields, which end where the item ends
//! ```
//!
//! An item with tag 0 is a mark. Tags 1 to 7 are records. Any other tag is a fault, and so is
//! any discriminant not listed here.
//!
//! ```text
//! mark     := 0 next written-wall written-monotonic digest seal
//!               three varints, then two digests
//! record   := tag wall monotonic fields
//!               wall and monotonic are varints (below)
//!   1 began    := run
//!   2 stopped  := the name of the run that stopped (varint), then the name of the run that
//!                 says so (varint)
//!   3 opened   := stream
//!   4 received := the stream's name (varint), then frame
//!   5 sent     := the stream's name (varint), then frame
//!   6 ended    := the stream's name (varint), then a byte: 0 (its writer stopped reading), or
//!                 1 (its origin closed it), or 2 followed by a string (its transport failed,
//!                 in the transport's words)
//!   7 stated   := the run's name (varint), the channel (string), then the statement's bytes:
//!                 the rest of the item, which may be none
//! run      := process (varint), monotonic-clock (string), host (string), boot (string),
//!             binary (digest)
//! stream   := the run's name (varint), origin (string), channel (string), transport (string),
//!             endpoint (string)
//! frame    := kind (byte), then the frame's bytes: the rest of the item, which may be none
//! ```
//!
//! # Numbers, names and instants
//!
//! A record's number is the header's `next` plus the number of records before it in the
//! segment. A run's name is the number of its `began` record, and a stream's the number of its
//! `opened` record. What these records mean is in `record`.
//!
//! An instant is a `u64` of nanoseconds. A record's two instants are written as steps. Let
//! `(W, M)` be the wall and monotonic instants of the record before it in the segment, or
//! `(0, 0)` for the segment's first record; a mark is not a record and changes nothing here.
//! With every subtraction modulo 2^64, let `a = wall - W` and `b = (monotonic - M) - a`. The
//! field `wall` is the varint `zigzag(a)` and the field `monotonic` the varint `zigzag(b)`,
//! where `zigzag(x)` is `2x` for `x` below 2^63 and `2(2^64 - x) - 1` otherwise. A reader
//! undoes it: `x = (z >> 1) xor (0 - (z and 1))`, modulo 2^64. The two clocks step together,
//! so `b` is small. A mark's `written-wall` and `written-monotonic` are the instants
//! themselves.
//!
//! # A cut's digest
//!
//! The cut before record `n` is the tape's first `n` records. Its digest `D(n)` is: `D(0)` is
//! 32 zero bytes, and `D(n+1) = SHA-256(D(n) ‖ c)`, where `c` is record `n`'s tag (a byte),
//! its wall instant (a `u64`), its monotonic instant (a `u64`), then its fields exactly as
//! they stand in its item. So a cut's digest is a function of the records before it and of
//! nothing else: not of how they are divided into segments, of where marks fall, or of how a
//! body is compressed.
//!
//! The header's `digest` is `D(next)`; a header whose `next` is 0 holds 32 zero bytes. Its
//! runs and its streams are the writers live and the streams open at the segment's start, each
//! list in ascending order of name, with no name twice and every name below `next`, and every
//! stream's run among the runs.
//!
//! # A mark
//!
//! A mark's `next` is the number of the record after it, and its `digest` is `D(next)`. Its
//! `seal` is `SHA-256(H ‖ m)`, where `H` is the SHA-256 of everything before the body (the
//! magic through the header) and `m` is the mark's own bytes from its tag through its
//! `digest`. A mark may follow another with no record between them. Its two instants are its
//! writer's stamp of the moment it was written.
//!
//! The writer flushes the compressor at every mark, so everything through a mark is in the
//! file once the mark is written.
//!
//! # How a segment stops
//!
//! A closed segment's last item is a mark; then the zstd frame ends, and the file with it.
//! Where the file's bytes run out inside the frame, the segment is open: its writer is still
//! writing, or stopped without closing. Where they run out before the header's end, the
//! segment is unwritten. A frame that ends with no mark, or with a record after its last
//! mark, is a fault, and so are bytes after the frame's end. The body begins with the four
//! bytes a zstd frame begins with (0x28 0xB5 0x2F 0xFD), has no dictionary and a window of at
//! most 2^27 bytes, and may carry zstd's own checksum or not (this writer writes none, since
//! the marks check the content).
//!
//! # What a reader is given
//!
//! A mark matches when its `next`, its `digest` and its `seal` are what the reader computes
//! from the bytes before it. A reader gives nothing until the first mark matches. Then it
//! gives the header, the records before that mark, and the mark; and after each later mark
//! that matches, the records before it and the mark. So every record it gives is the record
//! that was written, the header and each mark's stamp are as they were written, and all this
//! holds of a segment still being written as of a closed one. What it read past the last mark
//! that matched is not given. An item that is malformed is a fault wherever it stands, and so
//! is a mark that does not match. After a fault nothing more is read. An open segment is read
//! on from where its bytes ran out, so a segment being written is followed by asking again.

use std::collections::VecDeque;
use std::fmt;
use std::io::{self, Read, Write};

use sha2::{Digest as _, Sha256};

use crate::compressed::{self, Compressed};
pub use crate::encoding::Fault;
use crate::encoding::{put_varint, In, Length, Varint};
use crate::record::{
    opened_of, put_opened, put_run, run_of, Cut, Digest, Live, Record, RunId, Seq, Stamp, StreamId,
    What,
};

const MAGIC: [u8; 8] = *b"semtape\n";
const LAYOUT: u32 = 2;
const MARK: u8 = 0;

/// The longest a header may be, in bytes.
pub const HEADER_BYTES: u32 = 1 << 24;
/// The longest an item may be, in bytes.
pub const ITEM_BYTES: usize = 1 << 28;

/// The most bytes a record's two instants take in its item: two varints, of ten bytes at most.
const INSTANTS_BYTES: usize = 20;

/// The most bytes a record's item takes in any segment, whatever record is before it: its tag,
/// its two instants written as the longest steps, and its fields. The fields are counted as
/// they are written, and none of their bytes is copied.
pub fn item_bytes(what: &What) -> usize {
    let mut length = Length(1 + INSTANTS_BYTES);
    what.put_fields(&mut length);
    length.0
}

/// Whether a record has a place in every segment, wherever it falls: its item takes at most
/// [`ITEM_BYTES`].
pub fn has_place(what: &What) -> bool {
    item_bytes(what) <= ITEM_BYTES
}

/// What a segment states before its records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Header {
    /// The cut the segment continues from. Its first record is `start.next`.
    pub start: Cut,
    /// The writers live and the streams open at its start.
    pub live: Live,
}

/// What a reader gives next.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Next {
    Record(Record),
    /// A mark matched: every record before `cut` has been given and is as it was written.
    /// `written` is the writer's stamp of the mark, by which those records were in the file.
    Marked {
        cut: Cut,
        written: Stamp,
    },
    End(End),
}

/// How a segment's bytes stopped, and the cut of the last mark that matched.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum End {
    /// A mark, then the end of the frame and of the bytes: the writer closed the segment.
    Closed(Cut),
    /// The bytes ran out before that.
    Open(Cut),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The bytes could not be read.
    Io {
        kind: io::ErrorKind,
        message: String,
    },
    /// The bytes do not begin as a segment does.
    NotASegment,
    /// A layout this reader does not read.
    Layout(u32),
    Header(Fault),
    /// The body does not begin as a zstd frame does.
    NotAFrame,
    /// The body is not a frame zstd decodes, in zstd's words.
    Decode {
        message: String,
    },
    /// An item after record `after` is not an item.
    Item {
        after: Seq,
        fault: Fault,
    },
    /// The mark after record `after` does not match the bytes before it.
    Mark {
        after: Seq,
    },
    /// The frame ended and its last item is not a mark.
    Unmarked,
    /// Bytes follow the frame's end.
    AfterBody,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io { message, .. } => write!(f, "{message}"),
            Error::NotASegment => write!(f, "not a segment of the tape"),
            Error::Layout(layout) => write!(f, "layout {layout}"),
            Error::Header(fault) => write!(f, "header: {fault:?}"),
            Error::NotAFrame => write!(f, "the body does not begin as a zstd frame does"),
            Error::Decode { message } => write!(f, "the body: {message}"),
            Error::Item { after, fault } => {
                write!(f, "an item after record {}: {fault:?}", after.0)
            }
            Error::Mark { after } => write!(f, "the mark after record {} does not match", after.0),
            Error::Unmarked => write!(f, "the body ends without a mark"),
            Error::AfterBody => write!(f, "bytes follow the body's end"),
        }
    }
}

impl std::error::Error for Error {}

impl From<compressed::Fault> for Error {
    fn from(fault: compressed::Fault) -> Self {
        match fault {
            compressed::Fault::Io { kind, message } => Error::Io { kind, message },
            compressed::Fault::NotAFrame => Error::NotAFrame,
            compressed::Fault::Decode { message } => Error::Decode { message },
            compressed::Fault::AfterEnd => Error::AfterBody,
        }
    }
}

/// What a writer does not write, because the format has no place for it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    /// A header over [`HEADER_BYTES`].
    Header,
    /// A record over [`ITEM_BYTES`].
    Item,
    /// A record after the tape's 2^64 - 1.
    Full,
}

/// Why a writer did not write.
#[derive(Debug)]
pub enum WriteError {
    Io(io::Error),
    Refused(Refusal),
}

impl fmt::Display for WriteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WriteError::Io(error) => write!(f, "{error}"),
            WriteError::Refused(Refusal::Header) => write!(f, "a header over 2^24 bytes"),
            WriteError::Refused(Refusal::Item) => write!(f, "a record over 2^28 bytes"),
            WriteError::Refused(Refusal::Full) => write!(f, "the tape holds 2^64 - 1 records"),
        }
    }
}

impl std::error::Error for WriteError {}

impl From<io::Error> for WriteError {
    fn from(error: io::Error) -> Self {
        WriteError::Io(error)
    }
}

// --- the forms of this file's own -----------------------------------------------------------------

/// The zigzag of `to` less `from`, modulo 2^64.
fn put_step(out: &mut Vec<u8>, from: u64, to: u64) {
    let step = to.wrapping_sub(from);
    let coded = if step < 1 << 63 {
        step << 1
    } else {
        (step.wrapping_neg() << 1).wrapping_sub(1)
    };
    put_varint(out, coded);
}

fn undo_step(from: u64, coded: u64) -> u64 {
    let step = (coded >> 1) ^ (coded & 1).wrapping_neg();
    from.wrapping_add(step)
}

/// Everything before the body.
fn before_body(header: &Header) -> Result<Vec<u8>, Refusal> {
    let count = |length: usize| u64::try_from(length).expect("a count in memory fits 64 bits");
    let mut body = Vec::new();
    put_varint(&mut body, header.start.next.0);
    body.extend_from_slice(&header.start.digest.0);
    put_varint(&mut body, count(header.live.runs.len()));
    for (name, run) in &header.live.runs {
        put_varint(&mut body, name.0 .0);
        put_run(&mut body, run);
    }
    put_varint(&mut body, count(header.live.streams.len()));
    for (name, opened) in &header.live.streams {
        put_varint(&mut body, name.0 .0);
        put_opened(&mut body, opened);
    }
    let length = match u32::try_from(body.len()) {
        Ok(length) if length <= HEADER_BYTES => length,
        Ok(_) | Err(_) => return Err(Refusal::Header),
    };
    let mut out = Vec::with_capacity(16 + body.len());
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&LAYOUT.to_le_bytes());
    out.extend_from_slice(&length.to_le_bytes());
    out.extend_from_slice(&body);
    Ok(out)
}

fn header_of(body: &[u8]) -> Result<Header, Fault> {
    let mut input = In { bytes: body };
    let start = Cut {
        next: Seq(input.varint()?),
        digest: input.digest()?,
    };
    if start.next == Seq(0) && start != Cut::empty() {
        return Err(Fault::Start);
    }
    let mut live = Live::default();
    let mut last = None;
    for _ in 0..input.varint()? {
        let name = input.varint()?;
        if last.is_some_and(|last| name <= last) || name >= start.next.0 {
            return Err(Fault::Tables);
        }
        last = Some(name);
        live.runs.insert(RunId(Seq(name)), run_of(&mut input)?);
    }
    let mut last = None;
    for _ in 0..input.varint()? {
        let name = input.varint()?;
        if last.is_some_and(|last| name <= last) || name >= start.next.0 {
            return Err(Fault::Tables);
        }
        last = Some(name);
        let opened = opened_of(&mut input)?;
        if !live.runs.contains_key(&opened.run) {
            return Err(Fault::Tables);
        }
        live.streams.insert(StreamId(Seq(name)), opened);
    }
    input.end()?;
    Ok(Header { start, live })
}

/// A mark's seal: the SHA-256 of the digest of everything before the body, then the mark's
/// bytes from its tag through its digest.
fn seal(before: &Digest, mark: &[u8]) -> Digest {
    let mut sha256 = Sha256::new();
    sha256.update(before.0);
    sha256.update(mark);
    let mut bytes = [0u8; 32];
    bytes.copy_from_slice(&sha256.finalize());
    Digest(bytes)
}

// --- writing --------------------------------------------------------------------------------------

/// A segment being written.
pub struct Writer<W: Write> {
    encoder: zstd::stream::write::Encoder<'static, W>,
    /// The SHA-256 of everything before the body.
    before: Digest,
    /// The cut the records appended so far make.
    cut: Cut,
    /// The stamp of the last of them in this segment.
    last: Stamp,
    fields: Vec<u8>,
    item: Vec<u8>,
    head: Vec<u8>,
}

impl<W: Write> Writer<W> {
    /// Begin a segment on a sink: write what comes before the body, and begin the body at a
    /// zstd level.
    pub fn create(mut sink: W, header: &Header, level: i32) -> Result<Self, WriteError> {
        let before = before_body(header).map_err(WriteError::Refused)?;
        sink.write_all(&before)?;
        let mut encoder = zstd::stream::write::Encoder::new(sink, level)?;
        // A 32 MiB window with long-distance matching: frames of one channel repeat one another
        // across many megabytes. No zstd checksum: the marks check the content.
        encoder.window_log(25)?;
        encoder.long_distance_matching(true)?;
        encoder.include_checksum(false)?;
        Ok(Writer {
            encoder,
            before: Digest::of(&before),
            cut: header.start,
            last: Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            fields: Vec::new(),
            item: Vec::new(),
            head: Vec::new(),
        })
    }

    /// The cut the records appended so far make.
    pub fn cut(&self) -> Cut {
        self.cut
    }

    /// Append a record, and say which record of the tape it is.
    pub fn append(&mut self, at: Stamp, what: &What) -> Result<Seq, WriteError> {
        self.fields.clear();
        what.put_fields(&mut self.fields);
        self.item.clear();
        self.item.push(what.tag());
        put_step(&mut self.item, self.last.wall_ns, at.wall_ns);
        put_step(
            &mut self.item,
            at.wall_ns.wrapping_sub(self.last.wall_ns),
            at.monotonic_ns.wrapping_sub(self.last.monotonic_ns),
        );
        self.item.extend_from_slice(&self.fields);
        if self.item.len() > ITEM_BYTES {
            return Err(WriteError::Refused(Refusal::Item));
        }
        let cut = self
            .cut
            .then(what.tag(), at, &self.fields)
            .ok_or(WriteError::Refused(Refusal::Full))?;
        self.write_item()?;
        let seq = self.cut.next;
        self.cut = cut;
        self.last = at;
        Ok(seq)
    }

    /// Write a mark and flush: every record appended so far is then readable from the sink, and
    /// a reader gives them. `written` is the writer's stamp of this moment.
    pub fn mark(&mut self, written: Stamp) -> io::Result<Cut> {
        self.item.clear();
        self.item.push(MARK);
        put_varint(&mut self.item, self.cut.next.0);
        put_varint(&mut self.item, written.wall_ns);
        put_varint(&mut self.item, written.monotonic_ns);
        self.item.extend_from_slice(&self.cut.digest.0);
        let seal = seal(&self.before, &self.item);
        self.item.extend_from_slice(&seal.0);
        self.write_item()?;
        self.encoder.flush()?;
        Ok(self.cut)
    }

    /// Close the segment: a last mark, then the end of the body. The sink and the cut the
    /// segment ends at, which the next segment continues from.
    pub fn close(mut self, written: Stamp) -> io::Result<(W, Cut)> {
        let cut = self.mark(written)?;
        let mut sink = self.encoder.finish()?;
        sink.flush()?;
        Ok((sink, cut))
    }

    /// The sink, as far as it has been written.
    pub fn sink(&self) -> &W {
        self.encoder.get_ref()
    }

    fn write_item(&mut self) -> io::Result<()> {
        self.head.clear();
        let length = u64::try_from(self.item.len()).expect("a length in memory fits 64 bits");
        put_varint(&mut self.head, length);
        self.encoder.write_all(&self.head)?;
        self.encoder.write_all(&self.item)
    }
}

// --- reading --------------------------------------------------------------------------------------

/// What the first bytes of a segment's file are.
pub enum Opening<R: Read> {
    /// The bytes run out before the header ends: its writer has written nothing whole yet.
    Unwritten,
    /// A header's bytes, which no mark has covered yet.
    Segment(Box<Unmarked<R>>),
}

/// Read as far as a buffer's end. The number of bytes read, which is fewer where they run out.
fn fill<R: Read>(reader: &mut R, buffer: &mut [u8]) -> Result<usize, Error> {
    let mut filled = 0;
    while filled < buffer.len() {
        match reader.read(&mut buffer[filled..]) {
            Ok(0) => break,
            Ok(read) => filled += read,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) => {
                return Err(Error::Io {
                    kind: error.kind(),
                    message: error.to_string(),
                })
            }
        }
    }
    Ok(filled)
}

/// Read the bytes before a segment's body.
pub fn read<R: Read>(mut reader: R) -> Result<Opening<R>, Error> {
    let mut fixed = [0u8; 16];
    let filled = fill(&mut reader, &mut fixed)?;
    // What is there of the magic and of the layout is checked, however little.
    let magic = filled.min(8);
    if fixed[..magic] != MAGIC[..magic] {
        return Err(Error::NotASegment);
    }
    if filled >= 12 {
        let layout = u32::from_le_bytes([fixed[8], fixed[9], fixed[10], fixed[11]]);
        if layout != LAYOUT {
            return Err(Error::Layout(layout));
        }
    }
    if filled < 16 {
        return Ok(Opening::Unwritten);
    }
    let length = u32::from_le_bytes([fixed[12], fixed[13], fixed[14], fixed[15]]);
    if length > HEADER_BYTES {
        return Err(Error::Header(Fault::Length));
    }
    let mut body = vec![0u8; usize::try_from(length).map_err(|_| Error::Header(Fault::Length))?];
    if fill(&mut reader, &mut body)? < body.len() {
        return Ok(Opening::Unwritten);
    }
    let header = header_of(&body).map_err(Error::Header)?;
    let mut sha256 = Sha256::new();
    sha256.update(fixed);
    sha256.update(&body);
    let mut before = [0u8; 32];
    before.copy_from_slice(&sha256.finalize());
    Ok(Opening::Segment(Box::new(Unmarked {
        items: Items {
            compressed: Compressed::new(reader)?,
            before: Digest(before),
            parsed: header.start,
            last: Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            pending: Vec::new(),
            item: Vec::new(),
        },
        header,
    })))
}

/// A body's items as they are read, and the records among them that no mark has covered yet.
struct Items<R: Read> {
    compressed: Compressed<R>,
    /// The SHA-256 of everything before the body.
    before: Digest,
    /// The cut the records parsed so far make.
    parsed: Cut,
    /// The stamp of the last of them.
    last: Stamp,
    /// Records parsed after the last mark.
    pending: Vec<Record>,
    item: Vec<u8>,
}

/// How the body stands where an item was asked for.
enum Got {
    /// A record was parsed, and waits for its mark.
    Record,
    /// A mark, which matched: what was pending is covered.
    Mark { cut: Cut, written: Stamp },
    /// The frame ended, and the bytes with it.
    BodyEnd,
    /// The bytes ran out inside the frame, for now.
    RanOut,
}

impl<R: Read> Items<R> {
    /// Read the next item. A fault is placed after the record `after`.
    fn next(&mut self, after: Seq) -> Result<Got, Error> {
        let fault = |fault| Error::Item { after, fault };
        loop {
            // The item's length, once all of the length's bytes are here.
            let mut length = None;
            let mut varint = Varint::new();
            for (index, byte) in self.compressed.ahead().iter().enumerate() {
                if let Some(value) = varint.push(*byte).map_err(fault)? {
                    length = Some((index + 1, value));
                    break;
                }
            }
            if let Some((head, length)) = length {
                let length = match usize::try_from(length) {
                    Ok(0) => return Err(fault(Fault::Short)),
                    Ok(length) if length <= ITEM_BYTES => length,
                    Ok(_) | Err(_) => return Err(fault(Fault::Length)),
                };
                let ahead = self.compressed.ahead();
                if ahead.len() - head >= length {
                    self.item.clear();
                    self.item.extend_from_slice(&ahead[head..head + length]);
                    self.compressed.take(head + length);
                    let item = std::mem::take(&mut self.item);
                    let taken = self.take(after, &item);
                    self.item = item;
                    return taken;
                }
            }
            if !self.compressed.more()? {
                let part_of_an_item = !self.compressed.ahead().is_empty();
                return match (self.compressed.ended(), part_of_an_item) {
                    (true, false) => Ok(Got::BodyEnd),
                    (true, true) => Err(fault(Fault::Short)),
                    (false, _) => Ok(Got::RanOut),
                };
            }
        }
    }

    /// Take one item in: a record, or a mark, which must match.
    fn take(&mut self, after: Seq, item: &[u8]) -> Result<Got, Error> {
        let fault = |fault| Error::Item { after, fault };
        let mut input = In { bytes: item };
        let tag = input.byte().map_err(fault)?;
        if tag == MARK {
            let next = Seq(input.varint().map_err(fault)?);
            let written = Stamp {
                wall_ns: input.varint().map_err(fault)?,
                monotonic_ns: input.varint().map_err(fault)?,
            };
            let digest = input.digest().map_err(fault)?;
            let sealed = item.len() - input.bytes.len();
            let stated = input.digest().map_err(fault)?;
            input.end().map_err(fault)?;
            let cut = Cut { next, digest };
            if cut != self.parsed || stated != seal(&self.before, &item[..sealed]) {
                return Err(Error::Mark { after });
            }
            return Ok(Got::Mark { cut, written });
        }
        let wall_ns = undo_step(self.last.wall_ns, input.varint().map_err(fault)?);
        let step = undo_step(
            wall_ns.wrapping_sub(self.last.wall_ns),
            input.varint().map_err(fault)?,
        );
        let at = Stamp {
            wall_ns,
            monotonic_ns: self.last.monotonic_ns.wrapping_add(step),
        };
        let fields = input.rest();
        let what = What::of_fields(tag, fields).map_err(fault)?;
        let cut = self
            .parsed
            .then(tag, at, fields)
            .ok_or(fault(Fault::Number))?;
        self.pending.push(Record {
            seq: self.parsed.next,
            at,
            what,
        });
        self.parsed = cut;
        self.last = at;
        Ok(Got::Record)
    }
}

/// A segment none of whose marks has matched yet: nothing of it is given, its header included.
pub struct Unmarked<R: Read> {
    items: Items<R>,
    header: Header,
}

/// What reading a segment to its first mark came to.
pub enum First<R: Read> {
    /// The bytes ran out before a mark. Asking again reads on.
    NotYet(Box<Unmarked<R>>),
    /// The first mark matched: the header as it was written, and a reader that gives the
    /// records before the mark, the mark, and what follows.
    Marked(Header, Box<Reader<R>>),
}

impl<R: Read> Unmarked<R> {
    /// Read to the segment's first mark. A fault ends the reading.
    pub fn first_mark(mut self: Box<Self>) -> Result<First<R>, Error> {
        let after = self.header.start.next;
        loop {
            match self.items.next(after)? {
                Got::Record => {}
                Got::RanOut => return Ok(First::NotYet(self)),
                Got::BodyEnd => return Err(Error::Unmarked),
                Got::Mark { cut, written } => {
                    let Unmarked { mut items, header } = *self;
                    let mut ready: VecDeque<Next> =
                        items.pending.drain(..).map(Next::Record).collect();
                    ready.push_back(Next::Marked { cut, written });
                    let reader = Reader {
                        items,
                        verified: cut,
                        ready,
                        marked: true,
                        closed: false,
                        failed: None,
                    };
                    return Ok(First::Marked(header, Box::new(reader)));
                }
            }
        }
    }
}

/// A segment at least one of whose marks has matched.
pub struct Reader<R: Read> {
    items: Items<R>,
    /// The cut the last matching mark established.
    verified: Cut,
    /// What marks have established and the caller has not been given.
    ready: VecDeque<Next>,
    /// The last item read was a mark.
    marked: bool,
    /// The segment's end has been read: it was closed at `verified`.
    closed: bool,
    /// The first fault, which every later call gives again.
    failed: Option<Error>,
}

impl<R: Read> Reader<R> {
    /// The next thing a mark has covered, or how the bytes stand. A closed segment says so on
    /// every call after. An open one is read on from where its bytes ran out on the next call.
    /// After a fault every call gives the fault.
    pub fn next_item(&mut self) -> Result<Next, Error> {
        loop {
            if let Some(next) = self.ready.pop_front() {
                return Ok(next);
            }
            if let Some(error) = &self.failed {
                return Err(error.clone());
            }
            if self.closed {
                return Ok(Next::End(End::Closed(self.verified)));
            }
            match self.items.next(self.verified.next) {
                Ok(Got::Record) => self.marked = false,
                Ok(Got::Mark { cut, written }) => {
                    self.verified = cut;
                    self.ready
                        .extend(self.items.pending.drain(..).map(Next::Record));
                    self.ready.push_back(Next::Marked { cut, written });
                    self.marked = true;
                }
                // What was read past the last mark waits for the mark that covers it.
                Ok(Got::RanOut) => return Ok(Next::End(End::Open(self.verified))),
                Ok(Got::BodyEnd) if self.marked => self.closed = true,
                Ok(Got::BodyEnd) => return Err(self.fail(Error::Unmarked)),
                Err(error) => return Err(self.fail(error)),
            }
        }
    }

    fn fail(&mut self, error: Error) -> Error {
        self.items.pending.clear();
        self.failed = Some(error.clone());
        error
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::{Opened, Run};

    #[test]
    fn a_step_between_any_two_instants_is_read_back() {
        let instants = [
            0,
            1,
            2,
            1_000_000_007,
            u64::MAX / 2,
            u64::MAX / 2 + 1,
            u64::MAX - 1,
            u64::MAX,
        ];
        for from in instants {
            for to in instants {
                let mut out = Vec::new();
                put_step(&mut out, from, to);
                let coded = In { bytes: &out }.varint().expect("a varint");
                assert_eq!(undo_step(from, coded), to, "{from} to {to}");
            }
        }
        // The zigzag as the layout states it: 0, -1, 1, -2 and the least step.
        for (from, to, coded) in [
            (5, 5, 0),
            (5, 4, 1),
            (5, 6, 2),
            (5, 3, 3),
            (1 << 63, 0, u64::MAX),
        ] {
            let mut out = Vec::new();
            put_step(&mut out, from, to);
            assert_eq!(In { bytes: &out }.varint(), Ok(coded), "{from} to {to}");
        }
        // A step forward of a microsecond takes two bytes.
        let mut out = Vec::new();
        put_step(&mut out, 5_000, 6_000);
        assert_eq!(out.len(), 2);
    }

    fn header() -> Header {
        Header {
            start: Cut::empty(),
            live: Live::default(),
        }
    }

    fn stated() -> What {
        What::Stated {
            run: RunId(Seq(0)),
            channel: "clock".to_owned(),
            bytes: b"reading".to_vec(),
        }
    }

    const ZERO: Stamp = Stamp {
        wall_ns: 0,
        monotonic_ns: 0,
    };

    /// What comes before a body under a header, then a closed body holding the given items.
    fn segment_under(header: &Header, items: &[Vec<u8>]) -> Vec<u8> {
        let mut bytes = before_body(header).expect("a header");
        let mut encoder = zstd::stream::write::Encoder::new(Vec::new(), 3).expect("an encoder");
        for item in items {
            let mut head = Vec::new();
            put_varint(&mut head, u64::try_from(item.len()).expect("a length"));
            encoder.write_all(&head).expect("written");
            encoder.write_all(item).expect("written");
        }
        bytes.extend_from_slice(&encoder.finish().expect("a frame"));
        bytes
    }

    fn segment_of(items: &[Vec<u8>]) -> Vec<u8> {
        segment_under(&header(), items)
    }

    fn record_item() -> Vec<u8> {
        let mut item = vec![stated().tag()];
        put_step(&mut item, 0, 0);
        put_step(&mut item, 0, 0);
        stated().put_fields(&mut item);
        item
    }

    /// A mark as a writer of the first header would write it at a cut.
    fn mark_item(cut: Cut, written: Stamp) -> Vec<u8> {
        let before = Digest::of(&before_body(&header()).expect("a header"));
        let mut item = vec![MARK];
        put_varint(&mut item, cut.next.0);
        put_varint(&mut item, written.wall_ns);
        put_varint(&mut item, written.monotonic_ns);
        item.extend_from_slice(&cut.digest.0);
        let seal = seal(&before, &item);
        item.extend_from_slice(&seal.0);
        item
    }

    /// Everything a segment's bytes give: its header if a mark matched, what its reader gave,
    /// and how it stopped.
    fn all_of(bytes: &[u8]) -> (Option<Header>, Vec<Next>, Result<End, Error>) {
        let Ok(Opening::Segment(unmarked)) = read(bytes) else {
            panic!("the bytes before the body are there");
        };
        let (header, mut reader) = match unmarked.first_mark() {
            Ok(First::Marked(header, reader)) => (header, reader),
            Ok(First::NotYet(_)) => panic!("the bytes run out before a mark"),
            Err(error) => return (None, Vec::new(), Err(error)),
        };
        let mut given = Vec::new();
        loop {
            match reader.next_item() {
                Ok(Next::End(end)) => return (Some(header), given, Ok(end)),
                Ok(next) => given.push(next),
                Err(error) => {
                    // The fault is given again, and nothing after it.
                    assert_eq!(reader.next_item(), Err(error.clone()));
                    return (Some(header), given, Err(error));
                }
            }
        }
    }

    #[test]
    fn a_body_that_ends_without_a_mark_is_a_fault() {
        assert_eq!(all_of(&segment_of(&[])).2, Err(Error::Unmarked));
        assert_eq!(
            all_of(&segment_of(&[record_item()])).2,
            Err(Error::Unmarked)
        );
        // A record after the last mark, then the end of the body.
        let one = Cut::empty().after(ZERO, &stated()).expect("a cut");
        let (_, given, end) = all_of(&segment_of(&[
            record_item(),
            mark_item(one, ZERO),
            record_item(),
        ]));
        assert_eq!(given.len(), 2);
        assert_eq!(end, Err(Error::Unmarked));
    }

    #[test]
    fn a_mark_matches_by_its_number_its_digest_and_its_seal() {
        let one = Cut::empty().after(ZERO, &stated()).expect("a cut");
        let written = Stamp {
            wall_ns: 40,
            monotonic_ns: 7,
        };
        let good = mark_item(one, written);
        let (given_header, given, end) = all_of(&segment_of(&[record_item(), good.clone()]));
        assert_eq!(end, Ok(End::Closed(one)));
        assert_eq!(given_header, Some(header()));
        assert_eq!(given[1], Next::Marked { cut: one, written });
        // Another number, another digest, a stamp changed under its seal, and a seal of
        // another segment's: each gives nothing, the header included.
        let wrong_number = mark_item(
            Cut {
                next: Seq(2),
                digest: one.digest,
            },
            written,
        );
        let wrong_digest = mark_item(
            Cut {
                next: Seq(1),
                digest: Digest([7; 32]),
            },
            written,
        );
        let mut forged_stamp = good.clone();
        assert_eq!(forged_stamp[2], 40);
        forged_stamp[2] = 41;
        let mut wrong_seal = good.clone();
        let last = wrong_seal.len() - 1;
        wrong_seal[last] ^= 1;
        for mark in [wrong_number, wrong_digest, forged_stamp, wrong_seal] {
            let (given_header, given, end) = all_of(&segment_of(&[record_item(), mark]));
            assert!(given_header.is_none() && given.is_empty());
            assert_eq!(end, Err(Error::Mark { after: Seq(0) }));
        }
    }

    #[test]
    fn an_item_has_a_tag_and_a_length_the_format_allows() {
        let fault = |fault| {
            Err(Error::Item {
                after: Seq(0),
                fault,
            })
        };
        assert_eq!(all_of(&segment_of(&[Vec::new()])).2, fault(Fault::Short));
        assert_eq!(
            all_of(&segment_of(&[vec![9, 0, 0]])).2,
            fault(Fault::Tag(9))
        );
        // An item that states a length over 2^28 is refused before any of it is waited for.
        let mut bytes = before_body(&header()).expect("a header");
        let mut content = Vec::new();
        put_varint(&mut content, (1 << 28) + 1);
        content.extend_from_slice(&[1, 2, 3]);
        let mut encoder = zstd::stream::write::Encoder::new(Vec::new(), 3).expect("an encoder");
        encoder.write_all(&content).expect("written");
        encoder.flush().expect("flushed");
        bytes.extend_from_slice(encoder.get_ref());
        assert_eq!(all_of(&bytes).2, fault(Fault::Length));
    }

    /// The most a record's item takes is its tag, its two instants as the longest steps, and
    /// its fields as they are written; a record has a place exactly where that is at most
    /// 2^28 bytes.
    #[test]
    fn a_record_has_a_place_where_its_longest_item_fits() {
        let ended = What::Ended {
            stream: StreamId(Seq(300)),
            why: crate::record::Why::Failed("reset".to_owned()),
        };
        for what in [stated(), ended] {
            let mut fields = Vec::new();
            what.put_fields(&mut fields);
            assert_eq!(item_bytes(&what), 1 + 20 + fields.len());
            assert!(has_place(&what));
        }
        // A frame on a stream whose name takes two bytes: the tag, the steps, the name, the
        // kind, then the frame's bytes, which are counted and never touched.
        let frame_of = |length: usize| What::Received {
            stream: StreamId(Seq(300)),
            frame: crate::record::Frame {
                kind: 4,
                bytes: vec![0; length],
            },
        };
        let most = ITEM_BYTES - (1 + 20 + 2 + 1);
        assert_eq!(item_bytes(&frame_of(most)), ITEM_BYTES);
        assert!(has_place(&frame_of(most)));
        assert!(!has_place(&frame_of(most + 1)));
    }

    #[test]
    fn a_record_past_the_last_number_is_a_fault() {
        let last = Header {
            start: Cut {
                next: Seq(u64::MAX),
                digest: Digest([1; 32]),
            },
            live: Live::default(),
        };
        assert_eq!(
            all_of(&segment_under(&last, &[record_item()])).2,
            Err(Error::Item {
                after: Seq(u64::MAX),
                fault: Fault::Number
            })
        );
    }

    #[test]
    fn a_writer_refuses_what_the_format_has_no_place_for() {
        let last = Header {
            start: Cut {
                next: Seq(u64::MAX),
                digest: Digest([1; 32]),
            },
            live: Live::default(),
        };
        let mut writer = Writer::create(Vec::new(), &last, 3).expect("a segment");
        assert!(matches!(
            writer.append(ZERO, &stated()),
            Err(WriteError::Refused(Refusal::Full))
        ));
        let mut crowded = header();
        crowded.start = Cut {
            next: Seq(1 << 40),
            digest: Digest([1; 32]),
        };
        let clock = "c".repeat(1 << 16);
        for name in 0..300 {
            let run = Run {
                process: name,
                monotonic_clock: clock.clone(),
                host: String::new(),
                boot: String::new(),
                binary: Digest([0; 32]),
            };
            crowded.live.runs.insert(RunId(Seq(name)), run);
        }
        assert!(matches!(
            Writer::create(Vec::new(), &crowded, 3),
            Err(WriteError::Refused(Refusal::Header))
        ));
    }

    #[test]
    fn a_body_is_one_zstd_frame_and_nothing_after_it() {
        let mut writer = Writer::create(Vec::new(), &header(), 3).expect("a segment");
        writer.append(ZERO, &stated()).expect("appended");
        let (mut bytes, cut) = writer.close(ZERO).expect("closed");
        assert_eq!(all_of(&bytes).2, Ok(End::Closed(cut)));
        bytes.push(0);
        assert_eq!(all_of(&bytes).2, Err(Error::AfterBody));
        // A body that does not begin as a frame does is a fault, however little of it is there.
        let before = before_body(&header()).expect("a header");
        for body in [&b"X"[..], b"\x28X", b"\x28\xb5\x2fX", b"not a frame"] {
            let bytes = [&before[..], body].concat();
            let Ok(Opening::Segment(unmarked)) = read(&bytes[..]) else {
                panic!("the bytes before the body are there");
            };
            assert!(matches!(unmarked.first_mark(), Err(Error::NotAFrame)));
        }
        // The beginning of a frame's first bytes is a body with nothing in it yet.
        let bytes = [&before[..], b"\x28\xb5"].concat();
        let Ok(Opening::Segment(unmarked)) = read(&bytes[..]) else {
            panic!("the bytes before the body are there");
        };
        assert!(matches!(unmarked.first_mark(), Ok(First::NotYet(_))));
    }

    #[test]
    fn what_is_not_a_segment_says_so_however_short() {
        let whole = before_body(&header()).expect("a header");
        // Every part of what comes before the body is unwritten, and nothing else is.
        for length in 0..whole.len() {
            assert!(
                matches!(read(&whole[..length]), Ok(Opening::Unwritten)),
                "{length} bytes"
            );
        }
        assert!(matches!(read(&whole[..]), Ok(Opening::Segment(_))));
        // The magic, then the layout this writer writes.
        assert_eq!(whole[..8], *b"semtape\n");
        assert_eq!(whole[8..12], 2u32.to_le_bytes());
        assert!(matches!(read(&b"X"[..]), Err(Error::NotASegment)));
        assert!(matches!(read(&b"semtapeX"[..]), Err(Error::NotASegment)));
        assert!(matches!(read(&[0u8; 64][..]), Err(Error::NotASegment)));
        let mut other = whole.clone();
        other[8] = 3;
        assert!(matches!(read(&other[..12]), Err(Error::Layout(3))));
        // A header longer than the format allows is refused before it is read.
        let mut long = whole.clone();
        long[12..16].copy_from_slice(&(HEADER_BYTES + 1).to_le_bytes());
        assert!(matches!(read(&long[..]), Err(Error::Header(Fault::Length))));
    }

    #[test]
    fn a_header_s_tables_are_in_order_and_before_its_first_record() {
        let run = Run {
            process: 1,
            monotonic_clock: String::new(),
            host: String::new(),
            boot: String::new(),
            binary: Digest([0; 32]),
        };
        let opened = |run: u64| Opened {
            run: RunId(Seq(run)),
            origin: String::new(),
            channel: String::new(),
            transport: String::new(),
            endpoint: String::new(),
        };
        // The bytes of a header that continues from record 10 with the given runs and streams.
        let bytes = |runs: &[u64], streams: &[(u64, u64)]| {
            let mut body = Vec::new();
            put_varint(&mut body, 10);
            body.extend_from_slice(&[3u8; 32]);
            put_varint(&mut body, u64::try_from(runs.len()).expect("a count"));
            for name in runs {
                put_varint(&mut body, *name);
                put_run(&mut body, &run);
            }
            put_varint(&mut body, u64::try_from(streams.len()).expect("a count"));
            for (name, of) in streams {
                put_varint(&mut body, *name);
                put_opened(&mut body, &opened(*of));
            }
            body
        };
        assert!(header_of(&bytes(&[2, 5], &[(3, 2), (6, 5)])).is_ok());
        for (runs, streams) in [
            (&[5, 2][..], &[][..]),
            (&[2, 2][..], &[][..]),
            (&[2, 10][..], &[][..]),
            (&[2][..], &[(6, 2), (3, 2)][..]),
            (&[2][..], &[(3, 2), (3, 2)][..]),
            (&[2][..], &[(11, 2)][..]),
            (&[2][..], &[(3, 4)][..]),
        ] {
            assert_eq!(
                header_of(&bytes(runs, streams)),
                Err(Fault::Tables),
                "{runs:?} {streams:?}"
            );
        }
        // A header that continues from no record with a digest of something.
        let mut body = vec![0u8];
        body.extend_from_slice(&[1u8; 32]);
        body.extend_from_slice(&[0, 0]);
        assert_eq!(header_of(&body), Err(Fault::Start));
        let mut body = bytes(&[], &[]);
        body.push(0);
        assert_eq!(header_of(&body), Err(Fault::Long));
    }
}
