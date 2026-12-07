//! A segment: one file of the tape, holding consecutive records.
//!
//! # Layout
//!
//! All integers are little-endian. A *varint* is an unsigned LEB128 of at most ten bytes, in its
//! shortest form. A *string* and a *byte string* are a varint length and that many bytes; a
//! string's bytes are UTF-8. A *digest* is 32 bytes.
//!
//! ```text
//! segment  := magic layout header-length header frame
//! magic    := "semtape\n"                       8 bytes
//! layout   := 1                                 u32
//! header-length := the length of header         u32
//! header   := next digest runs connections
//!   next, digest   the cut the segment continues from: a varint and a digest
//!   runs           a varint count, then for each its name (a varint) and the run
//!   connections    a varint count, then for each its name (a varint) and the connection
//! frame    := one zstd frame whose content is items
//! item     := varint length, then that many bytes: a tag byte and the tag's fields
//! ```
//!
//! An item with tag 0 is a mark; the other tags are records. A record's number is the header's
//! `next` plus the number of records before it in the segment. A run's name is the number of
//! its `began` record, and a connection's the number of its `opened` record.
//!
//! ```text
//! mark     := 0 next written-wall written-monotonic digest     three varints and a digest
//! record   := tag wall monotonic fields
//!   wall               a varint: the zigzag of the record's wall instant less that of the
//!                      record before it in the segment (less 0 for the first), modulo 2^64
//!   monotonic          a varint: the zigzag of the same step on the monotonic clock less the
//!                      step on the wall clock, modulo 2^64. The two clocks step together, so
//!                      this is small
//!   1 began      run
//!   2 opened     connection
//!   3 received   connection's name (varint), frame
//!   4 sent       connection's name (varint), frame
//!   5 ended      connection's name (varint), then 0 (the desk), 1 (the origin), or 2 and a string
//!   6 stated     run's name (varint), channel (string), then its bytes, to the end of the item
//! run        := process (varint), monotonic-clock (string), then 0 host boot (strings)
//!               binary (digest) for a desk binary, or 1 for a writer known from JSON lines
//! connection := run's name (varint), origin channel endpoint (strings)
//! frame      := 0 for text or 1 for binary, then its bytes, to the end of the item (an item
//!               states its own length, so what ends an item states none)
//! ```
//!
//! # The running digest
//!
//! A SHA-256 runs over the segment's uncompressed bytes: first everything before the frame
//! (magic, layout, header length, header), then each item as it stands in the frame, its length
//! included. A mark's digest is that SHA-256 over everything before the mark. The mark's own
//! bytes then enter it like any item's. The header holds the digest of the cut the segment
//! continues from, so a mark's digest commits to the whole tape before it. The cut before any
//! record has the SHA-256 of no bytes.
//!
//! The digest is over uncompressed bytes, so a closed segment can be compressed again harder
//! and every cut in it keeps its digest.
//!
//! # What a reader is given
//!
//! The writer flushes the compressor at every mark, so everything through a mark is readable
//! from the file once the mark is written. A reader gives a record only once a mark after it
//! has matched, so every record it gives is the record that was written, in a segment still
//! being written as in a closed one. A closed segment ends with a mark and then the end of its
//! frame and of its file. Where the bytes run out before that, the segment is open, and what was
//! read past its last mark is left.

use std::collections::VecDeque;
use std::fmt;
use std::io::{self, BufRead, BufReader, Read, Write};

use sha2::{Digest as _, Sha256};

use crate::record::{
    ConnectionId, Cut, Digest, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, What, Why,
};

const MAGIC: [u8; 8] = *b"semtape\n";
const LAYOUT: u32 = 1;

const MARK: u8 = 0;
const BEGAN: u8 = 1;
const OPENED: u8 = 2;
const RECEIVED: u8 = 3;
const SENT: u8 = 4;
const ENDED: u8 = 5;
const STATED: u8 = 6;

/// What a segment states before its records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Header {
    /// The cut the segment continues from. Its first record is `start.next`.
    pub start: Cut,
    /// The writers that began before the segment and hold a connection or state something in it.
    pub runs: Vec<(RunId, Run)>,
    /// The connections open at its start.
    pub connections: Vec<(ConnectionId, Opened)>,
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

/// How a segment's bytes stopped, and the last cut a mark established.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum End {
    /// A mark, then the end of the frame and of the bytes: the writer closed the segment.
    Closed(Cut),
    /// The bytes ran out before that.
    Open(Cut),
}

/// What is wrong with the bytes of a header or of an item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    /// It ends before its fields do.
    Short,
    /// Bytes follow its fields.
    Long,
    /// A varint is longer than ten bytes, overflows 64 bits, or is not in its shortest form.
    Varint,
    /// A length does not fit this machine's memory.
    Length,
    /// A string is not UTF-8.
    Utf8,
    /// A tag byte with no meaning in its place.
    Tag(u8),
    /// A header that continues from no record states another digest than that of no bytes.
    Start,
}

#[derive(Debug)]
pub enum Error {
    /// The bytes could not be read, or the frame is not zstd.
    Io(io::Error),
    /// The bytes do not begin with a segment's magic.
    NotASegment,
    /// A layout this reader does not read.
    Layout(u32),
    Header(Fault),
    /// An item after the cut `after` is not an item.
    Item {
        after: Seq,
        fault: Fault,
    },
    /// The mark after the cut `after` does not match the bytes before it.
    Mark {
        after: Seq,
    },
    /// The frame ended and its last item is not a mark.
    Unmarked,
    /// Bytes follow the frame's end.
    AfterFrame,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(error) => write!(f, "{error}"),
            Error::NotASegment => write!(f, "not a segment of the tape"),
            Error::Layout(layout) => write!(f, "layout {layout}"),
            Error::Header(fault) => write!(f, "header: {fault:?}"),
            Error::Item { after, fault } => {
                write!(f, "an item after record {}: {fault:?}", after.0)
            }
            Error::Mark { after } => write!(f, "the mark after record {} does not match", after.0),
            Error::Unmarked => write!(f, "the frame ends without a mark"),
            Error::AfterFrame => write!(f, "bytes follow the frame's end"),
        }
    }
}

impl std::error::Error for Error {}

// --- encoding -------------------------------------------------------------------------------------

fn put_varint(out: &mut Vec<u8>, mut value: u64) {
    loop {
        let low = value.to_le_bytes()[0] & 0x7f;
        value >>= 7;
        if value == 0 {
            out.push(low);
            return;
        }
        out.push(low | 0x80);
    }
}

fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    let length = u64::try_from(bytes.len()).expect("a length in memory fits 64 bits");
    put_varint(out, length);
    out.extend_from_slice(bytes);
}

/// The zigzag of `to` less `from`, modulo 2^64.
fn put_delta(out: &mut Vec<u8>, from: u64, to: u64) {
    let delta = to.wrapping_sub(from).cast_signed();
    put_varint(out, ((delta << 1) ^ (delta >> 63)).cast_unsigned());
}

fn undo_delta(from: u64, coded: u64) -> u64 {
    let delta = (coded >> 1).cast_signed() ^ -((coded & 1).cast_signed());
    from.wrapping_add(delta.cast_unsigned())
}

fn put_run(out: &mut Vec<u8>, run: &Run) {
    put_varint(out, run.process);
    put_bytes(out, run.monotonic_clock.as_bytes());
    match &run.identity {
        Identity::Desk { host, boot, binary } => {
            out.push(0);
            put_bytes(out, host.as_bytes());
            put_bytes(out, boot.as_bytes());
            out.extend_from_slice(&binary.0);
        }
        Identity::JsonLines => out.push(1),
    }
}

fn put_opened(out: &mut Vec<u8>, opened: &Opened) {
    put_varint(out, opened.run.0 .0);
    put_bytes(out, opened.origin.as_bytes());
    put_bytes(out, opened.channel.as_bytes());
    put_bytes(out, opened.endpoint.as_bytes());
}

fn put_frame(out: &mut Vec<u8>, frame: &Frame) {
    match frame {
        Frame::Text(text) => {
            out.push(0);
            out.extend_from_slice(text.as_bytes());
        }
        Frame::Binary(bytes) => {
            out.push(1);
            out.extend_from_slice(bytes);
        }
    }
}

fn put_record(out: &mut Vec<u8>, last: Stamp, at: Stamp, what: &What) {
    out.push(match what {
        What::Began(_) => BEGAN,
        What::Opened(_) => OPENED,
        What::Received { .. } => RECEIVED,
        What::Sent { .. } => SENT,
        What::Ended { .. } => ENDED,
        What::Stated { .. } => STATED,
    });
    put_delta(out, last.wall_ns, at.wall_ns);
    put_delta(
        out,
        at.wall_ns.wrapping_sub(last.wall_ns),
        at.monotonic_ns.wrapping_sub(last.monotonic_ns),
    );
    match what {
        What::Began(run) => put_run(out, run),
        What::Opened(opened) => put_opened(out, opened),
        What::Received { connection, frame } | What::Sent { connection, frame } => {
            put_varint(out, connection.0 .0);
            put_frame(out, frame);
        }
        What::Ended { connection, why } => {
            put_varint(out, connection.0 .0);
            match why {
                Why::Desk => out.push(0),
                Why::Origin => out.push(1),
                Why::Failed(text) => {
                    out.push(2);
                    put_bytes(out, text.as_bytes());
                }
            }
        }
        What::Stated {
            run,
            channel,
            bytes,
        } => {
            put_varint(out, run.0 .0);
            put_bytes(out, channel.as_bytes());
            out.extend_from_slice(bytes);
        }
    }
}

/// Everything before the frame.
fn header_bytes(header: &Header) -> Vec<u8> {
    let mut body = Vec::new();
    put_varint(&mut body, header.start.next.0);
    body.extend_from_slice(&header.start.digest.0);
    put_varint(
        &mut body,
        u64::try_from(header.runs.len()).expect("a count in memory fits 64 bits"),
    );
    for (name, run) in &header.runs {
        put_varint(&mut body, name.0 .0);
        put_run(&mut body, run);
    }
    put_varint(
        &mut body,
        u64::try_from(header.connections.len()).expect("a count in memory fits 64 bits"),
    );
    for (name, opened) in &header.connections {
        put_varint(&mut body, name.0 .0);
        put_opened(&mut body, opened);
    }
    let length = u32::try_from(body.len()).expect("a header is shorter than 4 GiB");
    let mut out = Vec::with_capacity(16 + body.len());
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&LAYOUT.to_le_bytes());
    out.extend_from_slice(&length.to_le_bytes());
    out.extend_from_slice(&body);
    out
}

fn digest_so_far(sha256: &Sha256) -> Digest {
    let mut bytes = [0u8; 32];
    bytes.copy_from_slice(&sha256.clone().finalize());
    Digest(bytes)
}

// --- decoding -------------------------------------------------------------------------------------

/// A varint as its bytes arrive.
struct Varint {
    value: u64,
    bytes: u32,
}

impl Varint {
    fn new() -> Self {
        Varint { value: 0, bytes: 0 }
    }

    /// Take the next byte. The value, once the byte ends the varint.
    fn push(&mut self, byte: u8) -> Result<Option<u64>, Fault> {
        let low = u64::from(byte & 0x7f);
        if self.bytes == 9 && low > 1 {
            return Err(Fault::Varint);
        }
        self.value |= low << (7 * self.bytes);
        self.bytes += 1;
        if byte & 0x80 != 0 {
            return if self.bytes == 10 {
                Err(Fault::Varint)
            } else {
                Ok(None)
            };
        }
        if byte == 0 && self.bytes > 1 {
            return Err(Fault::Varint);
        }
        Ok(Some(self.value))
    }
}

/// The bytes of a header or of an item, read from the front.
struct In<'a> {
    bytes: &'a [u8],
}

impl<'a> In<'a> {
    fn byte(&mut self) -> Result<u8, Fault> {
        let (first, rest) = self.bytes.split_first().ok_or(Fault::Short)?;
        self.bytes = rest;
        Ok(*first)
    }

    fn varint(&mut self) -> Result<u64, Fault> {
        let mut varint = Varint::new();
        loop {
            if let Some(value) = varint.push(self.byte()?)? {
                return Ok(value);
            }
        }
    }

    fn take(&mut self, length: u64) -> Result<&'a [u8], Fault> {
        let length = usize::try_from(length).map_err(|_| Fault::Length)?;
        if length > self.bytes.len() {
            return Err(Fault::Short);
        }
        let (taken, rest) = self.bytes.split_at(length);
        self.bytes = rest;
        Ok(taken)
    }

    fn byte_string(&mut self) -> Result<Vec<u8>, Fault> {
        let length = self.varint()?;
        Ok(self.take(length)?.to_vec())
    }

    fn string(&mut self) -> Result<String, Fault> {
        String::from_utf8(self.byte_string()?).map_err(|_| Fault::Utf8)
    }

    fn digest(&mut self) -> Result<Digest, Fault> {
        let mut bytes = [0u8; 32];
        bytes.copy_from_slice(self.take(32)?);
        Ok(Digest(bytes))
    }

    fn end(&self) -> Result<(), Fault> {
        if self.bytes.is_empty() {
            Ok(())
        } else {
            Err(Fault::Long)
        }
    }

    fn run_name(&mut self) -> Result<RunId, Fault> {
        Ok(RunId(Seq(self.varint()?)))
    }

    fn connection_name(&mut self) -> Result<ConnectionId, Fault> {
        Ok(ConnectionId(Seq(self.varint()?)))
    }

    fn run(&mut self) -> Result<Run, Fault> {
        let process = self.varint()?;
        let monotonic_clock = self.string()?;
        let identity = match self.byte()? {
            0 => Identity::Desk {
                host: self.string()?,
                boot: self.string()?,
                binary: self.digest()?,
            },
            1 => Identity::JsonLines,
            other => return Err(Fault::Tag(other)),
        };
        Ok(Run {
            process,
            monotonic_clock,
            identity,
        })
    }

    fn opened(&mut self) -> Result<Opened, Fault> {
        Ok(Opened {
            run: self.run_name()?,
            origin: self.string()?,
            channel: self.string()?,
            endpoint: self.string()?,
        })
    }

    /// Everything that is left.
    fn rest(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.bytes).to_vec()
    }

    fn frame(&mut self) -> Result<Frame, Fault> {
        match self.byte()? {
            0 => String::from_utf8(self.rest())
                .map(Frame::Text)
                .map_err(|_| Fault::Utf8),
            1 => Ok(Frame::Binary(self.rest())),
            other => Err(Fault::Tag(other)),
        }
    }

    /// The fields of a record after its tag: its stamp, as a step from `last`, and what it states.
    fn record(&mut self, tag: u8, last: Stamp) -> Result<(Stamp, What), Fault> {
        let wall_ns = undo_delta(last.wall_ns, self.varint()?);
        let monotonic_step = undo_delta(wall_ns.wrapping_sub(last.wall_ns), self.varint()?);
        let at = Stamp {
            wall_ns,
            monotonic_ns: last.monotonic_ns.wrapping_add(monotonic_step),
        };
        let what = match tag {
            BEGAN => What::Began(self.run()?),
            OPENED => What::Opened(self.opened()?),
            RECEIVED => What::Received {
                connection: self.connection_name()?,
                frame: self.frame()?,
            },
            SENT => What::Sent {
                connection: self.connection_name()?,
                frame: self.frame()?,
            },
            ENDED => What::Ended {
                connection: self.connection_name()?,
                why: match self.byte()? {
                    0 => Why::Desk,
                    1 => Why::Origin,
                    2 => Why::Failed(self.string()?),
                    other => return Err(Fault::Tag(other)),
                },
            },
            STATED => What::Stated {
                run: self.run_name()?,
                channel: self.string()?,
                bytes: self.rest(),
            },
            other => return Err(Fault::Tag(other)),
        };
        self.end()?;
        Ok((at, what))
    }

    fn header(&mut self) -> Result<Header, Fault> {
        let start = Cut {
            next: Seq(self.varint()?),
            digest: self.digest()?,
        };
        if start.next == Seq(0) && start != Cut::empty() {
            return Err(Fault::Start);
        }
        let mut runs = Vec::new();
        for _ in 0..self.varint()? {
            runs.push((self.run_name()?, self.run()?));
        }
        let mut connections = Vec::new();
        for _ in 0..self.varint()? {
            connections.push((self.connection_name()?, self.opened()?));
        }
        self.end()?;
        Ok(Header {
            start,
            runs,
            connections,
        })
    }
}

// --- writing --------------------------------------------------------------------------------------

/// A segment being written.
pub struct Writer<W: Write> {
    encoder: zstd::stream::write::Encoder<'static, W>,
    sha256: Sha256,
    /// The record the next append is.
    next: u64,
    /// The stamp of the record before it in the segment.
    last: Stamp,
    item: Vec<u8>,
    head: Vec<u8>,
}

impl<W: Write> Writer<W> {
    /// Begin a segment on a sink: write what comes before the frame, and begin the frame at a
    /// zstd level.
    pub fn create(mut sink: W, header: &Header, level: i32) -> io::Result<Self> {
        let before = header_bytes(header);
        sink.write_all(&before)?;
        let mut encoder = zstd::stream::write::Encoder::new(sink, level)?;
        // A 32 MiB window with long-distance matching: frames of one channel repeat one another
        // across many megabytes. No zstd checksum: the marks check the content.
        encoder.window_log(25)?;
        encoder.long_distance_matching(true)?;
        encoder.include_checksum(false)?;
        let mut sha256 = Sha256::new();
        sha256.update(&before);
        Ok(Writer {
            encoder,
            sha256,
            next: header.start.next.0,
            last: Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            item: Vec::new(),
            head: Vec::new(),
        })
    }

    /// Append a record, and say which record of the tape it is.
    pub fn append(&mut self, at: Stamp, what: &What) -> io::Result<Seq> {
        self.item.clear();
        put_record(&mut self.item, self.last, at, what);
        self.write_item()?;
        let seq = Seq(self.next);
        self.next += 1;
        self.last = at;
        Ok(seq)
    }

    /// Write a mark and flush: every record appended so far is then readable from the sink, and
    /// a reader gives them. `written` is the writer's stamp of this moment.
    pub fn mark(&mut self, written: Stamp) -> io::Result<Cut> {
        let cut = Cut {
            next: Seq(self.next),
            digest: digest_so_far(&self.sha256),
        };
        self.item.clear();
        self.item.push(MARK);
        put_varint(&mut self.item, cut.next.0);
        put_varint(&mut self.item, written.wall_ns);
        put_varint(&mut self.item, written.monotonic_ns);
        self.item.extend_from_slice(&cut.digest.0);
        self.write_item()?;
        self.encoder.flush()?;
        Ok(cut)
    }

    /// Close the segment: a last mark, then the end of the frame. The sink and the cut the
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
        self.encoder.write_all(&self.item)?;
        self.sha256.update(&self.head);
        self.sha256.update(&self.item);
        Ok(())
    }
}

// --- reading --------------------------------------------------------------------------------------

/// What the first bytes of a segment's file are.
pub enum Opening<R: Read> {
    /// The bytes run out before the header ends: its writer has written nothing yet.
    Unwritten,
    /// A header. The records follow from [`Reader::next_item`].
    Segment(Box<Reader<R>>),
}

/// Read a segment's header.
pub fn read<R: Read>(mut reader: R) -> Result<Opening<R>, Error> {
    let mut fixed = [0u8; 16];
    if !fill(&mut reader, &mut fixed)? {
        return Ok(Opening::Unwritten);
    }
    let (magic, rest) = fixed.split_at(8);
    let (layout, length) = rest.split_at(4);
    if magic != MAGIC {
        return Err(Error::NotASegment);
    }
    let layout = u32::from_le_bytes(layout.try_into().expect("four bytes"));
    if layout != LAYOUT {
        return Err(Error::Layout(layout));
    }
    let length = u32::from_le_bytes(length.try_into().expect("four bytes"));
    let mut body = Vec::new();
    let read = (&mut reader)
        .take(u64::from(length))
        .read_to_end(&mut body)
        .map_err(Error::Io)?;
    if u64::try_from(read) != Ok(u64::from(length)) {
        return Ok(Opening::Unwritten);
    }
    let header = In { bytes: &body }.header().map_err(Error::Header)?;
    let mut sha256 = Sha256::new();
    sha256.update(fixed);
    sha256.update(&body);
    let decoder = zstd::stream::read::Decoder::new(reader)
        .map_err(Error::Io)?
        .single_frame();
    Ok(Opening::Segment(Box::new(Reader {
        stream: BufReader::with_capacity(1 << 20, decoder),
        verified: header.start,
        header,
        sha256,
        parsed: 0,
        last: Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        },
        pending: Vec::new(),
        ready: VecDeque::new(),
        marked: false,
        end: None,
        item: Vec::new(),
        head: Vec::new(),
    })))
}

/// Fill a buffer. False when the bytes run out first.
fn fill<R: Read>(reader: &mut R, buffer: &mut [u8]) -> Result<bool, Error> {
    match reader.read_exact(buffer) {
        Ok(()) => Ok(true),
        Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => Ok(false),
        Err(error) => Err(Error::Io(error)),
    }
}

/// A segment whose header has been read.
pub struct Reader<R: Read> {
    stream: BufReader<zstd::stream::read::Decoder<'static, BufReader<R>>>,
    header: Header,
    sha256: Sha256,
    /// Records parsed so far in this segment.
    parsed: u64,
    /// The stamp of the last of them.
    last: Stamp,
    /// The cut the last matching mark established.
    verified: Cut,
    /// Records parsed after that cut.
    pending: Vec<Record>,
    /// What marks have established and the caller has not been given.
    ready: VecDeque<Next>,
    /// The last item read was a mark.
    marked: bool,
    end: Option<End>,
    item: Vec<u8>,
    head: Vec<u8>,
}

enum Got {
    /// An item is in `item`, and its length's bytes in `head`.
    Item,
    FrameEnd,
    RanOut,
}

impl<R: Read> Reader<R> {
    pub fn header(&self) -> &Header {
        &self.header
    }

    /// The next record or matched mark, or how the bytes stopped. Once they have stopped, every
    /// call says so again. After an error the segment is read no further.
    pub fn next_item(&mut self) -> Result<Next, Error> {
        loop {
            if let Some(next) = self.ready.pop_front() {
                return Ok(next);
            }
            if let Some(end) = self.end {
                return Ok(Next::End(end));
            }
            self.read_to_mark()?;
        }
    }

    /// Read items until a mark matches or the bytes stop.
    fn read_to_mark(&mut self) -> Result<(), Error> {
        loop {
            match self.read_item()? {
                Got::FrameEnd => {
                    if !self.marked {
                        return Err(Error::Unmarked);
                    }
                    let after = self
                        .stream
                        .get_mut()
                        .get_mut()
                        .fill_buf()
                        .map_err(Error::Io)?;
                    if !after.is_empty() {
                        return Err(Error::AfterFrame);
                    }
                    self.end = Some(End::Closed(self.verified));
                    return Ok(());
                }
                Got::RanOut => {
                    self.pending.clear();
                    self.end = Some(End::Open(self.verified));
                    return Ok(());
                }
                Got::Item => {
                    let item = std::mem::take(&mut self.item);
                    let matched = self.take_item(&item);
                    self.item = item;
                    if matched? {
                        return Ok(());
                    }
                }
            }
        }
    }

    /// Take one item in. True when it is a mark, which then matched.
    fn take_item(&mut self, item: &[u8]) -> Result<bool, Error> {
        let after = self.verified.next;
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
            input.end().map_err(fault)?;
            let cut = Cut { next, digest };
            let read = Cut {
                next: Seq(self.header.start.next.0 + self.parsed),
                digest: digest_so_far(&self.sha256),
            };
            if cut != read {
                return Err(Error::Mark { after });
            }
            self.sha256.update(&self.head);
            self.sha256.update(item);
            self.verified = cut;
            self.ready.extend(self.pending.drain(..).map(Next::Record));
            self.ready.push_back(Next::Marked { cut, written });
            self.marked = true;
            return Ok(true);
        }
        let (at, what) = input.record(tag, self.last).map_err(fault)?;
        self.sha256.update(&self.head);
        self.sha256.update(item);
        self.pending.push(Record {
            seq: Seq(self.header.start.next.0 + self.parsed),
            at,
            what,
        });
        self.parsed += 1;
        self.last = at;
        self.marked = false;
        Ok(false)
    }

    /// Read one item's length and bytes from the frame.
    fn read_item(&mut self) -> Result<Got, Error> {
        let after = self.verified.next;
        self.head.clear();
        self.item.clear();
        let mut varint = Varint::new();
        let length = loop {
            let mut byte = [0u8; 1];
            match self.stream.read(&mut byte) {
                Ok(0) if self.head.is_empty() => return Ok(Got::FrameEnd),
                Ok(0) => {
                    return Err(Error::Item {
                        after,
                        fault: Fault::Short,
                    })
                }
                Ok(_) => {}
                Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => {
                    return Ok(Got::RanOut)
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                Err(error) => return Err(Error::Io(error)),
            }
            self.head.push(byte[0]);
            match varint.push(byte[0]) {
                Ok(Some(length)) => break length,
                Ok(None) => {}
                Err(fault) => return Err(Error::Item { after, fault }),
            }
        };
        match (&mut self.stream).take(length).read_to_end(&mut self.item) {
            Ok(read) if u64::try_from(read) == Ok(length) => Ok(Got::Item),
            Ok(_) => Err(Error::Item {
                after,
                fault: Fault::Short,
            }),
            Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => Ok(Got::RanOut),
            Err(error) => Err(Error::Io(error)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn varint_of(value: u64) -> Vec<u8> {
        let mut out = Vec::new();
        put_varint(&mut out, value);
        out
    }

    #[test]
    fn a_varint_is_read_back_and_has_one_form() {
        for value in [
            0,
            1,
            127,
            128,
            300,
            16_383,
            16_384,
            u64::from(u32::MAX),
            u64::MAX - 1,
            u64::MAX,
        ] {
            let bytes = varint_of(value);
            let mut input = In { bytes: &bytes };
            assert_eq!(input.varint(), Ok(value), "{value}");
            assert_eq!(input.end(), Ok(()));
        }
        assert_eq!(varint_of(u64::MAX).len(), 10);
        // A longer form of 1, an eleventh byte, a tenth byte that overflows, and no end.
        for bytes in [
            &[0x81, 0x00][..],
            &[
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x81, 0x00,
            ],
            &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02],
        ] {
            assert_eq!(In { bytes }.varint(), Err(Fault::Varint), "{bytes:?}");
        }
        assert_eq!(In { bytes: &[0x80] }.varint(), Err(Fault::Short));
    }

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
                put_delta(&mut out, from, to);
                let coded = In { bytes: &out }.varint().expect("a varint");
                assert_eq!(undo_delta(from, coded), to, "{from} to {to}");
            }
        }
        // A step forward of a microsecond takes two bytes.
        let mut out = Vec::new();
        put_delta(&mut out, 5_000, 6_000);
        assert_eq!(out.len(), 2);
    }

    fn header() -> Header {
        Header {
            start: Cut::empty(),
            runs: Vec::new(),
            connections: Vec::new(),
        }
    }

    fn stated() -> What {
        What::Stated {
            run: RunId(Seq(0)),
            channel: "clock".to_owned(),
            bytes: b"reading".to_vec(),
        }
    }

    /// What comes before a frame, then a frame holding the given item bodies.
    fn segment_of(bodies: &[Vec<u8>]) -> Vec<u8> {
        let mut bytes = header_bytes(&header());
        let mut encoder = zstd::stream::write::Encoder::new(Vec::new(), 3).expect("an encoder");
        for body in bodies {
            let mut head = Vec::new();
            put_varint(&mut head, u64::try_from(body.len()).expect("a length"));
            encoder.write_all(&head).expect("written");
            encoder.write_all(body).expect("written");
        }
        bytes.extend_from_slice(&encoder.finish().expect("a frame"));
        bytes
    }

    fn record_body() -> Vec<u8> {
        let mut body = Vec::new();
        let zero = Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        };
        put_record(&mut body, zero, zero, &stated());
        body
    }

    fn end_of(bytes: &[u8]) -> Result<End, Error> {
        let Opening::Segment(mut reader) = read(bytes)? else {
            panic!("a header is there");
        };
        loop {
            if let Next::End(end) = reader.next_item()? {
                return Ok(end);
            }
        }
    }

    #[test]
    fn a_frame_that_ends_without_a_mark_is_a_fault() {
        assert!(matches!(end_of(&segment_of(&[])), Err(Error::Unmarked)));
        assert!(matches!(
            end_of(&segment_of(&[record_body()])),
            Err(Error::Unmarked)
        ));
    }

    #[test]
    fn a_mark_that_does_not_match_is_a_fault_and_gives_no_record() {
        let mut mark = vec![MARK];
        put_varint(&mut mark, 1);
        put_varint(&mut mark, 0);
        put_varint(&mut mark, 0);
        mark.extend_from_slice(&[7u8; 32]);
        let bytes = segment_of(&[record_body(), mark]);
        let Ok(Opening::Segment(mut reader)) = read(&bytes[..]) else {
            panic!("a header is there");
        };
        assert!(matches!(
            reader.next_item(),
            Err(Error::Mark { after: Seq(0) })
        ));
    }

    #[test]
    fn bytes_after_the_frame_are_a_fault() {
        let mut writer = Writer::create(Vec::new(), &header(), 3).expect("a segment");
        let zero = Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        };
        writer.append(zero, &stated()).expect("appended");
        let (mut bytes, cut) = writer.close(zero).expect("closed");
        assert!(matches!(end_of(&bytes), Ok(End::Closed(closed)) if closed == cut));
        bytes.push(0);
        assert!(matches!(end_of(&bytes), Err(Error::AfterFrame)));
    }

    #[test]
    fn what_is_not_a_segment_says_so() {
        assert!(matches!(read(&b"semtape"[..]), Ok(Opening::Unwritten)));
        assert!(matches!(read(&[0u8; 64][..]), Err(Error::NotASegment)));
        let mut bytes = header_bytes(&header());
        bytes[8] = 2;
        assert!(matches!(read(&bytes[..]), Err(Error::Layout(2))));
        // A header that continues from no record with a digest of something.
        let mut body = vec![0u8];
        body.extend_from_slice(&[1u8; 32]);
        body.extend_from_slice(&[0, 0]);
        assert_eq!(In { bytes: &body }.header(), Err(Fault::Start));
    }
}
