//! Segments of JSON lines: the format `semarb/live/record_tape.py` writes, read exactly.
//!
//! A segment is one zstd frame of JSON lines, in a file named `records-<nanoseconds>.jsonl.zst`
//! for the wall instant at which its writer began it.
//!
//! - The first line is the header: the format's number (`"record_tape": 1`), the names of a
//!   record's fields, the process that wrote the segment, what its two clocks are, and the keep
//!   rule of each channel that has one.
//! - A record line is `[received_wall_ns, received_monotonic_ns, origin, channel, text]`. `text`
//!   is the frame as a string, or `{"base64": ...}` for a binary frame.
//! - A line `{"available_wall_ns": ..., "available_monotonic_ns": ...}` ends each block the
//!   writer flushed: the records before it were readable from disk by that instant.
//!
//! Every instant is an unsigned integer below 2^64, written without a fraction or an exponent.
//! A key written twice in one object takes its last value. A record of the recorder's own (a
//! connection, a request sent, a keep rule, a count) has the origin [`OWN`].
//!
//! This module gives back what a segment states, in the format's own terms, and nothing else
//! knows the format. A frame's bytes come back as they arrived. The format states no connection
//! and nothing of its writer but its process and its clocks.
//!
//! How a segment's bytes stop is part of what is read.
//!
//! - The frame ended and its checksum matched. The writer closed the segment, and every record
//!   read from it is the record that was written. zstd checks a frame at its end, so until that
//!   end is read a record is what the bytes say.
//! - The bytes ran out inside the frame. Every whole line before that point is read and a part
//!   of a line is left. The writer is still writing, or it stopped without closing, or the file
//!   was cut; which of these is a fact about the writer and not about the bytes.
//! - Anything else is an error with its place: a line that is neither a record nor a marker, a
//!   header of another format, bytes that are not a zstd frame, a checksum that does not match,
//!   bytes after the frame's end. Lines can have been given before the error. An error is never
//!   read as a closed segment: after it, the reader gives that error again and nothing else.

use std::collections::BTreeMap;
use std::fmt;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Chain, Cursor, Read};
use std::path::Path;

use base64::engine::general_purpose::STANDARD;
use base64::Engine as _;
use serde_json::Value;
use sha2::{Digest as _, Sha256};

/// The names a header gives a record's fields, in the order a record line gives them.
pub const FIELDS: [&str; 5] = [
    "received_wall_ns",
    "received_monotonic_ns",
    "origin",
    "channel",
    "text",
];

/// What a header says its wall clock is: Unix nanoseconds on the recorder's host.
pub const WALL_CLOCK: &str = "unix nanoseconds, time.time_ns";

/// What a header says its monotonic clock is. Its instants are comparable within one boot of the
/// recorder's host, and so among the records one process wrote.
pub const MONOTONIC_CLOCK: &str = "nanoseconds of this host's monotonic clock, time.monotonic_ns";

/// The origin under which the recorder writes records of its own.
pub const OWN: &str = "desk";

/// The four bytes a zstd frame begins with.
const ZSTD_MAGIC: [u8; 4] = [0x28, 0xb5, 0x2f, 0xfd];

/// The wall instant a file's name states its segment was begun at. None for a name that is not
/// a segment's: the recorder names a segment `records-<nanoseconds>.jsonl.zst`, the nanoseconds
/// in decimal digits.
pub fn begun(name: &str) -> Option<u64> {
    let digits = name.strip_prefix("records-")?.strip_suffix(".jsonl.zst")?;
    if digits.is_empty() {
        return None;
    }
    let mut instant = 0u64;
    for digit in digits.bytes() {
        if !digit.is_ascii_digit() {
            return None;
        }
        instant = instant
            .checked_mul(10)?
            .checked_add(u64::from(digit - b'0'))?;
    }
    Some(instant)
}

/// What a segment's first line states beyond the format itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Header {
    /// The process that wrote the segment, on its host.
    pub host_pid: u64,
    /// The keep rule of each channel that has one, by `origin/channel`, in the recorder's words.
    /// A channel with no rule here is written whole.
    pub keeps: BTreeMap<String, String>,
}

/// A frame as a line states it: text, or binary as its base64.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Frame {
    Text(String),
    Binary(Vec<u8>),
}

impl Frame {
    /// The frame's bytes. A text frame's are its UTF-8.
    pub fn bytes(&self) -> &[u8] {
        match self {
            Frame::Text(text) => text.as_bytes(),
            Frame::Binary(bytes) => bytes,
        }
    }
}

/// One frame received from one origin over one channel, with its two receipt instants. The
/// recorder's own acts are records of the origin [`OWN`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Record {
    /// On the header's wall clock, at receipt.
    pub received_wall_ns: u64,
    /// On the header's monotonic clock, at receipt.
    pub received_monotonic_ns: u64,
    pub origin: String,
    pub channel: String,
    pub frame: Frame,
}

/// The instant by which the records before this line were readable from disk.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Available {
    pub wall_ns: u64,
    pub monotonic_ns: u64,
}

/// How a segment's bytes stopped.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum End {
    /// The frame ended and its checksum matched: the writer closed the segment.
    Closed,
    /// The bytes ran out inside the frame.
    Open,
}

/// What a segment gives next: a line, or how its bytes stopped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Next {
    Record(Record),
    Available(Available),
    End(End),
}

/// What is wrong with a header.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HeaderFault {
    /// The frame ended before any line.
    Missing,
    NotJson,
    NotAnObject,
    /// `record_tape` is absent or is not 1, the number of this format.
    Format,
    /// `fields` is absent or is not [`FIELDS`].
    Fields,
    /// The named key is absent, or is not what the format writes there.
    Field(&'static str),
    UnknownKey(String),
}

/// What is wrong with a line after the header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    NotJson,
    /// Neither a five-field record nor an availability marker.
    Shape,
    /// The named field has another type or range.
    Field(&'static str),
    /// A binary frame's text is not the base64 of any bytes.
    Base64,
    /// A closed frame ends inside a line.
    Unterminated,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The bytes could not be read, are not a zstd frame, or do not match the frame's checksum.
    Io {
        kind: io::ErrorKind,
        message: String,
    },
    Header(HeaderFault),
    Line {
        number: u64,
        fault: Fault,
    },
    /// Bytes follow the frame's end. A segment is one frame.
    AfterFrame,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io { message, .. } => write!(f, "{message}"),
            Error::Header(fault) => write!(f, "header: {fault:?}"),
            Error::Line { number, fault } => write!(f, "line {number}: {fault:?}"),
            Error::AfterFrame => write!(f, "bytes follow the frame's end"),
        }
    }
}

impl std::error::Error for Error {}

fn io_error(error: &io::Error) -> Error {
    Error::Io {
        kind: error.kind(),
        message: error.to_string(),
    }
}

/// What the first line of a segment's bytes is.
pub enum Opened<R: Read> {
    /// The bytes ran out before a first line ended: the writer has flushed nothing yet.
    Empty,
    /// A header. The lines follow from [`Segment::next_line`].
    Segment(Box<Segment<R>>),
}

/// Read the first line of the segment at a path.
pub fn open(path: &Path) -> Result<Opened<File>, Error> {
    read(File::open(path).map_err(|error| io_error(&error))?)
}

/// Read the first line of a segment's bytes.
pub fn read<R: Read>(mut reader: R) -> Result<Opened<R>, Error> {
    // A file shorter than a frame's first four bytes is the beginning of a segment only if
    // what is there is the beginning of those four.
    let mut first = Vec::with_capacity(4);
    while first.len() < 4 {
        let mut byte = [0u8; 1];
        match reader.read(&mut byte) {
            Ok(0) => break,
            Ok(_) => first.push(byte[0]),
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) => return Err(io_error(&error)),
        }
    }
    if first[..] != ZSTD_MAGIC[..first.len()] && first.len() < 4 {
        return Err(Error::Io {
            kind: io::ErrorKind::InvalidData,
            message: "not a zstd frame".to_owned(),
        });
    }
    let decoder = zstd::stream::read::Decoder::new(Cursor::new(first).chain(reader))
        .map_err(|error| io_error(&error))?
        .single_frame();
    let mut lines = BufReader::with_capacity(1 << 20, decoder);
    let mut buffer = Vec::new();
    match read_line(&mut lines, &mut buffer, 1)? {
        Step::End(End::Open) => Ok(Opened::Empty),
        Step::End(End::Closed) => Err(Error::Header(HeaderFault::Missing)),
        Step::Line => {
            let header = header_of(&buffer).map_err(Error::Header)?;
            Ok(Opened::Segment(Box::new(Segment {
                lines,
                header_line: buffer.clone(),
                buffer,
                header,
                number: 1,
                end: None,
                failed: None,
            })))
        }
    }
}

/// The lines of one frame, decompressed as they are read.
type Lines<R> =
    BufReader<zstd::stream::read::Decoder<'static, BufReader<Chain<Cursor<Vec<u8>>, R>>>>;

/// A segment whose header has been read, giving its lines in order.
pub struct Segment<R: Read> {
    lines: Lines<R>,
    buffer: Vec<u8>,
    header: Header,
    header_line: Vec<u8>,
    /// Lines read so far, the header included.
    number: u64,
    end: Option<End>,
    /// The first error, which every later call gives again.
    failed: Option<Error>,
}

impl<R: Read> Segment<R> {
    pub fn header(&self) -> &Header {
        &self.header
    }

    /// The header's line as it stands in the segment, without its newline.
    pub fn header_line(&self) -> &[u8] {
        &self.header_line
    }

    /// The next line, or how the bytes stopped. Once they have stopped, every call says so
    /// again. After an error every call gives the error.
    pub fn next_line(&mut self) -> Result<Next, Error> {
        if let Some(error) = &self.failed {
            return Err(error.clone());
        }
        if let Some(end) = self.end {
            return Ok(Next::End(end));
        }
        let number = self.number + 1;
        let next = match read_line(&mut self.lines, &mut self.buffer, number) {
            Ok(Step::End(end)) => {
                self.end = Some(end);
                Ok(Next::End(end))
            }
            Ok(Step::Line) => {
                self.number = number;
                parse_line(&self.buffer).map_err(|fault| Error::Line { number, fault })
            }
            Err(error) => Err(error),
        };
        if let Err(error) = &next {
            self.failed = Some(error.clone());
        }
        next
    }
}

enum Step {
    /// A whole line is in the buffer, without its newline.
    Line,
    End(End),
}

fn read_line<R: Read>(
    lines: &mut Lines<R>,
    buffer: &mut Vec<u8>,
    number: u64,
) -> Result<Step, Error> {
    buffer.clear();
    match lines.read_until(b'\n', buffer) {
        Ok(0) => {
            // The frame has ended and its checksum matched. A segment's bytes end there too.
            let after = lines
                .get_mut()
                .get_mut()
                .fill_buf()
                .map_err(|error| io_error(&error))?;
            if after.is_empty() {
                Ok(Step::End(End::Closed))
            } else {
                Err(Error::AfterFrame)
            }
        }
        Ok(_) => {
            if buffer.last() == Some(&b'\n') {
                buffer.pop();
                Ok(Step::Line)
            } else {
                Err(Error::Line {
                    number,
                    fault: Fault::Unterminated,
                })
            }
        }
        // The decoder reports bytes that run out inside a frame as an unexpected end. What it
        // decoded of a line before that is a part of a line, and is left.
        Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => Ok(Step::End(End::Open)),
        Err(error) => Err(io_error(&error)),
    }
}

/// What a header's line states.
pub fn header_of(line: &[u8]) -> Result<Header, HeaderFault> {
    let value: Value = serde_json::from_slice(line).map_err(|_| HeaderFault::NotJson)?;
    let Value::Object(map) = value else {
        return Err(HeaderFault::NotAnObject);
    };
    let mut version = None;
    let mut fields = None;
    let mut host_pid = None;
    let mut wall_clock = None;
    let mut monotonic_clock = None;
    let mut keeps = BTreeMap::new();
    for (key, value) in map {
        match key.as_str() {
            "record_tape" => version = Some(value),
            "fields" => fields = Some(value),
            "host_pid" => host_pid = Some(value),
            "wall_clock" => wall_clock = Some(value),
            "monotonic_clock" => monotonic_clock = Some(value),
            "keeps" => {
                let Value::Object(rules) = value else {
                    return Err(HeaderFault::Field("keeps"));
                };
                for (channel, rule) in rules {
                    let Value::String(rule) = rule else {
                        return Err(HeaderFault::Field("keeps"));
                    };
                    keeps.insert(channel, rule);
                }
            }
            _ => return Err(HeaderFault::UnknownKey(key)),
        }
    }
    if version.as_ref().and_then(Value::as_u64) != Some(1) {
        return Err(HeaderFault::Format);
    }
    let stated: Vec<Value> = FIELDS.iter().map(|name| Value::from(*name)).collect();
    if fields != Some(Value::Array(stated)) {
        return Err(HeaderFault::Fields);
    }
    // The instants of every line are read as these two clocks. A header that describes its
    // clocks otherwise states instants this reader has no reading of.
    if wall_clock != Some(Value::from(WALL_CLOCK)) {
        return Err(HeaderFault::Field("wall_clock"));
    }
    if monotonic_clock != Some(Value::from(MONOTONIC_CLOCK)) {
        return Err(HeaderFault::Field("monotonic_clock"));
    }
    let host_pid = host_pid
        .as_ref()
        .and_then(Value::as_u64)
        .ok_or(HeaderFault::Field("host_pid"))?;
    Ok(Header { host_pid, keeps })
}

fn parse_line(line: &[u8]) -> Result<Next, Fault> {
    let value: Value = serde_json::from_slice(line).map_err(|_| Fault::NotJson)?;
    match value {
        Value::Array(items) => {
            let [wall, monotonic, origin, channel, text]: [Value; 5] =
                items.try_into().map_err(|_| Fault::Shape)?;
            Ok(Next::Record(Record {
                received_wall_ns: wall.as_u64().ok_or(Fault::Field("received_wall_ns"))?,
                received_monotonic_ns: monotonic
                    .as_u64()
                    .ok_or(Fault::Field("received_monotonic_ns"))?,
                origin: string(origin, "origin")?,
                channel: string(channel, "channel")?,
                frame: frame(text)?,
            }))
        }
        Value::Object(map) => {
            if map.len() != 2 {
                return Err(Fault::Shape);
            }
            let (Some(wall), Some(monotonic)) = (
                map.get("available_wall_ns"),
                map.get("available_monotonic_ns"),
            ) else {
                return Err(Fault::Shape);
            };
            Ok(Next::Available(Available {
                wall_ns: wall.as_u64().ok_or(Fault::Field("available_wall_ns"))?,
                monotonic_ns: monotonic
                    .as_u64()
                    .ok_or(Fault::Field("available_monotonic_ns"))?,
            }))
        }
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => Err(Fault::Shape),
    }
}

fn string(value: Value, field: &'static str) -> Result<String, Fault> {
    if let Value::String(text) = value {
        Ok(text)
    } else {
        Err(Fault::Field(field))
    }
}

fn frame(text: Value) -> Result<Frame, Fault> {
    match text {
        Value::String(text) => Ok(Frame::Text(text)),
        Value::Object(map) => {
            if map.len() != 1 {
                return Err(Fault::Field("text"));
            }
            let Some(Value::String(encoded)) = map.get("base64") else {
                return Err(Fault::Field("text"));
            };
            // Standard base64 with padding, as Python's `base64.b64encode` writes it. The engine
            // refuses a text whose unused bits are set, so each byte string has one encoding.
            STANDARD
                .decode(encoded)
                .map(Frame::Binary)
                .map_err(|_| Fault::Base64)
        }
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::Array(_) => {
            Err(Fault::Field("text"))
        }
    }
}

/// The digest by which two readers of one segment are compared: a SHA-256 over everything a
/// reader reads of it. Every number is 8 bytes, little-endian, and every string and frame is
/// its length in bytes as such a number, then its bytes.
///
/// - The header: its process; the number of its keep rules; then each rule in ascending order
///   of its key's bytes, the key and the rule.
/// - Each line after it, in order. A record: the byte `R`, its two instants, its origin, its
///   channel, the byte `T` for a text frame or `B` for a binary one, and the frame. An
///   availability marker: the byte `A` and its two instants.
pub struct SegmentDigest {
    sha256: Sha256,
}

impl SegmentDigest {
    /// The digest of a segment that states this header and, so far, no line after it.
    pub fn of(header: &Header) -> SegmentDigest {
        let mut digest = SegmentDigest {
            sha256: Sha256::new(),
        };
        digest.sha256.update(header.host_pid.to_le_bytes());
        digest.length(header.keeps.len());
        for (key, rule) in &header.keeps {
            digest.bytes(key.as_bytes());
            digest.bytes(rule.as_bytes());
        }
        digest
    }

    fn length(&mut self, length: usize) {
        let length = u64::try_from(length).expect("a length in memory fits 64 bits");
        self.sha256.update(length.to_le_bytes());
    }

    fn bytes(&mut self, bytes: &[u8]) {
        self.length(bytes.len());
        self.sha256.update(bytes);
    }

    pub fn record(&mut self, record: &Record) {
        self.sha256.update(b"R");
        self.sha256.update(record.received_wall_ns.to_le_bytes());
        self.sha256
            .update(record.received_monotonic_ns.to_le_bytes());
        self.bytes(record.origin.as_bytes());
        self.bytes(record.channel.as_bytes());
        self.sha256.update(match record.frame {
            Frame::Text(_) => b"T",
            Frame::Binary(_) => b"B",
        });
        self.bytes(record.frame.bytes());
    }

    pub fn available(&mut self, available: &Available) {
        self.sha256.update(b"A");
        self.sha256.update(available.wall_ns.to_le_bytes());
        self.sha256.update(available.monotonic_ns.to_le_bytes());
    }

    /// The digest in lowercase hexadecimal.
    pub fn hex(self) -> String {
        self.sha256
            .finalize()
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A header as the recorder writes it, less its closing brace.
    const HEADER: &str = r#"{"record_tape": 1, "fields": ["received_wall_ns", "received_monotonic_ns", "origin", "channel", "text"], "host_pid": 7, "wall_clock": "unix nanoseconds, time.time_ns", "monotonic_clock": "nanoseconds of this host's monotonic clock, time.monotonic_ns""#;

    fn header(open: &str, rest: &str) -> Result<Header, HeaderFault> {
        header_of(format!("{open}{rest}}}").as_bytes())
    }

    fn binary(encoded: &str) -> Result<Next, Fault> {
        parse_line(
            format!(r#"[1, 2, "kalshi", "ws/v2:trade", {{"base64": "{encoded}"}}]"#).as_bytes(),
        )
    }

    fn record(frame: Frame) -> Next {
        Next::Record(Record {
            received_wall_ns: 1,
            received_monotonic_ns: 2,
            origin: "kalshi".into(),
            channel: "ws/v2:trade".into(),
            frame,
        })
    }

    #[test]
    fn a_binary_frame_is_the_bytes_of_its_base64() {
        // The vectors of RFC 4648, section 10.
        let vectors: [(&str, &[u8]); 7] = [
            ("", b""),
            ("Zg==", b"f"),
            ("Zm8=", b"fo"),
            ("Zm9v", b"foo"),
            ("Zm9vYg==", b"foob"),
            ("Zm9vYmE=", b"fooba"),
            ("Zm9vYmFy", b"foobar"),
        ];
        for (encoded, bytes) in vectors {
            assert_eq!(
                binary(encoded),
                Ok(record(Frame::Binary(bytes.to_vec()))),
                "{encoded}"
            );
        }
        // What the encoder never writes: a length that is not a multiple of four, padding inside,
        // unused bits set, another alphabet, padding alone.
        for encoded in ["Zg=", "Zg==Zg==", "Zh==", "Zm9=", "Zm9-", "===="] {
            assert_eq!(binary(encoded), Err(Fault::Base64), "{encoded}");
        }
    }

    #[test]
    fn a_line_is_a_record_or_a_marker_and_nothing_else() {
        assert_eq!(
            parse_line(br#"[1, 2, "kalshi", "ws/v2:trade", "{}"]"#),
            Ok(record(Frame::Text("{}".into())))
        );
        assert_eq!(
            parse_line("[1,2,\"kalshi\",\"ws/v2:trade\",\"caf\u{e9} \\u00e9 \\n\"]".as_bytes()),
            Ok(record(Frame::Text("caf\u{e9} \u{e9} \n".into())))
        );
        assert_eq!(
            parse_line(br#"{"available_wall_ns": 5, "available_monotonic_ns": 6}"#),
            Ok(Next::Available(Available {
                wall_ns: 5,
                monotonic_ns: 6
            }))
        );
        assert_eq!(
            parse_line(br#"[1, 2, "kalshi", "ws/v2:trade"]"#),
            Err(Fault::Shape)
        );
        assert_eq!(
            parse_line(br#"{"available_wall_ns": 5, "available_monotonic_ns": 6, "more": 1}"#),
            Err(Fault::Shape)
        );
        assert_eq!(
            parse_line(br#"{"available_wall_ns": 5, "other": 6}"#),
            Err(Fault::Shape)
        );
        assert_eq!(parse_line(b"7"), Err(Fault::Shape));
        assert_eq!(
            parse_line(br#"[-1, 2, "kalshi", "ws/v2:trade", "{}"]"#),
            Err(Fault::Field("received_wall_ns"))
        );
        assert_eq!(
            parse_line(br#"[1, 2.5, "kalshi", "ws/v2:trade", "{}"]"#),
            Err(Fault::Field("received_monotonic_ns"))
        );
        assert_eq!(
            parse_line(br#"[1, 2, 3, "ws/v2:trade", "{}"]"#),
            Err(Fault::Field("origin"))
        );
        assert_eq!(
            parse_line(br#"[1, 2, "kalshi", "ws/v2:trade", 7]"#),
            Err(Fault::Field("text"))
        );
        assert_eq!(
            parse_line(br#"[1, 2, "kalshi", "ws/v2:trade", {"base64": "Zg==", "more": 1}]"#),
            Err(Fault::Field("text"))
        );
        assert_eq!(parse_line(b"[1, 2"), Err(Fault::NotJson));
    }

    #[test]
    fn a_header_states_its_format_its_fields_its_clocks_and_nothing_unknown() {
        assert_eq!(
            header(HEADER, ""),
            Ok(Header {
                host_pid: 7,
                keeps: BTreeMap::new(),
            })
        );
        assert_eq!(
            header(
                HEADER,
                r#", "keeps": {"polymarket-us/ws/private:rfq": "one in 20"}"#
            ),
            Ok(Header {
                host_pid: 7,
                keeps: BTreeMap::from([(
                    "polymarket-us/ws/private:rfq".to_owned(),
                    "one in 20".to_owned()
                )]),
            })
        );
        assert_eq!(
            header(
                &HEADER.replace(r#""record_tape": 1"#, r#""record_tape": 2"#),
                ""
            ),
            Err(HeaderFault::Format)
        );
        assert_eq!(
            header(&HEADER.replace(r#""received_wall_ns", "#, ""), ""),
            Err(HeaderFault::Fields)
        );
        assert_eq!(
            header(&HEADER.replace("time.time_ns", "time.time"), ""),
            Err(HeaderFault::Field("wall_clock"))
        );
        assert_eq!(
            header(&HEADER.replace("this host's", "a host's"), ""),
            Err(HeaderFault::Field("monotonic_clock"))
        );
        assert_eq!(
            header(
                &HEADER.replace(r#""host_pid": 7"#, r#""host_pid": "7""#),
                ""
            ),
            Err(HeaderFault::Field("host_pid"))
        );
        assert_eq!(
            header(HEADER, r#", "keeps": {"a/b": 20}"#),
            Err(HeaderFault::Field("keeps"))
        );
        assert_eq!(
            header(HEADER, r#", "host": "x""#),
            Err(HeaderFault::UnknownKey("host".into()))
        );
        assert_eq!(header_of(b"[]"), Err(HeaderFault::NotAnObject));
        assert_eq!(header_of(b"{"), Err(HeaderFault::NotJson));
    }

    #[test]
    fn the_digest_tells_apart_what_the_lines_tell_apart() {
        let header = |keeps: &[(&str, &str)]| Header {
            host_pid: 7,
            keeps: keeps
                .iter()
                .map(|(key, rule)| ((*key).to_owned(), (*rule).to_owned()))
                .collect(),
        };
        let of = |header: &Header, records: &[(&str, &str, Frame)], marker: Option<u64>| {
            let mut digest = SegmentDigest::of(header);
            for (origin, channel, frame) in records {
                digest.record(&Record {
                    received_wall_ns: 1,
                    received_monotonic_ns: 2,
                    origin: (*origin).to_owned(),
                    channel: (*channel).to_owned(),
                    frame: frame.clone(),
                });
            }
            if let Some(at) = marker {
                digest.available(&Available {
                    wall_ns: at,
                    monotonic_ns: at,
                });
            }
            digest.hex()
        };
        let text = Frame::Text("abc".to_owned());
        let plain = header(&[]);
        let base = of(&plain, &[("a", "b", text.clone())], None);
        // A text frame and a binary frame of the same bytes.
        let binary = Frame::Binary(b"abc".to_vec());
        assert_ne!(of(&plain, &[("a", "b", binary)], None), base);
        // The same characters divided otherwise between origin and channel.
        assert_ne!(
            of(&plain, &[("a\nb", "c", text.clone())], None),
            of(&plain, &[("a", "b\nc", text.clone())], None)
        );
        assert_ne!(of(&plain, &[("ab", "", text.clone())], None), base);
        // A keep rule, a marker, and a marker at another instant.
        let kept = header(&[("a/b", "one in 20")]);
        assert_ne!(of(&kept, &[("a", "b", text.clone())], None), base);
        let marked = of(&plain, &[("a", "b", text.clone())], Some(5));
        assert_ne!(marked, base);
        assert_ne!(of(&plain, &[("a", "b", text.clone())], Some(6)), marked);
        // The header, then `R`, two instants, two strings, `T` and the frame.
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&7u64.to_le_bytes());
        bytes.extend_from_slice(&0u64.to_le_bytes());
        bytes.push(b'R');
        bytes.extend_from_slice(&1u64.to_le_bytes());
        bytes.extend_from_slice(&2u64.to_le_bytes());
        for field in [&b"a"[..], b"b"] {
            bytes.extend_from_slice(&1u64.to_le_bytes());
            bytes.extend_from_slice(field);
        }
        bytes.push(b'T');
        bytes.extend_from_slice(&3u64.to_le_bytes());
        bytes.extend_from_slice(b"abc");
        let expected: String = Sha256::digest(&bytes)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        assert_eq!(base, expected);
    }

    #[test]
    fn a_segment_s_name_states_when_it_was_begun() {
        assert_eq!(
            begun("records-1796545630513333000.jsonl.zst"),
            Some(1_796_545_630_513_333_000)
        );
        assert_eq!(begun("records-0.jsonl.zst"), Some(0));
        for other in [
            "records-.jsonl.zst",
            "records-12a.jsonl.zst",
            "records-18446744073709551616.jsonl.zst",
            "records-12.jsonl",
            "notes-12.jsonl.zst",
            "records--12.jsonl.zst",
        ] {
            assert_eq!(begun(other), None, "{other}");
        }
    }

    #[test]
    fn a_key_written_twice_takes_its_last_value() {
        assert_eq!(
            parse_line(
                br#"{"available_wall_ns": 1, "available_wall_ns": 5, "available_monotonic_ns": 6}"#
            ),
            Ok(Next::Available(Available {
                wall_ns: 5,
                monotonic_ns: 6
            }))
        );
        // An instant is an unsigned integer written as one.
        for instant in ["-0", "1.0", "1e3", "18446744073709551616"] {
            assert_eq!(
                parse_line(format!(r#"[{instant}, 2, "a", "b", ""]"#).as_bytes()),
                Err(Fault::Field("received_wall_ns")),
                "{instant}"
            );
        }
        assert!(parse_line(br#"[18446744073709551615, 2, "a", "b", ""]"#).is_ok());
        assert_eq!(
            parse_line(br#"[1, 2, "\ud800", "b", ""]"#),
            Err(Fault::NotJson)
        );
    }
}
