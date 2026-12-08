//! Segments of JSON lines: the format `semarb/live/record_tape.py` writes, read exactly.
//!
//! A segment is one zstd frame of JSON lines, in a file named `records-<nanoseconds>.jsonl.zst`
//! for the wall instant at which its writer began it. The format's name is [`FORMAT`], after
//! the key and the number its header states.
//!
//! - The first line is the header: the format's number (`"record_tape": 1`), the names of a
//!   record's fields, the process that wrote the segment, what its two clocks are, and the keep
//!   rule of each channel that has one.
//! - A record line is `[received_wall_ns, received_monotonic_ns, origin, channel, text]`. `text`
//!   is the frame as a string, or `{"base64": ...}` for a binary frame.
//! - A line `{"available_wall_ns": ..., "available_monotonic_ns": ...}` ends each block the
//!   writer flushed: the records before it were readable from disk by that instant.
//!
//! Every instant is an unsigned integer below 2^64, written without a sign, a fraction or an
//! exponent. An object states each of its keys once: a key written twice is a fault, two keys
//! being the same when they are the same after their escapes are read. A record of the
//! recorder's own (a connection, a request sent, a keep rule, a count) has the origin [`OWN`].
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
//! - Anything else is a fault with its place: a line that is neither a record nor a marker, a
//!   header of another format, bytes that do not begin as a zstd frame does, a frame zstd does
//!   not decode or whose checksum does not match, bytes after the frame's end. Lines can have
//!   been given before the fault. A fault is never read as a closed segment: after it, the
//!   reader gives that fault again and nothing else.
//!
//! The frame has no dictionary, and a window of at most 2^27 bytes.

use std::collections::btree_map::Entry;
use std::collections::BTreeMap;
use std::fmt;
use std::fs::File;
use std::io::{self, Read};
use std::path::Path;

use base64::engine::general_purpose::STANDARD;
use base64::Engine as _;
use serde::de::{Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use sha2::{Digest as _, Sha256};

use crate::compressed::{self, Compressed};
use crate::record::Digest;

/// The format's name: the key its header states it by, and the number.
pub const FORMAT: &str = "record_tape 1";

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

/// The wall instant a file's name states its segment was begun at. None for a name that is not
/// a segment's: the recorder names a segment `records-<nanoseconds>.jsonl.zst`, the nanoseconds
/// in decimal digits.
pub fn begun(name: &str) -> Option<u64> {
    // The name is cut at its first hyphen, and what follows at its first period: the word
    // before the hyphen, the digits, and the extension, each compared whole.
    let (word, rest) = name.split_once('-')?;
    let (digits, extension) = rest.split_once('.')?;
    if word != "records" || extension != "jsonl.zst" || digits.is_empty() {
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
    /// The named key is written twice, in the header or in its keep rules.
    Duplicate(String),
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
    /// An object of the line states a key twice.
    Duplicate,
    /// The named field has another type or range.
    Field(&'static str),
    /// A binary frame's text is not the base64 of any bytes.
    Base64,
    /// A closed frame ends inside a line.
    Unterminated,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The bytes could not be read.
    Io {
        kind: io::ErrorKind,
        message: String,
    },
    /// The bytes do not begin as a zstd frame does.
    NotAFrame,
    /// The frame is not one zstd decodes, in zstd's words, or its checksum does not match.
    Decode {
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
            Error::NotAFrame => write!(f, "the bytes do not begin as a zstd frame does"),
            Error::Decode { message } => write!(f, "{message}"),
            Error::Header(fault) => write!(f, "header: {fault:?}"),
            Error::Line { number, fault } => write!(f, "line {number}: {fault:?}"),
            Error::AfterFrame => write!(f, "bytes follow the frame's end"),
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
            compressed::Fault::AfterEnd => Error::AfterFrame,
        }
    }
}

// --- JSON as it is written ------------------------------------------------------------------------

/// A JSON value as it is written. An object keeps every key it was written with, in order, so
/// that a key written twice is seen; a key is given with its escapes read.
enum Json {
    Null,
    Bool,
    /// A number written as an unsigned integer below 2^64.
    Unsigned(u64),
    /// Any other number.
    Number,
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl<'de> Deserialize<'de> for Json {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Json, D::Error> {
        struct Written;

        impl<'de> Visitor<'de> for Written {
            type Value = Json;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON value")
            }

            fn visit_unit<E>(self) -> Result<Json, E> {
                Ok(Json::Null)
            }

            fn visit_bool<E>(self, _: bool) -> Result<Json, E> {
                Ok(Json::Bool)
            }

            fn visit_u64<E>(self, value: u64) -> Result<Json, E> {
                Ok(Json::Unsigned(value))
            }

            fn visit_i64<E>(self, _: i64) -> Result<Json, E> {
                Ok(Json::Number)
            }

            fn visit_f64<E>(self, _: f64) -> Result<Json, E> {
                Ok(Json::Number)
            }

            fn visit_str<E>(self, value: &str) -> Result<Json, E> {
                Ok(Json::String(value.to_owned()))
            }

            fn visit_string<E>(self, value: String) -> Result<Json, E> {
                Ok(Json::String(value))
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut items: A) -> Result<Json, A::Error> {
                let mut array = Vec::new();
                while let Some(item) = items.next_element()? {
                    array.push(item);
                }
                Ok(Json::Array(array))
            }

            fn visit_map<A: MapAccess<'de>>(self, mut entries: A) -> Result<Json, A::Error> {
                let mut object = Vec::new();
                while let Some(entry) = entries.next_entry()? {
                    object.push(entry);
                }
                Ok(Json::Object(object))
            }
        }

        deserializer.deserialize_any(Written)
    }
}

impl Json {
    fn unsigned(&self) -> Option<u64> {
        match self {
            Json::Unsigned(value) => Some(*value),
            Json::Null
            | Json::Bool
            | Json::Number
            | Json::String(_)
            | Json::Array(_)
            | Json::Object(_) => None,
        }
    }

    fn string(self) -> Option<String> {
        match self {
            Json::String(text) => Some(text),
            Json::Null
            | Json::Bool
            | Json::Unsigned(_)
            | Json::Number
            | Json::Array(_)
            | Json::Object(_) => None,
        }
    }
}

/// An object's values by key. The key that is written twice, where one is.
fn by_key(entries: Vec<(String, Json)>) -> Result<BTreeMap<String, Json>, String> {
    let mut object = BTreeMap::new();
    for (key, value) in entries {
        match object.entry(key) {
            Entry::Vacant(place) => {
                place.insert(value);
            }
            Entry::Occupied(written) => return Err(written.key().clone()),
        }
    }
    Ok(object)
}

/// What a header's line states.
pub fn header_of(line: &[u8]) -> Result<Header, HeaderFault> {
    let json: Json = serde_json::from_slice(line).map_err(|_| HeaderFault::NotJson)?;
    let entries = match json {
        Json::Object(entries) => entries,
        Json::Null
        | Json::Bool
        | Json::Unsigned(_)
        | Json::Number
        | Json::String(_)
        | Json::Array(_) => return Err(HeaderFault::NotAnObject),
    };
    let mut object = by_key(entries).map_err(HeaderFault::Duplicate)?;
    let format = object.remove("record_tape");
    let fields = object.remove("fields");
    let host_pid = object.remove("host_pid");
    let wall_clock = object.remove("wall_clock");
    let monotonic_clock = object.remove("monotonic_clock");
    let keeps = object.remove("keeps");
    if let Some((key, _)) = object.into_iter().next() {
        return Err(HeaderFault::UnknownKey(key));
    }
    if format.and_then(|format| format.unsigned()) != Some(1) {
        return Err(HeaderFault::Format);
    }
    let stated = match fields {
        Some(Json::Array(names)) => names.into_iter().map(Json::string).collect(),
        Some(
            Json::Null
            | Json::Bool
            | Json::Unsigned(_)
            | Json::Number
            | Json::String(_)
            | Json::Object(_),
        )
        | None => None,
    };
    let fields: Vec<String> = FIELDS.iter().map(|name| (*name).to_owned()).collect();
    if stated != Some(fields) {
        return Err(HeaderFault::Fields);
    }
    // The instants of every line are read as these two clocks. A header that describes its
    // clocks otherwise states instants this reader has no reading of.
    if wall_clock.and_then(Json::string).as_deref() != Some(WALL_CLOCK) {
        return Err(HeaderFault::Field("wall_clock"));
    }
    if monotonic_clock.and_then(Json::string).as_deref() != Some(MONOTONIC_CLOCK) {
        return Err(HeaderFault::Field("monotonic_clock"));
    }
    let host_pid = host_pid
        .and_then(|process| process.unsigned())
        .ok_or(HeaderFault::Field("host_pid"))?;
    let rules = match keeps {
        None => Vec::new(),
        Some(Json::Object(rules)) => rules,
        Some(
            Json::Null
            | Json::Bool
            | Json::Unsigned(_)
            | Json::Number
            | Json::String(_)
            | Json::Array(_),
        ) => return Err(HeaderFault::Field("keeps")),
    };
    let mut keeps = BTreeMap::new();
    for (channel, rule) in by_key(rules).map_err(HeaderFault::Duplicate)? {
        keeps.insert(channel, rule.string().ok_or(HeaderFault::Field("keeps"))?);
    }
    Ok(Header { host_pid, keeps })
}

fn parse_line(line: &[u8]) -> Result<Next, Fault> {
    let json: Json = serde_json::from_slice(line).map_err(|_| Fault::NotJson)?;
    match json {
        Json::Array(items) => {
            let [wall, monotonic, origin, channel, text]: [Json; 5] =
                items.try_into().map_err(|_| Fault::Shape)?;
            Ok(Next::Record(Record {
                received_wall_ns: wall.unsigned().ok_or(Fault::Field("received_wall_ns"))?,
                received_monotonic_ns: monotonic
                    .unsigned()
                    .ok_or(Fault::Field("received_monotonic_ns"))?,
                origin: origin.string().ok_or(Fault::Field("origin"))?,
                channel: channel.string().ok_or(Fault::Field("channel"))?,
                frame: frame(text)?,
            }))
        }
        Json::Object(entries) => {
            let mut object = by_key(entries).map_err(|_| Fault::Duplicate)?;
            let (Some(wall), Some(monotonic)) = (
                object.remove("available_wall_ns"),
                object.remove("available_monotonic_ns"),
            ) else {
                return Err(Fault::Shape);
            };
            if !object.is_empty() {
                return Err(Fault::Shape);
            }
            Ok(Next::Available(Available {
                wall_ns: wall.unsigned().ok_or(Fault::Field("available_wall_ns"))?,
                monotonic_ns: monotonic
                    .unsigned()
                    .ok_or(Fault::Field("available_monotonic_ns"))?,
            }))
        }
        Json::Null | Json::Bool | Json::Unsigned(_) | Json::Number | Json::String(_) => {
            Err(Fault::Shape)
        }
    }
}

fn frame(text: Json) -> Result<Frame, Fault> {
    match text {
        Json::String(text) => Ok(Frame::Text(text)),
        Json::Object(entries) => {
            let mut object = by_key(entries).map_err(|_| Fault::Duplicate)?;
            let encoded = object
                .remove("base64")
                .and_then(Json::string)
                .ok_or(Fault::Field("text"))?;
            if !object.is_empty() {
                return Err(Fault::Field("text"));
            }
            // Standard base64 with padding, as Python's `base64.b64encode` writes it. The engine
            // refuses a text whose unused bits are set, so each byte string has one encoding.
            STANDARD
                .decode(encoded)
                .map(Frame::Binary)
                .map_err(|_| Fault::Base64)
        }
        Json::Null | Json::Bool | Json::Unsigned(_) | Json::Number | Json::Array(_) => {
            Err(Fault::Field("text"))
        }
    }
}

// --- a segment's lines ----------------------------------------------------------------------------

/// What the first line of a segment's bytes is.
pub enum Opened<R: Read> {
    /// The bytes ran out before a first line ended: the writer has flushed nothing yet.
    Empty,
    /// A header. The lines follow from [`Segment::next_line`].
    Segment(Box<Segment<R>>),
}

/// Read the first line of the segment at a path.
pub fn open(path: &Path) -> Result<Opened<File>, Error> {
    let file = File::open(path).map_err(|error| Error::Io {
        kind: error.kind(),
        message: error.to_string(),
    })?;
    read(file)
}

/// Read the first line of a segment's bytes.
pub fn read<R: Read>(reader: R) -> Result<Opened<R>, Error> {
    let mut compressed = Compressed::new(reader)?;
    match line(&mut compressed, 1)? {
        Step::RanOut => Ok(Opened::Empty),
        Step::FrameEnd => Err(Error::Header(HeaderFault::Missing)),
        Step::Line(header_line) => {
            let header = header_of(&header_line).map_err(Error::Header)?;
            Ok(Opened::Segment(Box::new(Segment {
                compressed,
                header,
                header_line,
                number: 1,
                end: None,
                failed: None,
            })))
        }
    }
}

enum Step {
    /// A whole line, without its newline.
    Line(Vec<u8>),
    /// The frame ended, and the bytes with it, after a whole line or before any.
    FrameEnd,
    /// The bytes ran out inside the frame. What there is of a line is left.
    RanOut,
}

/// The next line of a frame. `number` is the line's, for a fault's place.
fn line<R: Read>(compressed: &mut Compressed<R>, number: u64) -> Result<Step, Error> {
    loop {
        if let Some(end) = compressed.ahead().iter().position(|byte| *byte == b'\n') {
            let line = compressed.ahead()[..end].to_vec();
            compressed.take(end + 1);
            return Ok(Step::Line(line));
        }
        if !compressed.more()? {
            return if !compressed.ended() {
                Ok(Step::RanOut)
            } else if compressed.ahead().is_empty() {
                Ok(Step::FrameEnd)
            } else {
                Err(Error::Line {
                    number,
                    fault: Fault::Unterminated,
                })
            };
        }
    }
}

/// A segment whose header has been read, giving its lines in order.
pub struct Segment<R: Read> {
    compressed: Compressed<R>,
    header: Header,
    header_line: Vec<u8>,
    /// Lines read so far, the header included.
    number: u64,
    end: Option<End>,
    /// The first fault, which every later call gives again.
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
    /// again. After a fault every call gives the fault.
    pub fn next_line(&mut self) -> Result<Next, Error> {
        if let Some(error) = &self.failed {
            return Err(error.clone());
        }
        if let Some(end) = self.end {
            return Ok(Next::End(end));
        }
        let number = self.number + 1;
        let next = match line(&mut self.compressed, number) {
            Ok(Step::Line(line)) => {
                self.number = number;
                parse_line(&line).map_err(|fault| Error::Line { number, fault })
            }
            Ok(Step::FrameEnd) => {
                self.end = Some(End::Closed);
                Ok(Next::End(End::Closed))
            }
            Ok(Step::RanOut) => {
                self.end = Some(End::Open);
                Ok(Next::End(End::Open))
            }
            Err(error) => Err(error),
        };
        if let Err(error) = &next {
            self.failed = Some(error.clone());
        }
        next
    }
}

/// The digest by which two readers of one segment are compared, and by which a segment is
/// known: a SHA-256 over everything a reader reads of it. Every number is 8 bytes,
/// little-endian, and every string and frame is its length in bytes as such a number, then its
/// bytes.
///
/// - The header: its process; the number of its keep rules; then each rule in ascending order
///   of its key's bytes, the key and the rule.
/// - Each line after it, in order. A record: the byte `R`, its two instants, its origin, its
///   channel, the byte `T` for a text frame or `B` for a binary one, and the frame. An
///   availability marker: the byte `A` and its two instants.
///
/// It is of what the lines state, and not of how they are compressed.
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

    /// The digest of everything taken in so far.
    pub fn so_far(&self) -> Digest {
        let mut bytes = [0u8; 32];
        bytes.copy_from_slice(&self.sha256.clone().finalize());
        Digest(bytes)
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
        assert_eq!(
            parse_line(b"[1, 2, \"a\", \"b\", \"\"] 7"),
            Err(Fault::NotJson)
        );
    }

    #[test]
    fn an_instant_is_an_unsigned_integer_written_as_one() {
        for instant in ["-0", "-1", "1.0", "1e3", "18446744073709551616", "\"1\""] {
            assert_eq!(
                parse_line(format!(r#"[{instant}, 2, "a", "b", ""]"#).as_bytes()),
                Err(Fault::Field("received_wall_ns")),
                "{instant}"
            );
        }
        assert!(parse_line(br#"[18446744073709551615, 0, "a", "b", ""]"#).is_ok());
        // An escaped half of a pair is no character, and the line is not JSON.
        assert_eq!(
            parse_line(br#"[1, 2, "\ud800", "b", ""]"#),
            Err(Fault::NotJson)
        );
        assert!(parse_line(br#"[1, 2, "\ud83d\ude00", "b", ""]"#).is_ok());
    }

    #[test]
    fn a_key_written_twice_is_a_fault_wherever_it_is() {
        // In a marker, in the object of a binary frame, in the header and in its keep rules.
        assert_eq!(
            parse_line(
                br#"{"available_wall_ns": 1, "available_wall_ns": 5, "available_monotonic_ns": 6}"#
            ),
            Err(Fault::Duplicate)
        );
        assert_eq!(
            parse_line(br#"[1, 2, "a", "b", {"base64": "Zg==", "base64": "Zg=="}]"#),
            Err(Fault::Duplicate)
        );
        assert_eq!(
            header(HEADER, r#", "host_pid": 7"#),
            Err(HeaderFault::Duplicate("host_pid".into()))
        );
        assert_eq!(
            header(HEADER, r#", "keeps": {"a/b": "x", "a/b": "x"}"#),
            Err(HeaderFault::Duplicate("a/b".into()))
        );
        // Two keys are the same when they are the same after their escapes are read.
        assert_eq!(
            header(HEADER, r#", "keeps": {"a": "x", "\u0061": "y"}"#),
            Err(HeaderFault::Duplicate("a".into()))
        );
        assert_eq!(
            parse_line(
                br#"{"available_wall_ns": 1, "available_\u0077all_ns": 5, "available_monotonic_ns": 6}"#
            ),
            Err(Fault::Duplicate)
        );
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
            digest.so_far()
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
        assert_eq!(base, Digest::of(&bytes));
    }
}
