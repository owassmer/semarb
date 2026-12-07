//! Segments of JSON lines: the format `semarb/live/record_tape.py` writes, read exactly.
//!
//! A segment is one zstd frame of JSON lines.
//!
//! - The first line is the header: the format's number (`"record_tape": 1`), the names of a
//!   record's fields, the process that wrote the segment, what its two clocks are, and the keep
//!   rule of each channel that has one.
//! - A record line is `[received_wall_ns, received_monotonic_ns, origin, channel, text]`. `text`
//!   is the frame as a string, or `{"base64": ...}` for a binary frame.
//! - A line `{"available_wall_ns": ..., "available_monotonic_ns": ...}` ends each block the
//!   writer flushed: the records before it were readable from disk by that instant.
//!
//! This module gives back what a segment states, in the format's own terms, and nothing else
//! knows the format. A frame's bytes come back as they arrived. What the desk holds of a record
//! beyond that (its digest, its connection, its place in the tape's one order) the format does
//! not state, and the tape establishes it when it imports a segment.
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
//!   read as a closed segment.

use std::collections::BTreeMap;
use std::fmt;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Read};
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

/// What a segment's first line states beyond the format itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Header {
    /// The process that wrote the segment, on its host.
    pub host_pid: u64,
    /// The keep rule of each channel that has one, by `origin/channel`, in the recorder's words.
    /// A channel with no rule here is written whole.
    pub keeps: BTreeMap<String, String>,
}

/// A frame as it arrived: text or binary, as the connection delivered it.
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
/// recorder's own acts (a connection, a request sent, a keep rule, a count) are records of the
/// origin `desk`.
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

#[derive(Debug)]
pub enum Error {
    /// The bytes could not be read, are not a zstd frame, or do not match the frame's checksum.
    Io(io::Error),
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
            Error::Io(error) => write!(f, "{error}"),
            Error::Header(fault) => write!(f, "header: {fault:?}"),
            Error::Line { number, fault } => write!(f, "line {number}: {fault:?}"),
            Error::AfterFrame => write!(f, "bytes follow the frame's end"),
        }
    }
}

impl std::error::Error for Error {}

/// What the first line of a segment's bytes is.
pub enum Opened<R: Read> {
    /// The bytes ran out before a first line ended: the writer has flushed nothing yet.
    Empty,
    /// A header. The lines follow from [`Segment::next_line`].
    Segment(Segment<R>),
}

/// Read the first line of the segment at a path.
pub fn open(path: &Path) -> Result<Opened<File>, Error> {
    read(File::open(path).map_err(Error::Io)?)
}

/// Read the first line of a segment's bytes.
pub fn read<R: Read>(reader: R) -> Result<Opened<R>, Error> {
    let decoder = zstd::stream::read::Decoder::new(reader)
        .map_err(Error::Io)?
        .single_frame();
    let mut lines = BufReader::with_capacity(1 << 20, decoder);
    let mut buffer = Vec::new();
    match read_line(&mut lines, &mut buffer, 1)? {
        Step::End(End::Open) => Ok(Opened::Empty),
        Step::End(End::Closed) => Err(Error::Header(HeaderFault::Missing)),
        Step::Line => {
            let header = parse_header(&buffer).map_err(Error::Header)?;
            Ok(Opened::Segment(Segment {
                lines,
                buffer,
                header,
                number: 1,
                end: None,
            }))
        }
    }
}

/// The lines of one frame, decompressed as they are read.
type Lines<R> = BufReader<zstd::stream::read::Decoder<'static, BufReader<R>>>;

/// A segment whose header has been read, giving its lines in order.
pub struct Segment<R: Read> {
    lines: Lines<R>,
    buffer: Vec<u8>,
    header: Header,
    /// Lines read so far, the header included.
    number: u64,
    end: Option<End>,
}

impl<R: Read> Segment<R> {
    pub fn header(&self) -> &Header {
        &self.header
    }

    /// The next line, or how the bytes stopped. Once they have stopped, every call says so
    /// again. After an error the segment is read no further.
    pub fn next_line(&mut self) -> Result<Next, Error> {
        if let Some(end) = self.end {
            return Ok(Next::End(end));
        }
        let number = self.number + 1;
        match read_line(&mut self.lines, &mut self.buffer, number)? {
            Step::End(end) => {
                self.end = Some(end);
                Ok(Next::End(end))
            }
            Step::Line => {
                self.number = number;
                parse_line(&self.buffer).map_err(|fault| Error::Line { number, fault })
            }
        }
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
            let after = lines.get_mut().get_mut().fill_buf().map_err(Error::Io)?;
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
        Err(error) => Err(Error::Io(error)),
    }
}

fn parse_header(line: &[u8]) -> Result<Header, HeaderFault> {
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

/// The digest by which two readers of one segment are compared: SHA-256 over every record, in
/// order, of `wall_ns "\n" monotonic_ns "\n" origin "\n" channel "\n" byte_length "\n" bytes`.
#[derive(Default)]
pub struct RecordsDigest {
    sha256: Sha256,
}

impl RecordsDigest {
    pub fn record(&mut self, record: &Record) {
        let frame = record.frame.bytes();
        self.sha256.update(format!(
            "{}\n{}\n{}\n{}\n{}\n",
            record.received_wall_ns,
            record.received_monotonic_ns,
            record.origin,
            record.channel,
            frame.len()
        ));
        self.sha256.update(frame);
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
        parse_header(format!("{open}{rest}}}").as_bytes())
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
        assert_eq!(parse_header(b"[]"), Err(HeaderFault::NotAnObject));
        assert_eq!(parse_header(b"{"), Err(HeaderFault::NotJson));
    }
}
