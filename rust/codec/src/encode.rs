//! What an act of the desk's is as bytes: the inverse of what [`crate::framing`] reads.
//!
//! An act is a tree in the grammar of what the desk sends on its channel. Its unit is written for
//! the transport the channel's stream is on, in the form that transport takes it:
//!
//! - over HTTP/1.1, a request: its method, its target (each path segment and each query value
//!   percent-encoded, RFC 3986 section 2.1, and a key written once for each of its values) and its
//!   body where the act has one, written in JSON. The act is the request
//!   `{method, path, query, body?}` its channel's sent row describes, without `record`: that
//!   place is the tape's, the record of the request's first sent part, and exists only once the
//!   request is appended. The unit states the fields of the head that are the request's own (the
//!   body's `Content-Type`, where it has a body); those that are the transport's (`Host`,
//!   `Accept-Encoding`, `Content-Length`) and the credential's are written by the transport;
//! - over a WebSocket, a text message, written in JSON;
//! - over NTP, the client's datagram (RFC 5905 section 7.3), its thirteen fields in their order;
//! - over FTP, the line of the command that opens a transfer (RFC 959 section 5.3): its verb, and a
//!   space and its argument where it has one. The transport ends the line.
//!
//! Every unit is read back here as framing reads it, and an act it would not read back as exactly
//! the act is not written: a text that is not UTF-8, a number that is no numeral of its place, a
//! path segment that is empty, a query key with no value, members in an order their reader does
//! not give. So what the tape holds of a sent act is the act. A transport whose sent units no row
//! describes (a TWS session's) has no writer here.

use crate::transport;
use crate::tree::{http_request_node, same_tree, write_json_node, Member, Node};
use crate::{framing, http1, percent_encode, project_grammar_node, Refusal};

/// The media type the body of a request is written in.
pub const HTTP_BODY_MEDIA_TYPE: &str = "application/json";

/// An act's unit, in the form its transport takes it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unit {
    /// An HTTP/1.1 request: its method, its target, the fields of its head that are its own, and
    /// its body in [`HTTP_BODY_MEDIA_TYPE`] where it has one.
    Http {
        method: String,
        target: String,
        /// Each field's name and value, in order: `Content-Type` where the request has a body.
        fields: Vec<(String, String)>,
        body: Option<Vec<u8>>,
    },
    /// A WebSocket text message.
    Text(String),
    /// A datagram.
    Datagram(Vec<u8>),
    /// The line of an FTP command, without its end.
    Command(String),
    /// A TWS API request: its payload, `[u32_be wire_msg_id][protobuf]`, which the transport frames
    /// with its 4-byte length.
    Session(Vec<u8>),
}

/// A connection of a run's to a channel: the server it goes to, by the host and port it connects
/// to (`host:port`), and its ordinal among the run's connections to that server on the channel,
/// counted from 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Connection<'a> {
    pub server: &'a str,
    pub ordinal: u64,
}

/// An act bound to the one right that may send it: what a transport writes, and the only thing it
/// writes, under that right. The transport encodes the act itself, for its own stream, with
/// [`unit`]: so the unit that reaches the wire is the act the right is of, written for the
/// transport it goes on, and nothing a caller prepared beside it.
pub trait Bound {
    /// The act: a tree in the grammar of what the desk sends on its channel, as the kernel keeps it.
    fn act(&self) -> &Node;
    /// The grammar of what the desk sends on the act's channel, as the catalog describes it.
    fn grammar(&self) -> &crate::Grammar;
    /// The origin the act is to, by its name in the catalog.
    fn origin(&self) -> &str;
    /// The channel the act goes on.
    fn channel(&self) -> &str;
    /// The credential the act goes under: the SHA-256 of its key's SubjectPublicKeyInfo in
    /// lowercase hex, or none for an act that goes under no key.
    fn credential(&self) -> Option<&str>;
    /// The connection of the channel's the act goes on.
    fn connection(&self) -> Connection<'_>;
}

/// The unit an act is, for a stream over `transport` whose channel's sent units are in
/// `grammar`; refused where its unit would not read back as exactly the act.
pub fn unit(transport: &str, grammar: &crate::Grammar, act: &Node) -> Result<Unit, Refusal> {
    match transport {
        transport::http1::TRANSPORT => http_request(grammar, act),
        transport::ws::TRANSPORT => message(grammar, act).map(Unit::Text),
        transport::ntp::TRANSPORT => datagram(grammar, act).map(Unit::Datagram),
        transport::ftp::TRANSPORT => command(act).map(Unit::Command),
        transport::tws::TRANSPORT => session_request(grammar, act).map(Unit::Session),
        other => Err(Refusal::UnknownVariant {
            field: "sent_transport",
            value: other.to_owned(),
        }),
    }
}

/// A TWS request's payload, where the act is one: written by [`crate::ibkr_tws::Request`] and
/// refused unless it reads back as exactly the act.
fn session_request(grammar: &crate::Grammar, act: &Node) -> Result<Vec<u8>, Refusal> {
    if grammar.name() != crate::ibkr_tws::SENT_GRAMMAR {
        return Err(Refusal::UnknownVariant {
            field: "sent_grammar",
            value: grammar.name().to_owned(),
        });
    }
    let request = crate::ibkr_tws::request_of(act)?;
    let payload = request.to_v228_payload()?;
    let read = crate::ibkr_tws::project_request_node(&payload)?;
    // A protobuf message carries its fields by number, not in an order, so the act read back is
    // the same request with the same members, whatever their order in the act's tree.
    let members = |node: &Node| match node {
        Node::Object { members } => members.len(),
        Node::Array { .. }
        | Node::Text { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => 0,
    };
    if crate::ibkr_tws::request_of(&read)? != request || members(&read) != members(act) {
        return Err(Refusal::BadFraming {
            part: "tws_request",
            detail: "the request written does not read back as the act".to_owned(),
        });
    }
    Ok(payload)
}

/// The text of a tree's text token, for `field`.
fn text_of(node: &Node, field: &'static str) -> Result<String, Refusal> {
    match node {
        Node::Text { bytes } => {
            String::from_utf8(bytes.bytes().to_vec()).map_err(|_| Refusal::InvalidUtf8)
        }
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => Err(Refusal::BadFieldType {
            field,
            expected: "a text",
        }),
    }
}

/// The member of an object under `key`, which it holds once.
fn member_of<'a>(members: &'a [Member], key: &'static str) -> Result<&'a Node, Refusal> {
    let mut found = members.iter().filter(|m| m.key.is(key.as_bytes()));
    match (found.next(), found.next()) {
        (Some(only), None) => Ok(&only.value),
        (None, _) => Err(Refusal::MissingField { field: key }),
        (Some(_), Some(_)) => Err(Refusal::BadFraming {
            part: key,
            detail: "a member held twice".to_owned(),
        }),
    }
}

fn not_read_back(part: &'static str) -> Refusal {
    Refusal::BadFraming {
        part,
        detail: "its bytes do not read back as the act".to_owned(),
    }
}

/// An act on an HTTP channel: the request its tree states.
fn http_request(grammar: &crate::Grammar, act: &Node) -> Result<Unit, Refusal> {
    let Node::Object { members } = act else {
        return Err(Refusal::BadFieldType {
            field: "request",
            expected: "an object",
        });
    };
    let mut method: Option<String> = None;
    let mut path: Option<&Node> = None;
    let mut query: Option<&Node> = None;
    let mut body: Option<&Node> = None;
    for m in members {
        match m.key.bytes() {
            b"method" => method = Some(text_of(&m.value, "request.method")?),
            b"path" => path = Some(&m.value),
            b"query" => query = Some(&m.value),
            b"body" => body = Some(&m.value),
            b"record" => {
                return Err(Refusal::BadFraming {
                    part: "request.record",
                    detail: "the record of a request's first sent part is the tape's place, and \
                             an act holds none"
                        .to_owned(),
                })
            }
            other => {
                return Err(Refusal::UnknownVariant {
                    field: "request member",
                    value: String::from_utf8_lossy(other).into_owned(),
                })
            }
        }
    }
    let Some(method) = method else {
        return Err(Refusal::MissingField {
            field: "request.method",
        });
    };
    let Some(Node::Array { items: segments }) = path else {
        return Err(Refusal::BadFieldType {
            field: "request.path",
            expected: "an array of texts",
        });
    };
    let Some(Node::Object { members: keys }) = query else {
        return Err(Refusal::BadFieldType {
            field: "request.query",
            expected: "an object of arrays of texts",
        });
    };
    let mut target = String::new();
    for segment in segments {
        target.push('/');
        target.push_str(&percent_encode(&text_of(segment, "request.path")?));
    }
    if segments.is_empty() {
        target.push('/');
    }
    let mut pairs: Vec<String> = Vec::new();
    for key in keys {
        let name = String::from_utf8(key.key.bytes().to_vec()).map_err(|_| Refusal::InvalidUtf8)?;
        let Node::Array { items: values } = &key.value else {
            return Err(Refusal::BadFieldType {
                field: "request.query",
                expected: "an array of texts for each key",
            });
        };
        for value in values {
            pairs.push(format!(
                "{}={}",
                percent_encode(&name),
                percent_encode(&text_of(value, "request.query")?)
            ));
        }
    }
    if !pairs.is_empty() {
        target.push('?');
        target.push_str(&pairs.join("&"));
    }
    let written = body.map(write_json_node);
    // Read the request back as framing reads a sent one: its request line, and its body in the
    // channel's sent grammar. The head's other fields are no part of the request's tree.
    let head = http1::request_head(format!("{method} {target} HTTP/1.1\r\n\r\n").as_bytes())?;
    let read_body = match &written {
        Some(bytes) => Some(project_grammar_node(grammar, bytes)?),
        None => None,
    };
    let read = http_request_node(0, &head.method, &head.target, read_body)?;
    // The request read is the tape's place, then the act's members in order.
    let Node::Object { members: read } = &read else {
        return Err(not_read_back("request"));
    };
    let same = match read.as_slice() {
        [record, rest @ ..] => {
            record.key.is(b"record")
                && rest.len() == members.len()
                && rest
                    .iter()
                    .zip(members)
                    .all(|(r, a)| r.key == a.key && same_tree(&r.value, &a.value))
        }
        [] => false,
    };
    if !same {
        return Err(not_read_back("request"));
    }
    let fields = match &written {
        Some(_) => vec![("Content-Type".to_owned(), HTTP_BODY_MEDIA_TYPE.to_owned())],
        None => Vec::new(),
    };
    Ok(Unit::Http {
        method,
        target,
        fields,
        body: written,
    })
}

/// An act on a WebSocket: the text of its message.
fn message(grammar: &crate::Grammar, act: &Node) -> Result<String, Refusal> {
    let text = String::from_utf8(write_json_node(act)).map_err(|_| Refusal::InvalidUtf8)?;
    let read = project_grammar_node(grammar, text.as_bytes())?;
    if !same_tree(&read, act) {
        return Err(not_read_back("message"));
    }
    Ok(text)
}

/// The numeral of a number token under `key`.
fn numeral<'a>(members: &'a [Member], key: &'static str) -> Result<&'a str, Refusal> {
    match member_of(members, key)? {
        Node::Number { bytes } => {
            std::str::from_utf8(bytes.bytes()).map_err(|_| Refusal::InvalidUtf8)
        }
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Text { .. }
        | Node::Flag { .. }
        | Node::Null => Err(Refusal::BadFieldType {
            field: key,
            expected: "a number",
        }),
    }
}

/// The value of a number token under `key`, of the field's width.
fn field<T: std::str::FromStr>(
    members: &[Member],
    key: &'static str,
    expected: &'static str,
) -> Result<T, Refusal> {
    numeral(members, key)?
        .parse::<T>()
        .map_err(|_| Refusal::BadFieldType {
            field: key,
            expected,
        })
}

/// A field of at most `bits` bits, for the datagram's first byte.
fn bit_field(members: &[Member], key: &'static str, bits: u32) -> Result<u8, Refusal> {
    let value: u8 = field(members, key, "an unsigned integer")?;
    if u32::from(value) >= 1 << bits {
        return Err(Refusal::RequestBound {
            parameter: key,
            detail: format!("{value} does not fit {bits} bits"),
        });
    }
    Ok(value)
}

/// An act on NTP: the client's datagram, each field at its place and width.
fn datagram(grammar: &crate::Grammar, act: &Node) -> Result<Vec<u8>, Refusal> {
    let Node::Object { members } = act else {
        return Err(Refusal::BadFieldType {
            field: "datagram",
            expected: "an object",
        });
    };
    let li = bit_field(members, "li", 2)?;
    let version = bit_field(members, "version", 3)?;
    let mode = bit_field(members, "mode", 3)?;
    let mut bytes = Vec::with_capacity(crate::primary_sources::NTP_V4_HEADER_LEN);
    bytes.push((li << 6) | (version << 3) | mode);
    bytes.push(field::<u8>(
        members,
        "stratum",
        "an 8-bit unsigned integer",
    )?);
    bytes
        .extend_from_slice(&field::<i8>(members, "poll", "an 8-bit signed integer")?.to_be_bytes());
    bytes.extend_from_slice(
        &field::<i8>(members, "precision", "an 8-bit signed integer")?.to_be_bytes(),
    );
    bytes.extend_from_slice(
        &field::<i32>(members, "rootDelay", "a 32-bit signed integer")?.to_be_bytes(),
    );
    bytes.extend_from_slice(
        &field::<u32>(members, "rootDispersion", "a 32-bit unsigned integer")?.to_be_bytes(),
    );
    bytes.extend_from_slice(
        &field::<u32>(members, "refId", "a 32-bit unsigned integer")?.to_be_bytes(),
    );
    for key in ["referenceTs", "originTs", "receiveTs", "transmitTs"] {
        bytes.extend_from_slice(&field::<u64>(members, key, "a 64-bit timestamp")?.to_be_bytes());
    }
    let read = project_grammar_node(grammar, &bytes)?;
    if !same_tree(&read, act) {
        return Err(not_read_back("datagram"));
    }
    Ok(bytes)
}

/// An act on FTP: the line of the command that opens a transfer.
fn command(act: &Node) -> Result<String, Refusal> {
    let Node::Object { members } = act else {
        return Err(Refusal::BadFieldType {
            field: "command",
            expected: "an object",
        });
    };
    let verb = text_of(member_of(members, "verb")?, "command.verb")?;
    let argument = text_of(member_of(members, "argument")?, "command.argument")?;
    let line = if argument.is_empty() {
        verb
    } else {
        format!("{verb} {argument}")
    };
    // A command is one line: the transport ends it, and nothing in it may.
    if line.bytes().any(|byte| byte == b'\r' || byte == b'\n') {
        return Err(Refusal::BadFraming {
            part: "command",
            detail: "a command is one line".to_owned(),
        });
    }
    let read = framing::command_node(format!("{line}\r\n").as_bytes())?;
    if !same_tree(&read, act) {
        return Err(not_read_back("command"));
    }
    Ok(line)
}
