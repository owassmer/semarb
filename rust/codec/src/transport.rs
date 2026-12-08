//! What a transport's frames are.
//!
//! Five transports carry the desk's bytes, each named by the document that defines it. A stream
//! names its transport once, when it opens, and every frame on it carries a kind in that
//! transport's own numbering. This module states those names, those kinds and the form of each
//! frame a transport writes of its own, once: `wire` writes them and [`crate::framing`] reads
//! them.
//!
//! A transport hands over what it read or wrote at once, in parts no larger than its read
//! buffer, and the end of each unit is a frame of its own. So every byte that arrived is on the
//! tape, no unit is too large for it, and a unit is whole at its end. A transport keeps no cap
//! on a unit: the one number left is a UDP datagram's, which IP's 16-bit total length bounds.
//!
//! The kinds of a transport say three things of a frame: whether it is a part of a unit, or the
//! unit's end; whether it is the transport's own (the connection's addresses, the peer's
//! verification, a backlog of reads, a session's own exchange, a fault at its observed extent);
//! and, of a unit the desk sent, whether it is an act the desk instructed or the transport's own
//! session mechanics. An act is read by its channel's sent description; the transport's own
//! frames are read here.

use std::net::SocketAddr;

use crate::tree::{member, node_flag, node_num, node_text, Node};
use crate::Refusal;

/// HTTP/1.1 (RFC 9112), over TLS. One connection carries one exchange at a time.
pub mod http1 {
    pub const TRANSPORT: &str = "HTTP/1.1 (RFC 9112), over TLS";
    /// Received: [`super::Endpoints`].
    pub const ADDRESSES: u8 = 0;
    /// Received: [`super::PeerVerification`].
    pub const PEER_VERIFICATION: u8 = 1;
    /// Sent: bytes of a request (its head, then its body) as written, each credential as its
    /// authorized marker. A request is an act.
    pub const REQUEST_PART: u8 = 2;
    /// Sent, no bytes: the request was written whole.
    pub const REQUEST_END: u8 = 3;
    /// Received: complete lines of a response head as they arrived, a sensitive header's value
    /// as its marker. The last part holds the head's empty line.
    pub const RESPONSE_HEAD_PART: u8 = 4;
    /// Received, no bytes: the head's empty line arrived. A head of an interim (1xx) response is
    /// whole here and is the transport's own; the final response's head follows it.
    pub const RESPONSE_HEAD_END: u8 = 5;
    /// Received: body bytes as they arrived (a chunk's payload, or a slice of a body framed by
    /// its length or by the connection's close), as the origin encoded them.
    pub const BODY_PART: u8 = 6;
    /// Received: [`super::BodyEnd`], how the body ended.
    pub const BODY_END: u8 = 7;
    /// Received: [`super::PartialUnit`].
    pub const PARTIAL_OR_MALFORMED: u8 = 8;
}

/// The WebSocket Protocol (RFC 6455), over TLS, with no extension offered.
pub mod ws {
    pub const TRANSPORT: &str = "The WebSocket Protocol (RFC 6455), over TLS";
    /// Received: [`super::Endpoints`].
    pub const ADDRESSES: u8 = 0;
    /// Received: [`super::PeerVerification`].
    pub const PEER_VERIFICATION: u8 = 1;
    /// Sent: the upgrade request as written, each credential as its marker. The transport's own.
    pub const UPGRADE_REQUEST: u8 = 2;
    /// Received: complete lines of the upgrade response's head as they arrived.
    pub const UPGRADE_RESPONSE_PART: u8 = 3;
    /// Received, no bytes: the upgrade response's head ended.
    pub const UPGRADE_RESPONSE_END: u8 = 4;
    /// Received or sent: payload bytes of a data message's frames as they arrived or were
    /// written. A sent message is an act.
    pub const MESSAGE_PART: u8 = 5;
    /// Received or sent, one byte: the message's opcode (`1` text, `2` binary). The message is
    /// whole.
    pub const MESSAGE_END: u8 = 6;
    /// Received or sent: a ping's payload. The transport's own.
    pub const PING: u8 = 7;
    /// Received or sent: a pong's payload. The transport's own.
    pub const PONG: u8 = 8;
    /// Received or sent: a close frame's payload. The transport's own.
    pub const CLOSE: u8 = 9;
    /// Received: [`super::PartialUnit`].
    pub const PARTIAL_OR_MALFORMED: u8 = 10;
    /// Received: [`super::BacklogInterval`].
    pub const BACKLOG: u8 = 11;
    /// The opcode of a text message (RFC 6455 section 5.2).
    pub const OPCODE_TEXT: u8 = 0x1;
    /// The opcode of a binary message.
    pub const OPCODE_BINARY: u8 = 0x2;
}

/// The IBKR TWS API socket: length-prefixed units over TCP.
pub mod tws {
    pub const TRANSPORT: &str = "TWS API socket";
    /// Received: [`super::Endpoints`].
    pub const ADDRESSES: u8 = 0;
    /// Sent: the client's opening, `API\0`, a length and the version range. The transport's own.
    pub const CLIENT_OPENING: u8 = 1;
    /// Sent: a unit of the session's own (the API's start), whole. The transport's own.
    pub const SESSION_UNIT: u8 = 2;
    /// Received or sent: bytes of a unit's payload as they arrived or were written. A sent unit
    /// is an act. The first unit received is the server's reply to the opening.
    pub const UNIT_PART: u8 = 3;
    /// Received or sent, no bytes: the unit is whole.
    pub const UNIT_END: u8 = 4;
    /// Received: [`super::PartialUnit`].
    pub const PARTIAL_OR_MALFORMED: u8 = 5;
    /// Received: [`super::BacklogInterval`].
    pub const BACKLOG: u8 = 6;
}

/// FTP (RFC 959): one stream is one session, its control connection and every data connection
/// opened in it.
pub mod ftp {
    pub const TRANSPORT: &str = "FTP (RFC 959)";
    /// Received: [`super::Endpoints`] of the control connection.
    pub const ADDRESSES: u8 = 0;
    /// Sent: one command line of the session's own (`USER`, `PASS` as its marker, `TYPE`,
    /// `EPSV`, `QUIT`), whole. The transport's own.
    pub const CONTROL_SENT: u8 = 1;
    /// Received: bytes of the control connection as they arrived.
    pub const CONTROL_RECEIVED_PART: u8 = 2;
    /// Sent: bytes of the command line that opens a transfer (`RETR`, `NLST`). An act.
    pub const TRANSFER_COMMAND_PART: u8 = 3;
    /// Sent, no bytes: the transfer command was written whole.
    pub const TRANSFER_COMMAND_END: u8 = 4;
    /// Received: [`super::Endpoints`] of the data connection opened for the next transfer.
    pub const DATA_ADDRESSES: u8 = 5;
    /// Received: bytes of the data connection as they arrived.
    pub const DATA_PART: u8 = 6;
    /// Received: [`super::TransferEnd`], how the transfer ended.
    pub const DATA_END: u8 = 7;
    /// Received: [`super::PartialUnit`].
    pub const PARTIAL_OR_MALFORMED: u8 = 8;
}

/// NTPv4 (RFC 5905), one datagram exchange over UDP.
pub mod ntp {
    pub const TRANSPORT: &str = "NTPv4 datagram (RFC 5905), over UDP";
    /// Received: [`super::Endpoints`].
    pub const ADDRESSES: u8 = 0;
    /// Sent: the client's datagram, whole. An act.
    pub const CLIENT_DATAGRAM: u8 = 1;
    /// Sent, no bytes: the send returned.
    pub const CLIENT_DATAGRAM_END: u8 = 2;
    /// Received: a datagram, whole: a datagram is whole by its transport.
    pub const SERVER_DATAGRAM: u8 = 3;
    /// The largest datagram an IPv4 or IPv6 socket delivers without a jumbogram: IP's 16-bit
    /// total length. A receive buffer of this size never cuts a datagram short.
    pub const DATAGRAM_BYTES: usize = 65_535;
}

/// The most bytes a transport puts in one part: its read buffer.
pub const PART_BYTES: usize = 64 * 1024;

// --- the form of a transport's own frames ---------------------------------------------------------

/// How a transport's own frame is not of its form.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    /// The bytes end before the form does.
    Short,
    /// Bytes are left after the form ends.
    Long,
    /// A tag the form has no case of.
    Tag(u8),
    /// A varint of more than 64 bits.
    Varint,
    /// Text that is not UTF-8.
    Utf8,
}

impl Fault {
    /// The refusal of a frame whose bytes are not of the form `part` names.
    pub(crate) fn refusal(self, part: &'static str) -> Refusal {
        Refusal::BadFraming {
            part,
            detail: format!("{self:?}"),
        }
    }
}

/// Bytes being read in a frame's form.
struct Input<'a> {
    bytes: &'a [u8],
}

impl<'a> Input<'a> {
    fn byte(&mut self) -> Result<u8, Fault> {
        let (&first, rest) = self.bytes.split_first().ok_or(Fault::Short)?;
        self.bytes = rest;
        Ok(first)
    }

    fn take(&mut self, count: usize) -> Result<&'a [u8], Fault> {
        if count > self.bytes.len() {
            return Err(Fault::Short);
        }
        let (taken, rest) = self.bytes.split_at(count);
        self.bytes = rest;
        Ok(taken)
    }

    fn varint(&mut self) -> Result<u64, Fault> {
        let mut value = 0u64;
        let mut shift = 0u32;
        loop {
            let byte = self.byte()?;
            let low = u64::from(byte & 0x7f);
            if shift == 63 && low > 1 {
                return Err(Fault::Varint);
            }
            value |= low << shift;
            if byte & 0x80 == 0 {
                return Ok(value);
            }
            shift += 7;
            if shift > 63 {
                return Err(Fault::Varint);
            }
        }
    }

    fn length(&mut self) -> Result<usize, Fault> {
        usize::try_from(self.varint()?).map_err(|_| Fault::Short)
    }

    fn bytes(&mut self) -> Result<Vec<u8>, Fault> {
        let count = self.length()?;
        Ok(self.take(count)?.to_vec())
    }

    fn string(&mut self) -> Result<String, Fault> {
        String::from_utf8(self.bytes()?).map_err(|_| Fault::Utf8)
    }

    fn u64_le(&mut self) -> Result<u64, Fault> {
        let mut word = [0u8; 8];
        word.copy_from_slice(self.take(8)?);
        Ok(u64::from_le_bytes(word))
    }

    fn end(&self) -> Result<(), Fault> {
        if self.bytes.is_empty() {
            Ok(())
        } else {
            Err(Fault::Long)
        }
    }
}

fn put_varint(out: &mut Vec<u8>, value: u64) {
    let mut rest = value;
    loop {
        let low = u8::try_from(rest & 0x7f).expect("seven bits fit a byte");
        rest >>= 7;
        if rest == 0 {
            out.push(low);
            return;
        }
        out.push(low | 0x80);
    }
}

fn put_length(out: &mut Vec<u8>, count: usize) {
    put_varint(
        out,
        u64::try_from(count).expect("a length in memory fits 64 bits"),
    );
}

fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    put_length(out, bytes.len());
    out.extend_from_slice(bytes);
}

fn put_string(out: &mut Vec<u8>, text: &str) {
    put_bytes(out, text.as_bytes());
}

fn text(value: &str) -> Node {
    node_text(value.as_bytes())
}

/// The socket endpoints of a connection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Endpoints {
    pub local: String,
    pub peer: String,
}

impl Endpoints {
    pub fn from_addrs(local: SocketAddr, peer: SocketAddr) -> Self {
        Self {
            local: local.to_string(),
            peer: peer.to_string(),
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.local);
        put_string(&mut out, &self.peer);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = Input { bytes };
        let local = input.string()?;
        let peer = input.string()?;
        input.end()?;
        Ok(Self { local, peer })
    }

    pub fn node(&self) -> Node {
        Node::Object {
            members: vec![
                member(b"local", text(&self.local)),
                member(b"peer", text(&self.peer)),
            ],
        }
    }
}

/// How the peer's TLS verification came out.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PeerOutcome {
    Verified {
        protocol_version: String,
        cipher_suite: String,
    },
    Failed(String),
}

/// A TLS peer's verification: the name asked for, the trust store by its name and digest, every
/// certificate the server presented in the order it presented them, and the outcome.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeerVerification {
    pub server_name: String,
    pub trust_store_name: String,
    pub trust_store_digest: [u8; 32],
    pub presented_chain_der: Vec<Vec<u8>>,
    pub outcome: PeerOutcome,
}

impl PeerVerification {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.server_name);
        put_string(&mut out, &self.trust_store_name);
        out.extend_from_slice(&self.trust_store_digest);
        put_length(&mut out, self.presented_chain_der.len());
        for certificate in &self.presented_chain_der {
            put_bytes(&mut out, certificate);
        }
        match &self.outcome {
            PeerOutcome::Verified {
                protocol_version,
                cipher_suite,
            } => {
                out.push(0);
                put_string(&mut out, protocol_version);
                put_string(&mut out, cipher_suite);
            }
            PeerOutcome::Failed(reason) => {
                out.push(1);
                put_string(&mut out, reason);
            }
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = Input { bytes };
        let server_name = input.string()?;
        let trust_store_name = input.string()?;
        let mut trust_store_digest = [0u8; 32];
        trust_store_digest.copy_from_slice(input.take(32)?);
        let count = input.length()?;
        let mut presented_chain_der = Vec::new();
        for _ in 0..count {
            presented_chain_der.push(input.bytes()?);
        }
        let outcome = match input.byte()? {
            0 => PeerOutcome::Verified {
                protocol_version: input.string()?,
                cipher_suite: input.string()?,
            },
            1 => PeerOutcome::Failed(input.string()?),
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(Self {
            server_name,
            trust_store_name,
            trust_store_digest,
            presented_chain_der,
            outcome,
        })
    }

    pub fn node(&self) -> Node {
        let outcome = match &self.outcome {
            PeerOutcome::Verified {
                protocol_version,
                cipher_suite,
            } => Node::Object {
                members: vec![
                    member(b"verified", node_flag(true)),
                    member(b"protocolVersion", text(protocol_version)),
                    member(b"cipherSuite", text(cipher_suite)),
                ],
            },
            PeerOutcome::Failed(reason) => Node::Object {
                members: vec![
                    member(b"verified", node_flag(false)),
                    member(b"reason", text(reason)),
                ],
            },
        };
        Node::Object {
            members: vec![
                member(b"serverName", text(&self.server_name)),
                member(b"trustStore", text(&self.trust_store_name)),
                member(b"trustStoreDigest", node_text(&self.trust_store_digest)),
                member(
                    b"presentedChain",
                    Node::Array {
                        items: self
                            .presented_chain_der
                            .iter()
                            .map(|certificate| node_text(certificate))
                            .collect(),
                    },
                ),
                member(b"outcome", outcome),
            ],
        }
    }
}

/// A unit a transport found was not of its own grammar, or that ended before it was whole: the
/// transport's words for it, and the bytes it observed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartialUnit {
    pub reason: String,
    pub observed: Vec<u8>,
}

impl PartialUnit {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.reason);
        put_bytes(&mut out, &self.observed);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = Input { bytes };
        let reason = input.string()?;
        let observed = input.bytes()?;
        input.end()?;
        Ok(Self { reason, observed })
    }

    pub fn node(&self) -> Node {
        Node::Object {
            members: vec![
                member(b"reason", text(&self.reason)),
                member(b"observed", node_text(&self.observed)),
            ],
        }
    }
}

/// One moment on the writing host's two clocks, as a transport's own frame states it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Instant {
    pub wall_ns: u64,
    pub monotonic_ns: u64,
}

impl Instant {
    fn node(self) -> Node {
        Node::Object {
            members: vec![
                member(b"wallNs", node_num(self.wall_ns)),
                member(b"monotonicNs", node_num(self.monotonic_ns)),
            ],
        }
    }
}

/// An interval in which a stream's reads found bytes already waiting in its transport's buffer
/// or its socket's receive queue, so the receipt stamps of the units read in it are later than
/// their bytes' arrival. It is a frame of the stream it measures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BacklogInterval {
    pub from: Instant,
    pub to: Instant,
    pub reads_with_pending: u64,
    pub max_pending_bytes: u64,
}

impl BacklogInterval {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(52);
        out.extend_from_slice(&self.from.wall_ns.to_le_bytes());
        out.extend_from_slice(&self.from.monotonic_ns.to_le_bytes());
        out.extend_from_slice(&self.to.wall_ns.to_le_bytes());
        out.extend_from_slice(&self.to.monotonic_ns.to_le_bytes());
        put_varint(&mut out, self.reads_with_pending);
        put_varint(&mut out, self.max_pending_bytes);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = Input { bytes };
        let from = Instant {
            wall_ns: input.u64_le()?,
            monotonic_ns: input.u64_le()?,
        };
        let to = Instant {
            wall_ns: input.u64_le()?,
            monotonic_ns: input.u64_le()?,
        };
        let reads_with_pending = input.varint()?;
        let max_pending_bytes = input.varint()?;
        input.end()?;
        Ok(Self {
            from,
            to,
            reads_with_pending,
            max_pending_bytes,
        })
    }

    pub fn node(&self) -> Node {
        Node::Object {
            members: vec![
                member(b"from", self.from.node()),
                member(b"to", self.to.node()),
                member(b"readsWithPending", node_num(self.reads_with_pending)),
                member(b"maxPendingBytes", node_num(self.max_pending_bytes)),
            ],
        }
    }
}

/// How an HTTP/1.1 response's body ended (RFC 9112 section 6.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BodyEnd {
    /// The `Content-Length` it stated arrived.
    StatedLength(u64),
    /// The last chunk and its trailer section arrived.
    FinalChunk { total_bytes: u64, trailers: Vec<u8> },
    /// The connection closed, which is how a body with neither ends.
    ConnectionClose { total_bytes: u64 },
    /// The response has no body by rule (a `HEAD`, a 1xx, 204 or 304).
    NoBody,
}

impl BodyEnd {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            BodyEnd::StatedLength(length) => {
                out.push(0);
                put_varint(&mut out, *length);
            }
            BodyEnd::FinalChunk {
                total_bytes,
                trailers,
            } => {
                out.push(1);
                put_varint(&mut out, *total_bytes);
                put_bytes(&mut out, trailers);
            }
            BodyEnd::ConnectionClose { total_bytes } => {
                out.push(2);
                put_varint(&mut out, *total_bytes);
            }
            BodyEnd::NoBody => out.push(3),
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = Input { bytes };
        let end = match input.byte()? {
            0 => BodyEnd::StatedLength(input.varint()?),
            1 => BodyEnd::FinalChunk {
                total_bytes: input.varint()?,
                trailers: input.bytes()?,
            },
            2 => BodyEnd::ConnectionClose {
                total_bytes: input.varint()?,
            },
            3 => BodyEnd::NoBody,
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(end)
    }

    pub fn node(&self) -> Node {
        let (how, total, trailers) = match self {
            BodyEnd::StatedLength(length) => ("statedLength", Some(*length), None),
            BodyEnd::FinalChunk {
                total_bytes,
                trailers,
            } => ("finalChunk", Some(*total_bytes), Some(trailers)),
            BodyEnd::ConnectionClose { total_bytes } => {
                ("connectionClose", Some(*total_bytes), None)
            }
            BodyEnd::NoBody => ("noBody", None, None),
        };
        let mut members = vec![member(b"how", text(how))];
        if let Some(total) = total {
            members.push(member(b"totalBytes", node_num(total)));
        }
        if let Some(trailers) = trailers {
            members.push(member(b"trailers", node_text(trailers)));
        }
        Node::Object { members }
    }
}

/// How an FTP data transfer ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransferEnd {
    /// The data connection reached its end, and the control connection's reply was positive
    /// completion (`226` or `250`).
    Completed { total_bytes: u64, reply_code: u16 },
    /// The data connection reached its end, and the control connection's reply was another.
    NotCompleted { total_bytes: u64, reply_code: u16 },
    /// The data connection failed before its end, in the transport's words.
    Interrupted { total_bytes: u64, reason: String },
}

impl TransferEnd {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            TransferEnd::Completed {
                total_bytes,
                reply_code,
            } => {
                out.push(0);
                put_varint(&mut out, *total_bytes);
                put_varint(&mut out, u64::from(*reply_code));
            }
            TransferEnd::NotCompleted {
                total_bytes,
                reply_code,
            } => {
                out.push(1);
                put_varint(&mut out, *total_bytes);
                put_varint(&mut out, u64::from(*reply_code));
            }
            TransferEnd::Interrupted {
                total_bytes,
                reason,
            } => {
                out.push(2);
                put_varint(&mut out, *total_bytes);
                put_string(&mut out, reason);
            }
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = Input { bytes };
        let reply = |input: &mut Input<'_>| -> Result<u16, Fault> {
            u16::try_from(input.varint()?).map_err(|_| Fault::Varint)
        };
        let end = match input.byte()? {
            0 => TransferEnd::Completed {
                total_bytes: input.varint()?,
                reply_code: reply(&mut input)?,
            },
            1 => TransferEnd::NotCompleted {
                total_bytes: input.varint()?,
                reply_code: reply(&mut input)?,
            },
            2 => TransferEnd::Interrupted {
                total_bytes: input.varint()?,
                reason: input.string()?,
            },
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(end)
    }

    pub fn node(&self) -> Node {
        match self {
            TransferEnd::Completed {
                total_bytes,
                reply_code,
            } => Node::Object {
                members: vec![
                    member(b"how", text("completed")),
                    member(b"totalBytes", node_num(*total_bytes)),
                    member(b"replyCode", node_num(*reply_code)),
                ],
            },
            TransferEnd::NotCompleted {
                total_bytes,
                reply_code,
            } => Node::Object {
                members: vec![
                    member(b"how", text("notCompleted")),
                    member(b"totalBytes", node_num(*total_bytes)),
                    member(b"replyCode", node_num(*reply_code)),
                ],
            },
            TransferEnd::Interrupted {
                total_bytes,
                reason,
            } => Node::Object {
                members: vec![
                    member(b"how", text("interrupted")),
                    member(b"totalBytes", node_num(*total_bytes)),
                    member(b"reason", text(reason)),
                ],
            },
        }
    }
}

/// The tree of a transport's own frame of a form, or how its bytes are not of it.
pub(crate) fn form_node<T>(
    part: &'static str,
    decoded: Result<T, Fault>,
    node: impl FnOnce(&T) -> Node,
) -> Result<Node, Refusal> {
    match decoded {
        Ok(value) => Ok(node(&value)),
        Err(fault) => Err(fault.refusal(part)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_form_is_read_back_as_written_and_ends_where_it_ends() {
        let endpoints = Endpoints {
            local: "127.0.0.1:1".to_owned(),
            peer: "127.0.0.1:2".to_owned(),
        };
        assert_eq!(
            Endpoints::decode(&endpoints.encode()),
            Ok(endpoints.clone())
        );
        let peer = PeerVerification {
            server_name: "example".to_owned(),
            trust_store_name: "roots".to_owned(),
            trust_store_digest: [7; 32],
            presented_chain_der: vec![vec![1, 2], Vec::new()],
            outcome: PeerOutcome::Failed("expired".to_owned()),
        };
        assert_eq!(PeerVerification::decode(&peer.encode()), Ok(peer));
        let partial = PartialUnit {
            reason: "eof".to_owned(),
            observed: vec![0, 255],
        };
        assert_eq!(PartialUnit::decode(&partial.encode()), Ok(partial));
        let backlog = BacklogInterval {
            from: Instant {
                wall_ns: u64::MAX,
                monotonic_ns: 1,
            },
            to: Instant {
                wall_ns: 2,
                monotonic_ns: 3,
            },
            reads_with_pending: 300,
            max_pending_bytes: u64::MAX,
        };
        assert_eq!(BacklogInterval::decode(&backlog.encode()), Ok(backlog));
        for end in [
            BodyEnd::StatedLength(5),
            BodyEnd::FinalChunk {
                total_bytes: 9,
                trailers: b"x: y\r\n".to_vec(),
            },
            BodyEnd::ConnectionClose { total_bytes: 0 },
            BodyEnd::NoBody,
        ] {
            assert_eq!(BodyEnd::decode(&end.encode()), Ok(end));
        }
        for end in [
            TransferEnd::Completed {
                total_bytes: 1,
                reply_code: 226,
            },
            TransferEnd::NotCompleted {
                total_bytes: 1,
                reply_code: 451,
            },
            TransferEnd::Interrupted {
                total_bytes: 1,
                reason: "reset".to_owned(),
            },
        ] {
            assert_eq!(TransferEnd::decode(&end.encode()), Ok(end));
        }
        let mut long = endpoints.encode();
        long.push(0);
        assert_eq!(Endpoints::decode(&long), Err(Fault::Long));
        assert_eq!(BodyEnd::decode(&[4]), Err(Fault::Tag(4)));
        assert_eq!(BodyEnd::decode(&[0]), Err(Fault::Short));
    }

    /// A varint is little-endian groups of seven bits, and one past 64 bits is refused.
    #[test]
    fn a_varint_holds_64_bits_and_no_more() {
        for value in [0, 1, 127, 128, 300, u64::MAX] {
            let mut out = Vec::new();
            put_varint(&mut out, value);
            let mut input = Input { bytes: &out };
            assert_eq!(input.varint(), Ok(value));
            assert_eq!(input.end(), Ok(()));
        }
        let mut too_long = vec![0xff; 9];
        too_long.push(0x02);
        assert_eq!(Input { bytes: &too_long }.varint(), Err(Fault::Varint));
    }
}
