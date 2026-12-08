//! The WebSocket Protocol (RFC 6455), over TLS, with no extensions offered.
//!
//! # Capture boundary and frame kinds
//!
//! Transport name: [`TRANSPORT`] (`"The WebSocket Protocol (RFC 6455), over TLS"`).
//! Every unit is stamped at completion and handed to [`tape::receipt::Stream`] before returning
//! to the caller:
//!
//! - `0` ([`KIND_ADDRESSES`], `Received`): [`crate::encoding::Endpoints`] local & peer socket addrs.
//! - `1` ([`KIND_PEER_VERIFICATION`], `Received`): [`crate::encoding::PeerVerification`] (recorded
//!   even when verification fails).
//! - `2` ([`KIND_UPGRADE_REQUEST`], `Sent`): authorized raw HTTP/1.1 upgrade request (secret
//!   headers replaced by [`crate::auth::RedactedCredential::authorized_marker`]).
//! - `3` ([`KIND_UPGRADE_RESPONSE`], `Received`): raw HTTP/1.1 upgrade response with sensitive
//!   response headers redacted.
//! - `4` ([`KIND_TEXT`], `Received` / `Sent`): reassembled UTF-8 text message payload.
//! - `5` ([`KIND_BINARY`], `Received` / `Sent`): reassembled binary message payload.
//! - `6` ([`KIND_PING`], `Received` / `Sent`): Ping control frame payload (`<= 125` bytes).
//! - `7` ([`KIND_PONG`], `Received` / `Sent`): Pong control frame payload (`<= 125` bytes).
//! - `8` ([`KIND_CLOSE`], `Received` / `Sent`): Close control frame payload (`0` or `2..=125` bytes).
//! - `9` ([`KIND_PARTIAL_OR_MALFORMED`], `Received`): [`crate::encoding::PartialUnit`] recording
//!   exact observed bytes and fault reason on truncated/malformed frames, invalid UTF-8, protocol
//!   violations, or mid-message disconnects.
//!
//! Control frames interleaved inside a fragmented data message are stamped, recorded, and
//! delivered in completion order immediately, without disturbing reassembly of the surrounding
//! fragmented message. Backlog intervals where unread bytes remain pending in the userspace
//! buffer or kernel socket queue (`FIONREAD`) are reported on [`crate::encoding::BACKLOG_CHANNEL`].

use std::fmt;
use std::io::{self, Read as _, Write as _};
use std::net::TcpStream;
use std::time::Duration;

use base64::Engine as _;
use rustls::{ClientConnection, StreamOwned};
use tape::receipt::{Clock, Receipt, Shut, Stream};
use tape::record::{Frame, Seq, Stamp, StreamId, Why};

use crate::auth::{redact_response_head, Header};
use crate::backlog::{socket_pending_bytes, BacklogTracker};
use crate::encoding::{Endpoints, PartialUnit, PeerVerification};
use crate::http1::find_header_end;
use crate::poll::{Ready, WakeablePoll};
use crate::tls::{connect_tls, TrustStore};

pub const TRANSPORT: &str = "The WebSocket Protocol (RFC 6455), over TLS";

pub const KIND_ADDRESSES: u8 = 0;
pub const KIND_PEER_VERIFICATION: u8 = 1;
pub const KIND_UPGRADE_REQUEST: u8 = 2;
pub const KIND_UPGRADE_RESPONSE: u8 = 3;
pub const KIND_TEXT: u8 = 4;
pub const KIND_BINARY: u8 = 5;
pub const KIND_PING: u8 = 6;
pub const KIND_PONG: u8 = 7;
pub const KIND_CLOSE: u8 = 8;
pub const KIND_PARTIAL_OR_MALFORMED: u8 = 9;

const WS_GUID: &[u8] = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11";
pub const DEFAULT_MAX_UPGRADE_HEAD_BYTES: usize = 32 * 1024;

/// Outbound WebSocket payload produced by a move-consumed [`AuthorizedMessage`] witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OutboundMessage {
    /// Standard unredacted frame (wire bytes == tape bytes).
    Plain(Message),
    /// UTF-8 text frame whose wire payload contains a credential (e.g. a CDP WebSocket JWT) while
    /// ONLY `tape_text` is recorded on the tape.
    RedactedText {
        wire_text: String,
        tape_text: String,
    },
}

/// Transport-layer RFC 6455 control frame (`Ping`, `Pong`, `Close`) carrying no application data.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ControlFrame {
    Ping(Vec<u8>),
    Pong(Vec<u8>),
    Close(Vec<u8>),
}

/// Move-consumed authorization witness for outbound WebSocket application frames.
pub trait AuthorizedMessage {
    type Rejection: Into<String>;

    /// Consume the authorization token at `gate_at` and yield the [`OutboundMessage`] to transmit.
    fn materialize_at(self, gate_at: Stamp) -> Result<OutboundMessage, Self::Rejection>;
}

/// Checked WebSocket send fault separating pre-wire refusals from post-write-entry socket errors.
#[derive(Debug)]
pub enum SendError {
    BeforeWire(Error),
    AfterWrite {
        stream_id: Option<StreamId>,
        sent_seq: Option<Seq>,
        cause: Error,
    },
}

impl fmt::Display for SendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SendError::BeforeWire(err) => write!(f, "ws send refused before wire: {err}"),
            SendError::AfterWrite {
                stream_id,
                sent_seq,
                cause,
            } => write!(
                f,
                "ws send fault after write entry (stream={stream_id:?}, sent_seq={sent_seq:?}): {cause}"
            ),
        }
    }
}

impl std::error::Error for SendError {}

/// A completed WebSocket unit delivered in completion order after being recorded on the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Message {
    Text(String),
    Binary(Vec<u8>),
    Ping(Vec<u8>),
    Pong(Vec<u8>),
    Close(Vec<u8>),
}

/// One completed inbound read event with its completion stamp.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Delivered {
    pub at: Stamp,
    pub message: Message,
}

/// Retention choice evaluated before a data unit's full payload is written to the tape.
/// Control frames (`Ping`, `Pong`, `Close`) and malformed/partial units are always kept.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FilterDecision {
    Keep,
    PassOver,
}

/// Result of [`Connection::recv_filtered`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FilteredDelivery {
    Kept(Delivered),
    PassedOver { at: Stamp, bytes_len: usize },
}

#[derive(Debug)]
pub enum Error {
    Tape(Shut),
    Connect(String),
    Upgrade(String),
    Io(io::Error),
    Protocol(String),
    Closed,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Tape(shut) => write!(f, "tape shut: {shut}"),
            Error::Connect(msg) => write!(f, "ws connect failed: {msg}"),
            Error::Upgrade(msg) => write!(f, "ws upgrade rejected: {msg}"),
            Error::Io(err) => write!(f, "ws io error: {err}"),
            Error::Protocol(msg) => write!(f, "ws protocol fault: {msg}"),
            Error::Closed => write!(f, "ws stream closed cleanly by peer"),
        }
    }
}

impl std::error::Error for Error {}

impl From<Shut> for Error {
    fn from(value: Shut) -> Self {
        Error::Tape(value)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FragKind {
    Text,
    Binary,
}

/// An open RFC 6455 WebSocket-over-TLS stream bound to its [`tape::receipt::Stream`].
pub struct Connection {
    tls: StreamOwned<ClientConnection, TcpStream>,
    receipt: Receipt,
    stream: Option<Stream>,
    backlog: BacklogTracker,
    clock: Clock,
    buf: Vec<u8>,
    pos: usize,
    frag: Option<(FragKind, Vec<u8>)>,
    max_message_bytes: usize,
    max_upgrade_head_bytes: usize,
    endpoints: Endpoints,
    peer_verification: PeerVerification,
    last_sent_seq: Option<Seq>,
    last_received_seq: Option<Seq>,
    last_ended_seq: Option<Seq>,
    negotiated_protocol: Option<String>,
}

impl Connection {
    /// Open a TLS WebSocket connection and complete the RFC 6455 upgrade handshake (offering no
    /// extensions or subprotocols). Records addresses, peer verification, redacted upgrade request,
    /// and upgrade response onto `receipt`.
    #[allow(clippy::too_many_arguments)]
    pub fn connect(
        receipt: &Receipt,
        origin: &str,
        channel: &str,
        endpoint_label: &str,
        connect_addr: &str,
        server_name: &str,
        host_header: &str,
        target: &str,
        extra_headers: &[Header],
        trust: &TrustStore,
        connect_timeout: Duration,
        max_message_bytes: usize,
        clock: Clock,
    ) -> Result<Self, Error> {
        Self::connect_with_subprotocols(
            receipt,
            origin,
            channel,
            endpoint_label,
            connect_addr,
            server_name,
            host_header,
            target,
            extra_headers,
            &[],
            trust,
            connect_timeout,
            max_message_bytes,
            clock,
        )
    }

    /// Open a TLS WebSocket connection offering optional RFC 6455 `Sec-WebSocket-Protocol` tokens
    /// (e.g. `["kalshi.predictions.sbe.v1"]`) and validating that any echoed subprotocol matches
    /// an offered token.
    #[allow(clippy::too_many_arguments)]
    pub fn connect_with_subprotocols(
        receipt: &Receipt,
        origin: &str,
        channel: &str,
        endpoint_label: &str,
        connect_addr: &str,
        server_name: &str,
        host_header: &str,
        target: &str,
        extra_headers: &[Header],
        subprotocols: &[&str],
        trust: &TrustStore,
        connect_timeout: Duration,
        max_message_bytes: usize,
        clock: Clock,
    ) -> Result<Self, Error> {
        Self::connect_with_limits(
            receipt,
            origin,
            channel,
            endpoint_label,
            connect_addr,
            server_name,
            host_header,
            target,
            extra_headers,
            subprotocols,
            trust,
            connect_timeout,
            max_message_bytes,
            DEFAULT_MAX_UPGRADE_HEAD_BYTES,
            clock,
        )
    }

    /// Open a TLS WebSocket connection with explicit subprotocols and configurable upgrade header
    /// byte bound (zero hardcoded transport ceilings).
    #[allow(clippy::too_many_arguments)]
    pub fn connect_with_limits(
        receipt: &Receipt,
        origin: &str,
        channel: &str,
        endpoint_label: &str,
        connect_addr: &str,
        server_name: &str,
        host_header: &str,
        target: &str,
        extra_headers: &[Header],
        subprotocols: &[&str],
        trust: &TrustStore,
        connect_timeout: Duration,
        max_message_bytes: usize,
        max_upgrade_head_bytes: usize,
        clock: Clock,
    ) -> Result<Self, Error> {
        let stream = receipt.open(origin, channel, TRANSPORT, endpoint_label, clock())?;
        let conn = match connect_tls(connect_addr, server_name, trust, connect_timeout) {
            Ok(conn) => conn,
            Err(err) => {
                if let Some(endpoints) = err.endpoints {
                    let _ = stream.received(
                        Frame {
                            kind: KIND_ADDRESSES,
                            bytes: endpoints.encode(),
                        },
                        clock(),
                    );
                }
                if let Some(peer) = err.peer_verification {
                    let _ = stream.received(
                        Frame {
                            kind: KIND_PEER_VERIFICATION,
                            bytes: peer.encode(),
                        },
                        clock(),
                    );
                }
                let _ = stream.end(Why::Failed(err.message.clone()), clock());
                return Err(Error::Connect(err.message));
            }
        };

        stream.received(
            Frame {
                kind: KIND_ADDRESSES,
                bytes: conn.endpoints.encode(),
            },
            clock(),
        )?;
        stream.received(
            Frame {
                kind: KIND_PEER_VERIFICATION,
                bytes: conn.peer_verification.encode(),
            },
            clock(),
        )?;

        let mut key_raw = [0u8; 16];
        if let Err(err) = getrandom::fill(&mut key_raw) {
            let msg = format!("getrandom ws key: {err}");
            let _ = stream.end(Why::Failed(msg.clone()), clock());
            return Err(Error::Connect(msg));
        }
        let ws_key = base64::engine::general_purpose::STANDARD.encode(key_raw);
        let expected_accept = compute_accept_key(&ws_key);

        let (wire_req, tape_req) =
            build_upgrade_request(host_header, target, &ws_key, extra_headers, subprotocols);
        let stream_id = stream.name();
        let mut ws = Self {
            tls: conn.stream,
            receipt: receipt.clone(),
            stream: Some(stream),
            backlog: BacklogTracker::new(stream_id),
            clock,
            buf: Vec::with_capacity(64 * 1024),
            pos: 0,
            frag: None,
            max_message_bytes,
            max_upgrade_head_bytes,
            endpoints: conn.endpoints,
            peer_verification: conn.peer_verification,
            last_sent_seq: None,
            last_received_seq: None,
            last_ended_seq: None,
            negotiated_protocol: None,
        };

        if let Err(err) = ws.tls.write_all(&wire_req).and_then(|()| ws.tls.flush()) {
            let msg = format!("ws upgrade write: {err}");
            ws.finish_stream(Why::Failed(msg.clone()))?;
            return Err(Error::Io(err));
        }
        ws.record_sent(KIND_UPGRADE_REQUEST, tape_req, (ws.clock)())?;

        // Read upgrade HTTP response head.
        let resp_raw = match ws.read_upgrade_head() {
            Ok(bytes) => bytes,
            Err((reason, observed)) => {
                ws.record_partial(&reason, observed)?;
                ws.finish_stream(Why::Failed(reason.clone()))?;
                return Err(Error::Upgrade(reason));
            }
        };
        ws.record_received(
            KIND_UPGRADE_RESPONSE,
            redact_response_head(&resp_raw),
            (ws.clock)(),
        )?;

        match validate_upgrade_response(&resp_raw, &expected_accept, subprotocols) {
            Ok(negotiated) => {
                ws.negotiated_protocol = negotiated;
            }
            Err(reason) => {
                ws.record_partial(&reason, resp_raw)?;
                ws.finish_stream(Why::Failed(reason.clone()))?;
                return Err(Error::Upgrade(reason));
            }
        }

        Ok(ws)
    }

    pub fn endpoints(&self) -> &Endpoints {
        &self.endpoints
    }

    pub fn peer_verification(&self) -> &PeerVerification {
        &self.peer_verification
    }

    pub fn stream_id(&self) -> Option<StreamId> {
        self.stream.as_ref().map(Stream::name)
    }

    pub fn last_sent_seq(&self) -> Option<Seq> {
        self.last_sent_seq
    }

    pub fn last_received_seq(&self) -> Option<Seq> {
        self.last_received_seq
    }

    pub fn last_ended_seq(&self) -> Option<Seq> {
        self.last_ended_seq
    }

    /// The `Sec-WebSocket-Protocol` token negotiated during the upgrade handshake, if any.
    pub fn negotiated_protocol(&self) -> Option<&str> {
        self.negotiated_protocol.as_deref()
    }

    /// Wait until either decrypted/buffered bytes are already ready, the socket is readable or
    /// errored, the supervisor wakes us, or `timeout` elapses.
    pub fn wait(&self, poll: &WakeablePoll, timeout: Option<Duration>) -> io::Result<Ready> {
        if !self.available().is_empty() {
            return Ok(Ready {
                socket_readable: true,
                socket_hangup_or_err: false,
                woken: false,
            });
        }
        poll.wait(&self.tls.sock, timeout)
    }

    /// Send one WebSocket frame consuming a single-use [`AuthorizedMessage`] witness immediately
    /// before socket `write_all`, recording the unmasked (or redacted) frame on write entry and
    /// separating pre-wire refusals (`SendError::BeforeWire`) from post-write faults
    /// (`SendError::AfterWrite`).
    ///
    /// This is the sole outbound application-data transmission method on [`Connection`].
    pub fn send_authorized<A>(&mut self, auth: A) -> Result<(Seq, Stamp), SendError>
    where
        A: AuthorizedMessage,
    {
        let Some(stream_id) = self.stream_id() else {
            return Err(SendError::BeforeWire(Error::Closed));
        };
        let gate_at = (self.clock)();
        let outbound = match auth.materialize_at(gate_at) {
            Ok(msg) => msg,
            Err(rejection) => {
                return Err(SendError::BeforeWire(Error::Protocol(rejection.into())));
            }
        };
        let (opcode, kind, wire_payload, tape_payload): (u8, u8, Vec<u8>, Vec<u8>) = match outbound
        {
            OutboundMessage::Plain(Message::Text(text)) => {
                let bytes = text.into_bytes();
                (0x1, KIND_TEXT, bytes.clone(), bytes)
            }
            OutboundMessage::Plain(Message::Binary(bytes)) => {
                (0x2, KIND_BINARY, bytes.clone(), bytes)
            }
            OutboundMessage::Plain(Message::Ping(bytes)) => {
                if bytes.len() > 125 {
                    return Err(SendError::BeforeWire(Error::Protocol(
                        "ping payload exceeds 125 bytes".to_owned(),
                    )));
                }
                (0x9, KIND_PING, bytes.clone(), bytes)
            }
            OutboundMessage::Plain(Message::Pong(bytes)) => {
                if bytes.len() > 125 {
                    return Err(SendError::BeforeWire(Error::Protocol(
                        "pong payload exceeds 125 bytes".to_owned(),
                    )));
                }
                (0xA, KIND_PONG, bytes.clone(), bytes)
            }
            OutboundMessage::Plain(Message::Close(bytes)) => {
                if bytes.len() > 125 || bytes.len() == 1 {
                    return Err(SendError::BeforeWire(Error::Protocol(
                        "invalid close payload length".to_owned(),
                    )));
                }
                (0x8, KIND_CLOSE, bytes.clone(), bytes)
            }
            OutboundMessage::RedactedText {
                wire_text,
                tape_text,
            } => (
                0x1,
                KIND_TEXT,
                wire_text.into_bytes(),
                tape_text.into_bytes(),
            ),
        };

        let mut mask = [0u8; 4];
        if let Err(err) = getrandom::fill(&mut mask) {
            return Err(SendError::BeforeWire(Error::Protocol(format!(
                "getrandom mask: {err}"
            ))));
        }
        let encoded = encode_client_frame(opcode, &wire_payload, mask);
        let at = (self.clock)();
        if let Err(shut) = self.record_sent(kind, tape_payload, at) {
            return Err(SendError::BeforeWire(Error::Tape(shut)));
        }
        let sent_seq = self.last_sent_seq;
        if let Err(err) = self.tls.write_all(&encoded).and_then(|()| self.tls.flush()) {
            let msg = format!("ws write: {err}");
            let _ = self.finish_stream(Why::Failed(msg));
            return Err(SendError::AfterWrite {
                stream_id: Some(stream_id),
                sent_seq,
                cause: Error::Io(err),
            });
        }
        let seq = sent_seq.expect("stream was verified open");
        Ok((seq, at))
    }

    /// Send one transport-layer RFC 6455 control frame (`Ping`, `Pong`, or `Close`), recording
    /// the unmasked frame bytes onto the tape. Cannot transmit application text or binary data.
    pub fn send_control(&mut self, frame: ControlFrame) -> Result<Stamp, Error> {
        let (opcode, kind, payload): (u8, u8, Vec<u8>) = match frame {
            ControlFrame::Ping(bytes) => {
                if bytes.len() > 125 {
                    return Err(Error::Protocol("ping payload exceeds 125 bytes".to_owned()));
                }
                (0x9, KIND_PING, bytes)
            }
            ControlFrame::Pong(bytes) => {
                if bytes.len() > 125 {
                    return Err(Error::Protocol("pong payload exceeds 125 bytes".to_owned()));
                }
                (0xA, KIND_PONG, bytes)
            }
            ControlFrame::Close(bytes) => {
                if bytes.len() > 125 || bytes.len() == 1 {
                    return Err(Error::Protocol("invalid close payload length".to_owned()));
                }
                (0x8, KIND_CLOSE, bytes)
            }
        };

        let mut mask = [0u8; 4];
        getrandom::fill(&mut mask)
            .map_err(|err| Error::Protocol(format!("getrandom mask: {err}")))?;
        let encoded = encode_client_frame(opcode, &payload, mask);
        if let Err(err) = self.tls.write_all(&encoded).and_then(|()| self.tls.flush()) {
            let msg = format!("ws write: {err}");
            self.finish_stream(Why::Failed(msg))?;
            return Err(Error::Io(err));
        }
        let at = (self.clock)();
        self.record_sent(kind, payload, at)?;
        Ok(at)
    }

    /// Read the next completed message or control frame in arrival order, stamping at completion
    /// and handing it to the tape BEFORE returning it.
    pub fn recv(&mut self) -> Result<Delivered, Error> {
        match self.recv_filtered(|_| FilterDecision::Keep)? {
            FilteredDelivery::Kept(delivered) => Ok(delivered),
            FilteredDelivery::PassedOver { .. } => {
                unreachable!("Keep filter never passes over a unit")
            }
        }
    }

    /// Read the next completed message or control frame, letting `decide` exclude data payloads
    /// outside a stream's retention class BEFORE writing their full bytes to the tape.
    ///
    /// Control frames (`Ping`, `Pong`, `Close`) and malformed/partial units are always kept and
    /// handed to the tape unconditionally. Kept data units are recorded BEFORE returning.
    pub fn recv_filtered<F>(&mut self, mut decide: F) -> Result<FilteredDelivery, Error>
    where
        F: FnMut(&Message) -> FilterDecision,
    {
        loop {
            let frame = match self.read_raw_frame() {
                Ok(frame) => frame,
                Err(FrameReadError::CleanEof) => {
                    if let Some((kind, partial_msg)) = self.frag.take() {
                        let reason = format!(
                            "eof mid-fragmented {:?} message ({} bytes observed)",
                            kind,
                            partial_msg.len()
                        );
                        self.record_partial(&reason, partial_msg)?;
                        self.finish_stream(Why::Failed(reason.clone()))?;
                        return Err(Error::Protocol(reason));
                    }
                    self.finish_stream(Why::Origin)?;
                    return Err(Error::Closed);
                }
                Err(FrameReadError::Partial { reason, observed }) => {
                    let mut all_obs = Vec::new();
                    if let Some((_, partial_msg)) = self.frag.take() {
                        all_obs.extend_from_slice(&partial_msg);
                    }
                    all_obs.extend_from_slice(&observed);
                    self.record_partial(&reason, all_obs)?;
                    self.finish_stream(Why::Failed(reason.clone()))?;
                    return Err(Error::Protocol(reason));
                }
                Err(FrameReadError::Io { err, observed }) => {
                    let mut all_obs = Vec::new();
                    if let Some((_, partial_msg)) = self.frag.take() {
                        all_obs.extend_from_slice(&partial_msg);
                    }
                    all_obs.extend_from_slice(&observed);
                    let reason = format!("ws read io: {err}");
                    if !all_obs.is_empty() {
                        self.record_partial(&reason, all_obs)?;
                    }
                    self.finish_stream(Why::Failed(reason))?;
                    return Err(Error::Io(err));
                }
            };

            // Validate RSV bits (no extensions negotiated) and server unmasked invariant.
            if frame.rsv != 0 {
                let reason = format!(
                    "non-zero RSV bits ({:#x}) without negotiated extension",
                    frame.rsv
                );
                self.record_partial(&reason, frame.payload)?;
                self.finish_stream(Why::Failed(reason.clone()))?;
                return Err(Error::Protocol(reason));
            }
            if frame.masked {
                let reason = "server sent masked websocket frame (RFC 6455 §5.1)".to_owned();
                self.record_partial(&reason, frame.payload)?;
                self.finish_stream(Why::Failed(reason.clone()))?;
                return Err(Error::Protocol(reason));
            }

            match frame.opcode {
                // Control frames: may arrive interleaved inside a fragmented message! Always kept.
                0x8..=0xA => {
                    if !frame.fin {
                        let reason = format!("fragmented control frame opcode {:#x}", frame.opcode);
                        self.record_partial(&reason, frame.payload)?;
                        self.finish_stream(Why::Failed(reason.clone()))?;
                        return Err(Error::Protocol(reason));
                    }
                    if frame.payload.len() > 125 {
                        let reason = format!(
                            "control frame opcode {:#x} payload {} > 125 bytes",
                            frame.opcode,
                            frame.payload.len()
                        );
                        self.record_partial(&reason, frame.payload)?;
                        self.finish_stream(Why::Failed(reason.clone()))?;
                        return Err(Error::Protocol(reason));
                    }
                    if frame.opcode == 0x8 {
                        if frame.payload.len() == 1 {
                            let reason = "close frame payload has length 1".to_owned();
                            self.record_partial(&reason, frame.payload)?;
                            self.finish_stream(Why::Failed(reason.clone()))?;
                            return Err(Error::Protocol(reason));
                        }
                        if frame.payload.len() >= 2
                            && std::str::from_utf8(&frame.payload[2..]).is_err()
                        {
                            let reason = "close frame reason is not valid UTF-8".to_owned();
                            self.record_partial(&reason, frame.payload)?;
                            self.finish_stream(Why::Failed(reason.clone()))?;
                            return Err(Error::Protocol(reason));
                        }
                    }
                    let (kind, msg) = match frame.opcode {
                        0x8 => (KIND_CLOSE, Message::Close(frame.payload.clone())),
                        0x9 => (KIND_PING, Message::Ping(frame.payload.clone())),
                        _ => (KIND_PONG, Message::Pong(frame.payload.clone())),
                    };
                    let at = (self.clock)();
                    self.record_received(kind, frame.payload, at)?;
                    self.observe_backlog(at)?;
                    return Ok(FilteredDelivery::Kept(Delivered { at, message: msg }));
                }
                // New data frame (Text or Binary).
                0x1 | 0x2 => {
                    if let Some((prev_kind, prev_buf)) = self.frag.take() {
                        let reason = format!(
                            "new data opcode {:#x} arrived before fragmented {:?} message finished",
                            frame.opcode, prev_kind
                        );
                        let mut obs = prev_buf;
                        obs.extend_from_slice(&frame.payload);
                        self.record_partial(&reason, obs)?;
                        self.finish_stream(Why::Failed(reason.clone()))?;
                        return Err(Error::Protocol(reason));
                    }
                    let fkind = if frame.opcode == 0x1 {
                        FragKind::Text
                    } else {
                        FragKind::Binary
                    };
                    if frame.fin {
                        return self.deliver_data(fkind, frame.payload, &mut decide);
                    }
                    self.frag = Some((fkind, frame.payload));
                }
                // Continuation frame.
                0x0 => {
                    let Some((fkind, mut acc)) = self.frag.take() else {
                        let reason =
                            "unexpected continuation frame without initial fragment".to_owned();
                        self.record_partial(&reason, frame.payload)?;
                        self.finish_stream(Why::Failed(reason.clone()))?;
                        return Err(Error::Protocol(reason));
                    };
                    if acc
                        .len()
                        .checked_add(frame.payload.len())
                        .is_none_or(|tot| tot > self.max_message_bytes)
                    {
                        acc.extend_from_slice(&frame.payload);
                        let reason = format!(
                            "fragmented message exceeded max_message_bytes {}",
                            self.max_message_bytes
                        );
                        self.record_partial(&reason, acc)?;
                        self.finish_stream(Why::Failed(reason.clone()))?;
                        return Err(Error::Protocol(reason));
                    }
                    acc.extend_from_slice(&frame.payload);
                    if frame.fin {
                        return self.deliver_data(fkind, acc, &mut decide);
                    }
                    self.frag = Some((fkind, acc));
                }
                other => {
                    let reason = format!("unknown websocket opcode {other:#x}");
                    self.record_partial(&reason, frame.payload)?;
                    self.finish_stream(Why::Failed(reason.clone()))?;
                    return Err(Error::Protocol(reason));
                }
            }
        }
    }

    /// End the WebSocket stream by desk rule (optionally after sending Close).
    pub fn close(mut self) -> Result<(), Shut> {
        self.finish_stream(Why::Desk)
    }

    /// End the WebSocket stream by desk rule if still open, returning the witnessed `What::Ended`
    /// sequence number (including when an earlier read/write fault already ended the stream).
    pub fn close_with_seq(mut self) -> Result<Option<Seq>, Shut> {
        self.finish_stream(Why::Desk)?;
        Ok(self.last_ended_seq)
    }

    fn deliver_data<F>(
        &mut self,
        kind: FragKind,
        bytes: Vec<u8>,
        decide: &mut F,
    ) -> Result<FilteredDelivery, Error>
    where
        F: FnMut(&Message) -> FilterDecision,
    {
        match kind {
            FragKind::Text => match String::from_utf8(bytes) {
                Ok(text) => {
                    let at = (self.clock)();
                    let bytes_len = text.len();
                    let msg = Message::Text(text);
                    match decide(&msg) {
                        FilterDecision::Keep => {
                            let payload = match &msg {
                                Message::Text(s) => s.as_bytes().to_vec(),
                                Message::Binary(_)
                                | Message::Ping(_)
                                | Message::Pong(_)
                                | Message::Close(_) => unreachable!("Text message"),
                            };
                            self.record_received(KIND_TEXT, payload, at)?;
                            self.observe_backlog(at)?;
                            Ok(FilteredDelivery::Kept(Delivered { at, message: msg }))
                        }
                        FilterDecision::PassOver => {
                            self.observe_backlog(at)?;
                            Ok(FilteredDelivery::PassedOver { at, bytes_len })
                        }
                    }
                }
                Err(err) => {
                    let reason = "websocket text message is not valid UTF-8".to_owned();
                    self.record_partial(&reason, err.into_bytes())?;
                    self.finish_stream(Why::Failed(reason.clone()))?;
                    Err(Error::Protocol(reason))
                }
            },
            FragKind::Binary => {
                let at = (self.clock)();
                let bytes_len = bytes.len();
                let msg = Message::Binary(bytes);
                match decide(&msg) {
                    FilterDecision::Keep => {
                        let payload = match &msg {
                            Message::Binary(b) => b.clone(),
                            Message::Text(_)
                            | Message::Ping(_)
                            | Message::Pong(_)
                            | Message::Close(_) => unreachable!("Binary message"),
                        };
                        self.record_received(KIND_BINARY, payload, at)?;
                        self.observe_backlog(at)?;
                        Ok(FilteredDelivery::Kept(Delivered { at, message: msg }))
                    }
                    FilterDecision::PassOver => {
                        self.observe_backlog(at)?;
                        Ok(FilteredDelivery::PassedOver { at, bytes_len })
                    }
                }
            }
        }
    }

    fn observe_backlog(&mut self, at: Stamp) -> Result<(), Shut> {
        let user_pending = u64::try_from(self.available().len()).expect("usize fits u64");
        match socket_pending_bytes(&self.tls.sock) {
            Ok(sock_pending) => {
                self.backlog
                    .observe(user_pending + sock_pending, at, &self.receipt)
            }
            Err(_) => {
                if user_pending > 0 {
                    self.backlog.observe(user_pending, at, &self.receipt)
                } else {
                    Ok(())
                }
            }
        }
    }

    fn record_sent(&mut self, kind: u8, bytes: Vec<u8>, at: Stamp) -> Result<(), Shut> {
        if let Some(stream) = &self.stream {
            let seq = stream.sent(Frame { kind, bytes }, at)?;
            self.last_sent_seq = Some(seq);
        }
        Ok(())
    }

    fn record_received(&mut self, kind: u8, bytes: Vec<u8>, at: Stamp) -> Result<(), Shut> {
        if let Some(stream) = &self.stream {
            let seq = stream.received(Frame { kind, bytes }, at)?;
            self.last_received_seq = Some(seq);
        }
        Ok(())
    }

    fn record_partial(&mut self, reason: &str, observed: Vec<u8>) -> Result<(), Shut> {
        let partial = PartialUnit {
            reason: reason.to_owned(),
            observed,
        };
        self.record_received(KIND_PARTIAL_OR_MALFORMED, partial.encode(), (self.clock)())
    }

    fn finish_stream(&mut self, why: Why) -> Result<(), Shut> {
        let at = (self.clock)();
        self.backlog.flush(at, &self.receipt)?;
        if let Some(stream) = self.stream.take() {
            let ended = stream.end(why, at)?;
            self.last_ended_seq = Some(ended);
        }
        Ok(())
    }

    fn available(&self) -> &[u8] {
        &self.buf[self.pos..]
    }

    fn consume(&mut self, n: usize) {
        self.pos += n;
        if self.pos == self.buf.len() {
            self.buf.clear();
            self.pos = 0;
        } else if self.pos >= 64 * 1024 {
            self.buf.drain(..self.pos);
            self.pos = 0;
        }
    }

    fn fill_more(&mut self) -> io::Result<usize> {
        let mut tmp = [0u8; 32 * 1024];
        loop {
            match self.tls.read(&mut tmp) {
                Ok(n) => {
                    if n > 0 {
                        self.buf.extend_from_slice(&tmp[..n]);
                    }
                    return Ok(n);
                }
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Err(err) => return Err(err),
            }
        }
    }

    fn read_upgrade_head(&mut self) -> Result<Vec<u8>, (String, Vec<u8>)> {
        loop {
            if let Some(end_idx) = find_header_end(self.available()) {
                let head = self.available()[..end_idx].to_vec();
                self.consume(end_idx);
                return Ok(head);
            }
            if self.available().len() > self.max_upgrade_head_bytes {
                let obs = self.available().to_vec();
                self.consume(obs.len());
                return Err((
                    format!(
                        "ws upgrade response exceeded {} bytes",
                        self.max_upgrade_head_bytes
                    ),
                    obs,
                ));
            }
            match self.fill_more() {
                Ok(0) => {
                    let obs = self.available().to_vec();
                    self.consume(obs.len());
                    return Err(("eof before end of ws upgrade response".to_owned(), obs));
                }
                Ok(_) => {}
                Err(err) => {
                    let obs = self.available().to_vec();
                    self.consume(obs.len());
                    return Err((format!("io during ws upgrade response: {err}"), obs));
                }
            }
        }
    }

    fn ensure_bytes(&mut self, needed: usize, header_so_far: &[u8]) -> Result<(), FrameReadError> {
        while self.available().len() < needed {
            match self.fill_more() {
                Ok(0) => {
                    if header_so_far.is_empty() && self.available().is_empty() {
                        return Err(FrameReadError::CleanEof);
                    }
                    let mut obs = header_so_far.to_vec();
                    obs.extend_from_slice(self.available());
                    self.consume(self.available().len());
                    return Err(FrameReadError::Partial {
                        reason: format!(
                            "eof mid-frame: needed {needed} bytes, observed {} bytes",
                            obs.len()
                        ),
                        observed: obs,
                    });
                }
                Ok(_) => {}
                Err(err) => {
                    let mut obs = header_so_far.to_vec();
                    obs.extend_from_slice(self.available());
                    self.consume(self.available().len());
                    return Err(FrameReadError::Io { err, observed: obs });
                }
            }
        }
        Ok(())
    }

    fn read_raw_frame(&mut self) -> Result<RawFrame, FrameReadError> {
        self.ensure_bytes(2, &[])?;
        let b0 = self.available()[0];
        let b1 = self.available()[1];
        let mut header_bytes = vec![b0, b1];
        self.consume(2);

        let fin = (b0 & 0x80) != 0;
        let rsv = (b0 >> 4) & 0x07;
        let opcode = b0 & 0x0f;
        let masked = (b1 & 0x80) != 0;
        let len7 = b1 & 0x7f;

        let payload_len_u64: u64 = if len7 < 126 {
            u64::from(len7)
        } else if len7 == 126 {
            self.ensure_bytes(2, &header_bytes)?;
            let ext = [self.available()[0], self.available()[1]];
            header_bytes.extend_from_slice(&ext);
            self.consume(2);
            u64::from(u16::from_be_bytes(ext))
        } else {
            self.ensure_bytes(8, &header_bytes)?;
            let mut ext = [0u8; 8];
            ext.copy_from_slice(&self.available()[..8]);
            header_bytes.extend_from_slice(&ext);
            self.consume(8);
            let n = u64::from_be_bytes(ext);
            if (n & (1u64 << 63)) != 0 {
                return Err(FrameReadError::Partial {
                    reason: "64-bit websocket payload length has high bit set (RFC 6455 §5.2)"
                        .to_owned(),
                    observed: header_bytes,
                });
            }
            n
        };

        let mask_key = if masked {
            self.ensure_bytes(4, &header_bytes)?;
            let mut mk = [0u8; 4];
            mk.copy_from_slice(&self.available()[..4]);
            header_bytes.extend_from_slice(&mk);
            self.consume(4);
            Some(mk)
        } else {
            None
        };

        let max_u64 = u64::try_from(self.max_message_bytes).expect("usize fits u64");
        if payload_len_u64 > max_u64 {
            return Err(FrameReadError::Partial {
                reason: format!(
                    "websocket frame payload {payload_len_u64} exceeds max_message_bytes {max_u64}"
                ),
                observed: header_bytes,
            });
        }
        let payload_len = usize::try_from(payload_len_u64).expect("checked <= max_message_bytes");
        let mut payload = Vec::with_capacity(payload_len.min(64 * 1024));
        while payload.len() < payload_len {
            if self.available().is_empty() {
                match self.fill_more() {
                    Ok(0) => {
                        let mut obs = header_bytes;
                        obs.extend_from_slice(&payload);
                        return Err(FrameReadError::Partial {
                            reason: format!(
                                "eof mid-frame payload: got {} of {payload_len} bytes",
                                payload.len()
                            ),
                            observed: obs,
                        });
                    }
                    Ok(_) => {}
                    Err(err) => {
                        let mut obs = header_bytes;
                        obs.extend_from_slice(&payload);
                        return Err(FrameReadError::Io { err, observed: obs });
                    }
                }
            }
            let need = payload_len - payload.len();
            let take = need.min(self.available().len());
            payload.extend_from_slice(&self.available()[..take]);
            self.consume(take);
        }
        if let Some(mk) = mask_key {
            for (idx, byte) in payload.iter_mut().enumerate() {
                *byte ^= mk[idx & 3];
            }
        }
        Ok(RawFrame {
            fin,
            rsv,
            opcode,
            masked,
            payload,
        })
    }
}

struct RawFrame {
    fin: bool,
    rsv: u8,
    opcode: u8,
    masked: bool,
    payload: Vec<u8>,
}

enum FrameReadError {
    CleanEof,
    Partial { reason: String, observed: Vec<u8> },
    Io { err: io::Error, observed: Vec<u8> },
}

fn encode_client_frame(opcode: u8, payload: &[u8], mask: [u8; 4]) -> Vec<u8> {
    let mut out = Vec::with_capacity(14 + payload.len());
    out.push(0x80 | (opcode & 0x0f));
    let len = payload.len();
    if len < 126 {
        let len_u8 = u8::try_from(len).expect("len < 126 fits u8");
        out.push(0x80 | len_u8);
    } else if len <= usize::from(u16::MAX) {
        out.push(0x80 | 126);
        let len_u16 = u16::try_from(len).expect("len <= u16::MAX");
        out.extend_from_slice(&len_u16.to_be_bytes());
    } else {
        out.push(0x80 | 127);
        let len_u64 = u64::try_from(len).expect("usize fits u64");
        out.extend_from_slice(&len_u64.to_be_bytes());
    }
    out.extend_from_slice(&mask);
    for (idx, byte) in payload.iter().enumerate() {
        out.push(*byte ^ mask[idx & 3]);
    }
    out
}

fn build_upgrade_request(
    host_header: &str,
    target: &str,
    ws_key: &str,
    extra_headers: &[Header],
    subprotocols: &[&str],
) -> (Vec<u8>, Vec<u8>) {
    let mut wire = Vec::new();
    let mut tape = Vec::new();
    let base = format!(
        "GET {target} HTTP/1.1\r\n\
         Host: {host_header}\r\n\
         Upgrade: websocket\r\n\
         Connection: Upgrade\r\n\
         Sec-WebSocket-Key: {ws_key}\r\n\
         Sec-WebSocket-Version: 13\r\n"
    );
    wire.extend_from_slice(base.as_bytes());
    tape.extend_from_slice(base.as_bytes());
    if !subprotocols.is_empty() {
        let joined = subprotocols.join(", ");
        let proto_line = format!("Sec-WebSocket-Protocol: {joined}\r\n");
        wire.extend_from_slice(proto_line.as_bytes());
        tape.extend_from_slice(proto_line.as_bytes());
    }
    for h in extra_headers {
        let wline = format!("{}: {}\r\n", h.name, h.wire_value());
        let tline = format!("{}: {}\r\n", h.name, h.tape_value());
        wire.extend_from_slice(wline.as_bytes());
        tape.extend_from_slice(tline.as_bytes());
    }
    wire.extend_from_slice(b"\r\n");
    tape.extend_from_slice(b"\r\n");
    (wire, tape)
}

fn validate_upgrade_response(
    raw: &[u8],
    expected_accept: &str,
    offered_subprotocols: &[&str],
) -> Result<Option<String>, String> {
    let max_cap = (raw.len() / 2).max(64);
    let mut cap = 64usize;
    loop {
        let mut headers_buf = vec![httparse::EMPTY_HEADER; cap];
        let mut resp = httparse::Response::new(&mut headers_buf);
        match resp.parse(raw) {
            Ok(httparse::Status::Complete(_)) => {
                if resp.code != Some(101) {
                    return Err(format!("expected HTTP 101, got {:?}", resp.code));
                }
                let mut upgrade_ok = false;
                let mut conn_ok = false;
                let mut accept_ok = false;
                let mut negotiated_protocol: Option<String> = None;
                for h in resp.headers {
                    let val = std::str::from_utf8(h.value)
                        .map_err(|_| format!("non-utf8 upgrade header {:?}", h.name))?
                        .trim();
                    if h.name.eq_ignore_ascii_case("upgrade")
                        && val.eq_ignore_ascii_case("websocket")
                    {
                        upgrade_ok = true;
                    } else if h.name.eq_ignore_ascii_case("connection") {
                        for tok in val.split(',') {
                            if tok.trim().eq_ignore_ascii_case("upgrade") {
                                conn_ok = true;
                            }
                        }
                    } else if h.name.eq_ignore_ascii_case("sec-websocket-accept")
                        && val == expected_accept
                    {
                        accept_ok = true;
                    } else if h.name.eq_ignore_ascii_case("sec-websocket-extensions")
                        && !val.is_empty()
                    {
                        return Err(format!(
                            "server negotiated unoffered websocket extension: {val:?}"
                        ));
                    } else if h.name.eq_ignore_ascii_case("sec-websocket-protocol") {
                        if negotiated_protocol.is_some() {
                            return Err(
                                "duplicate Sec-WebSocket-Protocol response header".to_owned()
                            );
                        }
                        if offered_subprotocols.is_empty() {
                            return Err(format!(
                                "server negotiated unoffered websocket subprotocol: {val:?}"
                            ));
                        }
                        if !offered_subprotocols.contains(&val) {
                            return Err(format!(
                                "server negotiated unknown websocket subprotocol {val:?} (offered {offered_subprotocols:?})"
                            ));
                        }
                        negotiated_protocol = Some(val.to_owned());
                    }
                }
                if !upgrade_ok {
                    return Err("missing Upgrade: websocket header".to_owned());
                }
                if !conn_ok {
                    return Err("missing Connection: Upgrade header".to_owned());
                }
                if !accept_ok {
                    return Err("invalid or missing Sec-WebSocket-Accept header".to_owned());
                }
                return Ok(negotiated_protocol);
            }
            Ok(httparse::Status::Partial) => {
                return Err("incomplete ws upgrade response".to_owned());
            }
            Err(httparse::Error::TooManyHeaders) if cap < max_cap => {
                cap = match cap.checked_mul(2) {
                    Some(next) => next.min(max_cap),
                    None => max_cap,
                };
            }
            Err(err) => return Err(format!("malformed ws upgrade response: {err}")),
        }
    }
}

/// RFC 6455 §1.3 `Sec-WebSocket-Accept = Base64(SHA-1(key || GUID))`.
pub fn compute_accept_key(ws_key: &str) -> String {
    let mut input = Vec::with_capacity(ws_key.len() + WS_GUID.len());
    input.extend_from_slice(ws_key.as_bytes());
    input.extend_from_slice(WS_GUID);
    let digest = sha1_digest(&input);
    base64::engine::general_purpose::STANDARD.encode(digest)
}

/// Minimal pure-Rust RFC 3174 SHA-1 solely for RFC 6455 `Sec-WebSocket-Accept` handshake check.
fn sha1_digest(message: &[u8]) -> [u8; 20] {
    let mut h0: u32 = 0x6745_2301;
    let mut h1: u32 = 0xEFCD_AB89;
    let mut h2: u32 = 0x98BA_DCFE;
    let mut h3: u32 = 0x1032_5476;
    let mut h4: u32 = 0xC3D2_E1F0;

    let bit_len = u64::try_from(message.len())
        .expect("len fits u64")
        .checked_mul(8)
        .expect("bit len fits u64");
    let mut padded = Vec::with_capacity(message.len() + 72);
    padded.extend_from_slice(message);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    let (blocks, remainder) = padded.as_chunks::<64>();
    debug_assert!(remainder.is_empty());
    let mut w = [0u32; 80];
    for block in blocks {
        for (i, word) in w.iter_mut().take(16).enumerate() {
            let off = i * 4;
            *word =
                u32::from_be_bytes([block[off], block[off + 1], block[off + 2], block[off + 3]]);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let mut a = h0;
        let mut b = h1;
        let mut c = h2;
        let mut d = h3;
        let mut e = h4;
        for (i, &wi) in w.iter().enumerate() {
            let (f, k) = if i < 20 {
                ((b & c) | ((!b) & d), 0x5A82_7999u32)
            } else if i < 40 {
                (b ^ c ^ d, 0x6ED9_EBA1u32)
            } else if i < 60 {
                ((b & c) | (b & d) | (c & d), 0x8F1B_BCDCu32)
            } else {
                (b ^ c ^ d, 0xCA62_C1D6u32)
            };
            let temp = a
                .rotate_left(5)
                .wrapping_add(f)
                .wrapping_add(e)
                .wrapping_add(k)
                .wrapping_add(wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = temp;
        }
        h0 = h0.wrapping_add(a);
        h1 = h1.wrapping_add(b);
        h2 = h2.wrapping_add(c);
        h3 = h3.wrapping_add(d);
        h4 = h4.wrapping_add(e);
    }

    let mut out = [0u8; 20];
    out[0..4].copy_from_slice(&h0.to_be_bytes());
    out[4..8].copy_from_slice(&h1.to_be_bytes());
    out[8..12].copy_from_slice(&h2.to_be_bytes());
    out[12..16].copy_from_slice(&h3.to_be_bytes());
    out[16..20].copy_from_slice(&h4.to_be_bytes());
    out
}
