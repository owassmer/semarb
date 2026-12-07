//! HTTP/1.1 (RFC 9112) over TLS.
//!
//! # Capture boundary and frame kinds
//!
//! Transport name: [`TRANSPORT`] (`"HTTP/1.1 (RFC 9112), over TLS"`).
//! One connection carries one HTTP/1.1 exchange at a time (sequential keep-alive or close).
//! Every unit is stamped at completion and handed to [`tape::receipt::Stream`] before returning
//! to the caller:
//!
//! - `0` ([`KIND_ADDRESSES`], `Received`): [`crate::encoding::Endpoints`] local & peer socket addrs.
//! - `1` ([`KIND_PEER_VERIFICATION`], `Received`): [`crate::encoding::PeerVerification`] (recorded
//!   on both verified handshakes and verification failures).
//! - `2` ([`KIND_REQUEST`], `Sent`): authorized HTTP/1.1 request head + body (credentials replaced
//!   by their [`crate::auth::RedactedCredential::authorized_marker`]; real credentials cross only
//!   to the socket).
//! - `3` ([`KIND_RESPONSE_HEAD`], `Received`): raw response status line and headers up to
//!   `\r\n\r\n` with sensitive response headers (`Set-Cookie`, `Authorization`,
//!   `Proxy-Authenticate`) redacted.
//! - `4` ([`KIND_BODY_PART`], `Received`): one delivered body part (chunk payload or read slice).
//! - `5` ([`KIND_BODY_END`], `Received`): [`BodyEnd`] encoding how the body ended (`StatedLength`,
//!   `FinalChunk`, `ConnectionClose`, or `NoBody`). `ConnectionClose` explicitly establishes NO
//!   completeness per RFC 9112 §6.3.
//! - `6` ([`KIND_PARTIAL_OR_MALFORMED`], `Received`): [`crate::encoding::PartialUnit`] recording
//!   the exact observed extent and reason when a response head, chunk, or fixed-length body is
//!   truncated or malformed.

use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::io::{self, Read as _, Write as _};
use std::net::TcpStream;
use std::sync::Mutex;
use std::time::{Duration, Instant};

use rustls::{ClientConnection, StreamOwned};
use tape::encoding::{put_varint, Fault, In};
use tape::receipt::{Clock, Receipt, Shut, Stream};
use tape::record::{Frame, Seq, Stamp, StreamId, Why};

use crate::auth::{redact_response_head, Header};
use crate::encoding::{Endpoints, PartialUnit, PeerVerification};
use crate::gzip::{decode_deflate, decode_gzip};
use crate::tls::{connect_tls, TrustStore};

pub const TRANSPORT: &str = "HTTP/1.1 (RFC 9112), over TLS";

pub const KIND_ADDRESSES: u8 = 0;
pub const KIND_PEER_VERIFICATION: u8 = 1;
pub const KIND_REQUEST: u8 = 2;
pub const KIND_RESPONSE_HEAD: u8 = 3;
pub const KIND_BODY_PART: u8 = 4;
pub const KIND_BODY_END: u8 = 5;
pub const KIND_PARTIAL_OR_MALFORMED: u8 = 6;

const MAX_HEAD_BYTES: usize = 64 * 1024;
const MAX_CHUNK_LINE_BYTES: usize = 8 * 1024;
const READ_SLICE_BYTES: usize = 64 * 1024;

/// How an HTTP/1.1 response body ended (RFC 9112 §6.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BodyEnd {
    /// Exact `Content-Length` bytes received.
    StatedLength(u64),
    /// Terminal `0\r\n` chunk and final CRLF (plus any trailer block) received.
    FinalChunk { total_bytes: u64, trailers: Vec<u8> },
    /// Delimited only by TCP/TLS EOF — establishes NO completeness on its own.
    ConnectionClose { total_bytes: u64 },
    /// Response carries no body by rule (`HEAD`, `1xx`, `204`, `304`).
    NoBody,
}

impl BodyEnd {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            BodyEnd::StatedLength(len) => {
                out.push(0);
                put_varint(&mut out, *len);
            }
            BodyEnd::FinalChunk {
                total_bytes,
                trailers,
            } => {
                out.push(1);
                put_varint(&mut out, *total_bytes);
                let tlen = u64::try_from(trailers.len()).expect("trailer len fits u64");
                put_varint(&mut out, tlen);
                out.extend_from_slice(trailers);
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
        let mut input = In { bytes };
        let value = match input.byte()? {
            0 => BodyEnd::StatedLength(input.varint()?),
            1 => {
                let total_bytes = input.varint()?;
                let tlen = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
                let trailers = input.take(tlen)?.to_vec();
                BodyEnd::FinalChunk {
                    total_bytes,
                    trailers,
                }
            }
            2 => BodyEnd::ConnectionClose {
                total_bytes: input.varint()?,
            },
            3 => BodyEnd::NoBody,
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(value)
    }
}

/// One HTTP/1.1 request to execute on an open connection.
#[derive(Debug, Clone)]
pub struct Request {
    pub method: String,
    pub target: String,
    pub headers: Vec<Header>,
    pub body: Vec<u8>,
}

/// Move-consumed authorization witness for HTTP/1.1 write paths.
///
/// Downstream LCF kernels (e.g. `exact::MaySend` + typed `codec` encoders) implement this trait
/// on a single-use, non-`Clone` witness type so wire request bytes are produced strictly from an
/// authorized token evaluated AFTER the TLS connection is warm and microseconds BEFORE `write_all`.
pub trait AuthorizedRequest {
    type Rejection: Into<String>;

    /// Consume the authorization token at the exact pre-write host clock `Stamp` and materialize
    /// the concrete [`Request`] to transmit. Returning `Err` refuses cleanly before any bytes
    /// touch the socket while keeping the warm connection reusable.
    fn materialize_at(self, gate_at: Stamp) -> Result<Request, Self::Rejection>;
}

/// How [`Connection`] handles HTTP `Content-Encoding` headers on returned response bodies.
///
/// Raw wire bytes are ALWAYS recorded verbatim on the tape via `KIND_BODY_PART` regardless of
/// this policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContentDecodePolicy {
    /// Decode built-in encodings (`identity`, `gzip`/`x-gzip`, `deflate`) and pass any other or
    /// custom/non-RFC encodings through as raw wire bytes with `Content-Encoding` intact.
    BuiltInOrRaw,
    /// Decode built-in encodings (`identity`, `gzip`/`x-gzip`, `deflate`) and return
    /// `Error::AfterWrite` if an unknown encoding is encountered.
    BuiltInOnly,
    /// Return raw wire body bytes untouched without applying any `Content-Encoding` decoder.
    RawPassthrough,
}

/// Decoded HTTP/1.1 response returned to the caller after every unit has been recorded on tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Response {
    pub status: u16,
    pub reason: String,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
    pub body_end: BodyEnd,
    pub peer_requested_close: bool,
}

#[derive(Debug)]
pub enum Error {
    Tape(Shut),
    Connect(String),
    Io(io::Error),
    Protocol(String),
    ConnectionClosed,
    /// Refused by the caller's pre-write hook AFTER TLS was warm and BEFORE any request bytes
    /// touched the socket (connection remains reusable).
    PreWriteRejected(String),
    /// Socket I/O, framing, truncation, or decompression fault strictly AFTER the request entered
    /// write handoff and was witnessed on tape at `(stream_id, sent_seq)`.
    AfterWrite {
        stream_id: StreamId,
        sent_seq: Seq,
        response_bytes_received: u64,
        cause: String,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Tape(shut) => write!(f, "tape shut: {shut}"),
            Error::Connect(msg) => write!(f, "connect failed: {msg}"),
            Error::Io(err) => write!(f, "io error: {err}"),
            Error::Protocol(msg) => write!(f, "http/1.1 protocol fault: {msg}"),
            Error::ConnectionClosed => write!(f, "http/1.1 connection is closed"),
            Error::PreWriteRejected(msg) => write!(f, "http/1.1 pre-write gate rejected: {msg}"),
            Error::AfterWrite {
                stream_id,
                sent_seq,
                response_bytes_received,
                cause,
            } => write!(
                f,
                "http/1.1 fault after write entry (stream {}, sent_seq {}, resp_bytes={response_bytes_received}): {cause}",
                stream_id.0 .0, sent_seq.0
            ),
        }
    }
}

impl std::error::Error for Error {}

impl From<Shut> for Error {
    fn from(value: Shut) -> Self {
        Error::Tape(value)
    }
}

/// An open HTTP/1.1-over-TLS connection bound to its [`tape::receipt::Stream`].
pub struct Connection {
    tls: StreamOwned<ClientConnection, TcpStream>,
    stream: Option<Stream>,
    clock: Clock,
    host_header: String,
    buf: Vec<u8>,
    pos: usize,
    reusable: bool,
    endpoints: Endpoints,
    peer_verification: PeerVerification,
    last_sent_seq: Option<Seq>,
    last_received_seq: Option<Seq>,
}

impl Connection {
    /// Open a new HTTP/1.1-over-TLS connection, recording its stream opening, socket addresses,
    /// and TLS peer verification (even if TLS verification fails).
    #[allow(clippy::too_many_arguments)]
    pub fn connect(
        receipt: &Receipt,
        origin: &str,
        channel: &str,
        endpoint_label: &str,
        connect_addr: &str,
        server_name: &str,
        host_header: &str,
        trust: &TrustStore,
        connect_timeout: Duration,
        io_timeout: Option<Duration>,
        clock: Clock,
    ) -> Result<Self, Error> {
        let open_at = clock();
        let stream = receipt.open(origin, channel, TRANSPORT, endpoint_label, open_at)?;
        match connect_tls(connect_addr, server_name, trust, connect_timeout) {
            Ok(conn) => {
                let addr_at = clock();
                stream.received(
                    Frame {
                        kind: KIND_ADDRESSES,
                        bytes: conn.endpoints.encode(),
                    },
                    addr_at,
                )?;
                let peer_at = clock();
                stream.received(
                    Frame {
                        kind: KIND_PEER_VERIFICATION,
                        bytes: conn.peer_verification.encode(),
                    },
                    peer_at,
                )?;
                if let Some(dur) = io_timeout {
                    let _ = conn.stream.sock.set_read_timeout(Some(dur));
                    let _ = conn.stream.sock.set_write_timeout(Some(dur));
                }
                Ok(Self {
                    tls: conn.stream,
                    stream: Some(stream),
                    clock,
                    host_header: host_header.to_owned(),
                    buf: Vec::with_capacity(16 * 1024),
                    pos: 0,
                    reusable: true,
                    endpoints: conn.endpoints,
                    peer_verification: conn.peer_verification,
                    last_sent_seq: None,
                    last_received_seq: None,
                })
            }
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
                Err(Error::Connect(err.message))
            }
        }
    }

    pub fn endpoints(&self) -> &Endpoints {
        &self.endpoints
    }

    pub fn peer_verification(&self) -> &PeerVerification {
        &self.peer_verification
    }

    pub fn is_reusable(&self) -> bool {
        self.reusable && self.stream.is_some()
    }

    /// Non-blocking liveness probe on an idle keep-alive socket before consuming a single-use
    /// write authorization witness. Returns `true` strictly when the underlying TCP socket is
    /// open and quiescent (`WouldBlock`), returning `false` on peer FIN (`Ok(0)`), unexpected
    /// unsolicited bytes/TLS close_notify alerts (`Ok(n)`), or socket errors.
    pub fn probe_alive(&self) -> bool {
        if !self.is_reusable() || !self.available().is_empty() {
            return false;
        }
        let sock = &self.tls.sock;
        if sock.set_nonblocking(true).is_err() {
            return false;
        }
        let mut byte = [0u8; 1];
        let alive = match sock.peek(&mut byte) {
            Err(err) if err.kind() == io::ErrorKind::WouldBlock => true,
            Ok(_) | Err(_) => false,
        };
        if sock.set_nonblocking(false).is_err() {
            return false;
        }
        alive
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

    /// Perform one HTTP/1.1 exchange on this connection.
    ///
    /// Records the authorized (redacted) request immediately on write entry, then records the
    /// response head, every raw body part, and the body ending (or partial/malformed extent)
    /// before returning (decoding `Content-Encoding: gzip` on the returned `Response.body` while
    /// keeping the raw wire bytes on tape).
    pub fn exchange(&mut self, req: &Request, max_body_bytes: usize) -> Result<Response, Error> {
        self.exchange_with_hook(req, max_body_bytes, |_| Ok(()))
    }

    /// Perform one HTTP/1.1 exchange with a `pre_write_check` hook evaluated AFTER the TLS
    /// connection is warm and microseconds BEFORE `write_all` touches the socket.
    ///
    /// - If `pre_write_check` returns `Err(reason)`, returns `Err(Error::PreWriteRejected(reason))`
    ///   with zero bytes written to the socket and the connection remaining reusable.
    /// - Once `pre_write_check` passes, records `KIND_REQUEST` (`What::Sent`) immediately on write
    ///   entry so any subsequent write/read/framing/decompression failure surfaces as
    ///   `Error::AfterWrite { stream_id, sent_seq, response_bytes_received, cause }`.
    pub fn exchange_with_hook<F>(
        &mut self,
        req: &Request,
        max_body_bytes: usize,
        pre_write_check: F,
    ) -> Result<Response, Error>
    where
        F: FnOnce(Stamp) -> Result<(), String>,
    {
        struct BorrowedHookedRequest<'a, F> {
            req: &'a Request,
            hook: F,
        }
        impl<F> AuthorizedRequest for BorrowedHookedRequest<'_, F>
        where
            F: FnOnce(Stamp) -> Result<(), String>,
        {
            type Rejection = String;
            fn materialize_at(self, gate_at: Stamp) -> Result<Request, String> {
                (self.hook)(gate_at)?;
                Ok(self.req.clone())
            }
        }
        self.exchange_authorized(
            BorrowedHookedRequest {
                req,
                hook: pre_write_check,
            },
            max_body_bytes,
            ContentDecodePolicy::BuiltInOrRaw,
        )
    }

    /// Perform one HTTP/1.1 exchange consuming a single-use [`AuthorizedRequest`] witness right
    /// before socket `write_all`, under an explicit [`ContentDecodePolicy`].
    pub fn exchange_authorized<A>(
        &mut self,
        auth: A,
        max_body_bytes: usize,
        decode_policy: ContentDecodePolicy,
    ) -> Result<Response, Error>
    where
        A: AuthorizedRequest,
    {
        if !self.reusable {
            return Err(Error::ConnectionClosed);
        }
        let Some(stream_id) = self.stream_id() else {
            return Err(Error::ConnectionClosed);
        };

        // Consume the authorization witness at the exact pre-write host clock right before bytes
        // touch the warm TLS socket.
        let gate_at = (self.clock)();
        let req = match auth.materialize_at(gate_at) {
            Ok(req) => req,
            Err(rejection) => return Err(Error::PreWriteRejected(rejection.into())),
        };
        let (wire_bytes, tape_bytes) = build_request_bytes(&self.host_header, &req);

        // Record `KIND_REQUEST` immediately on write entry so any indeterminate socket fault
        // carries a witnessed `(stream_id, sent_seq)` on the tape.
        let write_entry_at = (self.clock)();
        let sent_seq = self
            .record_sent(KIND_REQUEST, tape_bytes, write_entry_at)?
            .expect("stream was verified open");

        let write_res = self
            .tls
            .write_all(&wire_bytes)
            .and_then(|()| self.tls.flush());
        if let Err(err) = write_res {
            self.reusable = false;
            self.finish_stream(Why::Failed(format!("http write: {err}")))?;
            return Err(Error::AfterWrite {
                stream_id,
                sent_seq,
                response_bytes_received: 0,
                cause: format!("http write: {err}"),
            });
        }

        // Read response head up to `\r\n\r\n`.
        let head_raw = match self.read_head_bytes() {
            Ok(bytes) => bytes,
            Err(HeadError::MalformedOrTruncated { reason, observed }) => {
                let obs_len = u64::try_from(observed.len()).expect("usize fits u64");
                self.reusable = false;
                self.record_partial(&reason, observed)?;
                self.finish_stream(Why::Failed(reason.clone()))?;
                return Err(Error::AfterWrite {
                    stream_id,
                    sent_seq,
                    response_bytes_received: obs_len,
                    cause: reason,
                });
            }
            Err(HeadError::Io { err, observed }) => {
                let obs_len = u64::try_from(observed.len()).expect("usize fits u64");
                self.reusable = false;
                if !observed.is_empty() {
                    self.record_partial(&format!("io during response head: {err}"), observed)?;
                }
                self.finish_stream(Why::Failed(format!("http head io: {err}")))?;
                return Err(Error::AfterWrite {
                    stream_id,
                    sent_seq,
                    response_bytes_received: obs_len,
                    cause: format!("http head io: {err}"),
                });
            }
        };

        let head_len = u64::try_from(head_raw.len()).expect("usize fits u64");
        let head_at = (self.clock)();
        let redacted_head = redact_response_head(&head_raw);
        self.record_received(KIND_RESPONSE_HEAD, redacted_head, head_at)?;

        let parsed = match parse_response_head(&head_raw) {
            Ok(head) => head,
            Err(reason) => {
                self.reusable = false;
                self.record_partial(&reason, head_raw)?;
                self.finish_stream(Why::Failed(reason.clone()))?;
                return Err(Error::AfterWrite {
                    stream_id,
                    sent_seq,
                    response_bytes_received: head_len,
                    cause: reason,
                });
            }
        };

        let framing = match select_framing(&req.method, parsed.status, &parsed.headers) {
            Ok(framing) => framing,
            Err(reason) => {
                self.reusable = false;
                self.record_partial(&reason, Vec::new())?;
                self.finish_stream(Why::Failed(reason.clone()))?;
                return Err(Error::AfterWrite {
                    stream_id,
                    sent_seq,
                    response_bytes_received: head_len,
                    cause: reason,
                });
            }
        };

        let mut body = Vec::new();
        let body_end = match framing {
            Framing::NoBody => BodyEnd::NoBody,
            Framing::ContentLength(expected) => {
                if expected > u64::try_from(max_body_bytes).expect("usize fits u64") {
                    let reason = format!(
                        "content-length {expected} exceeds max_body_bytes {max_body_bytes}"
                    );
                    self.reusable = false;
                    self.record_partial(&reason, Vec::new())?;
                    self.finish_stream(Why::Failed(reason.clone()))?;
                    return Err(Error::AfterWrite {
                        stream_id,
                        sent_seq,
                        response_bytes_received: head_len,
                        cause: reason,
                    });
                }
                match self.read_exact_body(expected, &mut body) {
                    Ok(()) => BodyEnd::StatedLength(expected),
                    Err(BodyReadError::Truncated { reason, observed }) => {
                        let resp_bytes = head_len
                            + u64::try_from(body.len()).expect("usize fits u64")
                            + u64::try_from(observed.len()).expect("usize fits u64");
                        self.reusable = false;
                        self.record_partial(&reason, observed)?;
                        self.finish_stream(Why::Failed(reason.clone()))?;
                        return Err(Error::AfterWrite {
                            stream_id,
                            sent_seq,
                            response_bytes_received: resp_bytes,
                            cause: reason,
                        });
                    }
                    Err(BodyReadError::Io { err, observed }) => {
                        let resp_bytes = head_len
                            + u64::try_from(body.len()).expect("usize fits u64")
                            + u64::try_from(observed.len()).expect("usize fits u64");
                        self.reusable = false;
                        self.record_partial(&format!("io during fixed body: {err}"), observed)?;
                        self.finish_stream(Why::Failed(format!("http body io: {err}")))?;
                        return Err(Error::AfterWrite {
                            stream_id,
                            sent_seq,
                            response_bytes_received: resp_bytes,
                            cause: format!("http body io: {err}"),
                        });
                    }
                    Err(BodyReadError::Tape(shut)) => {
                        self.reusable = false;
                        return Err(Error::Tape(shut));
                    }
                }
            }
            Framing::Chunked => match self.read_chunked_body(max_body_bytes, &mut body) {
                Ok(trailers) => BodyEnd::FinalChunk {
                    total_bytes: u64::try_from(body.len()).expect("body len fits u64"),
                    trailers,
                },
                Err(BodyReadError::Truncated { reason, observed }) => {
                    let resp_bytes = head_len
                        + u64::try_from(body.len()).expect("usize fits u64")
                        + u64::try_from(observed.len()).expect("usize fits u64");
                    self.reusable = false;
                    self.record_partial(&reason, observed)?;
                    self.finish_stream(Why::Failed(reason.clone()))?;
                    return Err(Error::AfterWrite {
                        stream_id,
                        sent_seq,
                        response_bytes_received: resp_bytes,
                        cause: reason,
                    });
                }
                Err(BodyReadError::Io { err, observed }) => {
                    let resp_bytes = head_len
                        + u64::try_from(body.len()).expect("usize fits u64")
                        + u64::try_from(observed.len()).expect("usize fits u64");
                    self.reusable = false;
                    self.record_partial(&format!("io during chunked body: {err}"), observed)?;
                    self.finish_stream(Why::Failed(format!("http chunked io: {err}")))?;
                    return Err(Error::AfterWrite {
                        stream_id,
                        sent_seq,
                        response_bytes_received: resp_bytes,
                        cause: format!("http chunked io: {err}"),
                    });
                }
                Err(BodyReadError::Tape(shut)) => {
                    self.reusable = false;
                    return Err(Error::Tape(shut));
                }
            },
            Framing::CloseDelimited => {
                self.reusable = false;
                match self.read_until_eof_body(max_body_bytes, &mut body) {
                    Ok(()) => BodyEnd::ConnectionClose {
                        total_bytes: u64::try_from(body.len()).expect("body len fits u64"),
                    },
                    Err(BodyReadError::Truncated { reason, observed }) => {
                        let resp_bytes = head_len
                            + u64::try_from(body.len()).expect("usize fits u64")
                            + u64::try_from(observed.len()).expect("usize fits u64");
                        self.record_partial(&reason, observed)?;
                        self.finish_stream(Why::Failed(reason.clone()))?;
                        return Err(Error::AfterWrite {
                            stream_id,
                            sent_seq,
                            response_bytes_received: resp_bytes,
                            cause: reason,
                        });
                    }
                    Err(BodyReadError::Io { err, observed }) => {
                        let resp_bytes = head_len
                            + u64::try_from(body.len()).expect("usize fits u64")
                            + u64::try_from(observed.len()).expect("usize fits u64");
                        self.record_partial(
                            &format!("io during close-delimited body: {err}"),
                            observed,
                        )?;
                        self.finish_stream(Why::Failed(format!("http close body io: {err}")))?;
                        return Err(Error::AfterWrite {
                            stream_id,
                            sent_seq,
                            response_bytes_received: resp_bytes,
                            cause: format!("http close body io: {err}"),
                        });
                    }
                    Err(BodyReadError::Tape(shut)) => return Err(Error::Tape(shut)),
                }
            }
        };

        let raw_body_len = u64::try_from(body.len()).expect("usize fits u64");
        let end_at = (self.clock)();
        self.record_received(KIND_BODY_END, body_end.encode(), end_at)?;

        let peer_requested_close = parsed.peer_requested_close || !self.reusable;
        if peer_requested_close {
            self.reusable = false;
            self.finish_stream(Why::Origin)?;
        }

        // Apply explicit `ContentDecodePolicy` to the returned response body (raw wire bytes
        // remain recorded verbatim on the tape via `KIND_BODY_PART`).
        let final_body = match decode_policy {
            ContentDecodePolicy::RawPassthrough => body,
            ContentDecodePolicy::BuiltInOrRaw | ContentDecodePolicy::BuiltInOnly => {
                match content_encoding_kind(&parsed.headers) {
                    ContentEncoding::Identity => body,
                    ContentEncoding::Gzip => {
                        if body.is_empty() || matches!(body_end, BodyEnd::NoBody) {
                            body
                        } else {
                            match decode_gzip(&body, max_body_bytes) {
                                Ok(decoded) => decoded,
                                Err(err) => {
                                    return Err(Error::AfterWrite {
                                        stream_id,
                                        sent_seq,
                                        response_bytes_received: head_len + raw_body_len,
                                        cause: err.to_string(),
                                    });
                                }
                            }
                        }
                    }
                    ContentEncoding::Deflate => {
                        if body.is_empty() || matches!(body_end, BodyEnd::NoBody) {
                            body
                        } else {
                            match decode_deflate(&body, max_body_bytes) {
                                Ok(decoded) => decoded,
                                Err(err) => {
                                    return Err(Error::AfterWrite {
                                        stream_id,
                                        sent_seq,
                                        response_bytes_received: head_len + raw_body_len,
                                        cause: err.to_string(),
                                    });
                                }
                            }
                        }
                    }
                    ContentEncoding::Other(tokens) => match decode_policy {
                        ContentDecodePolicy::BuiltInOrRaw => body,
                        ContentDecodePolicy::BuiltInOnly => {
                            return Err(Error::AfterWrite {
                                stream_id,
                                sent_seq,
                                response_bytes_received: head_len + raw_body_len,
                                cause: format!("unsupported Content-Encoding: {tokens:?}"),
                            });
                        }
                        ContentDecodePolicy::RawPassthrough => unreachable!("handled above"),
                    },
                }
            }
        };

        Ok(Response {
            status: parsed.status,
            reason: parsed.reason,
            headers: parsed.headers,
            body: final_body,
            body_end,
            peer_requested_close,
        })
    }

    /// Close the connection explicitly by desk rule.
    pub fn close(mut self) -> Result<(), Shut> {
        self.reusable = false;
        self.finish_stream(Why::Desk)
    }

    fn record_sent(
        &mut self,
        kind: u8,
        bytes: Vec<u8>,
        at: tape::record::Stamp,
    ) -> Result<Option<Seq>, Shut> {
        if let Some(stream) = &self.stream {
            let seq = stream.sent(Frame { kind, bytes }, at)?;
            self.last_sent_seq = Some(seq);
            return Ok(Some(seq));
        }
        Ok(None)
    }

    fn record_received(
        &mut self,
        kind: u8,
        bytes: Vec<u8>,
        at: tape::record::Stamp,
    ) -> Result<(), Shut> {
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
        if let Some(stream) = self.stream.take() {
            stream.end(why, (self.clock)())?;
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
        let mut tmp = [0u8; 16 * 1024];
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

    fn read_head_bytes(&mut self) -> Result<Vec<u8>, HeadError> {
        loop {
            if let Some(end_idx) = find_header_end(self.available()) {
                let head = self.available()[..end_idx].to_vec();
                self.consume(end_idx);
                return Ok(head);
            }
            if self.available().len() > MAX_HEAD_BYTES {
                let observed = self.available().to_vec();
                self.consume(observed.len());
                return Err(HeadError::MalformedOrTruncated {
                    reason: format!("response head exceeded {MAX_HEAD_BYTES} bytes"),
                    observed,
                });
            }
            match self.fill_more() {
                Ok(0) => {
                    let observed = self.available().to_vec();
                    self.consume(observed.len());
                    return Err(HeadError::MalformedOrTruncated {
                        reason: "eof before end of response headers".to_owned(),
                        observed,
                    });
                }
                Ok(_) => {}
                Err(err) => {
                    let observed = self.available().to_vec();
                    self.consume(observed.len());
                    return Err(HeadError::Io { err, observed });
                }
            }
        }
    }

    fn read_exact_body(&mut self, expected: u64, body: &mut Vec<u8>) -> Result<(), BodyReadError> {
        let mut remaining = expected;
        while remaining > 0 {
            if self.available().is_empty() {
                match self.fill_more() {
                    Ok(0) => {
                        return Err(BodyReadError::Truncated {
                            reason: format!(
                                "eof with {remaining} of {expected} content-length bytes remaining"
                            ),
                            observed: Vec::new(),
                        });
                    }
                    Ok(_) => {}
                    Err(err) => {
                        return Err(BodyReadError::Io {
                            err,
                            observed: Vec::new(),
                        });
                    }
                }
            }
            let avail_u64 = u64::try_from(self.available().len()).expect("usize fits u64");
            let take = usize::try_from(
                remaining
                    .min(avail_u64)
                    .min(u64::try_from(READ_SLICE_BYTES).expect("const fits u64")),
            )
            .expect("clamped take fits usize");
            let part = self.available()[..take].to_vec();
            self.consume(take);
            let at = (self.clock)();
            self.record_received(KIND_BODY_PART, part.clone(), at)
                .map_err(BodyReadError::Tape)?;
            body.extend_from_slice(&part);
            remaining -= u64::try_from(take).expect("usize fits u64");
        }
        Ok(())
    }

    fn read_chunked_body(
        &mut self,
        max_body_bytes: usize,
        body: &mut Vec<u8>,
    ) -> Result<Vec<u8>, BodyReadError> {
        loop {
            let line = self.read_crlf_line(MAX_CHUNK_LINE_BYTES, "chunk size line")?;
            let size_hex = match line.split(|b| *b == b';').next() {
                Some(part) => part,
                None => &line[..],
            };
            let size_str = match std::str::from_utf8(size_hex) {
                Ok(s) => s.trim(),
                Err(_) => {
                    return Err(BodyReadError::Truncated {
                        reason: "non-utf8 chunk size line".to_owned(),
                        observed: line,
                    });
                }
            };
            let chunk_len = match usize::from_str_radix(size_str, 16) {
                Ok(n) => n,
                Err(_) => {
                    return Err(BodyReadError::Truncated {
                        reason: format!("invalid hex chunk size {size_str:?}"),
                        observed: line,
                    });
                }
            };
            if chunk_len == 0 {
                // Read optional trailer headers terminated by an empty CRLF line.
                let mut trailers = Vec::new();
                loop {
                    let tline = self.read_crlf_line(MAX_CHUNK_LINE_BYTES, "chunk trailer line")?;
                    if tline.is_empty() {
                        return Ok(trailers);
                    }
                    trailers.extend_from_slice(&tline);
                    trailers.extend_from_slice(b"\r\n");
                    if trailers.len() > MAX_HEAD_BYTES {
                        return Err(BodyReadError::Truncated {
                            reason: "chunk trailers exceeded limit".to_owned(),
                            observed: trailers,
                        });
                    }
                }
            }
            if body
                .len()
                .checked_add(chunk_len)
                .is_none_or(|tot| tot > max_body_bytes)
            {
                return Err(BodyReadError::Truncated {
                    reason: format!("chunked body exceeded max_body_bytes {max_body_bytes}"),
                    observed: line,
                });
            }
            let chunk_bytes = self.read_exact_raw(chunk_len, "chunk payload")?;
            let crlf = self.read_exact_raw(2, "chunk trailing crlf")?;
            if crlf != b"\r\n" {
                let mut obs = chunk_bytes;
                obs.extend_from_slice(&crlf);
                return Err(BodyReadError::Truncated {
                    reason: "chunk payload not followed by CRLF".to_owned(),
                    observed: obs,
                });
            }
            let at = (self.clock)();
            self.record_received(KIND_BODY_PART, chunk_bytes.clone(), at)
                .map_err(BodyReadError::Tape)?;
            body.extend_from_slice(&chunk_bytes);
        }
    }

    fn read_until_eof_body(
        &mut self,
        max_body_bytes: usize,
        body: &mut Vec<u8>,
    ) -> Result<(), BodyReadError> {
        loop {
            if self.available().is_empty() {
                match self.fill_more() {
                    Ok(0) => return Ok(()),
                    Ok(_) => {}
                    Err(err) => {
                        return Err(BodyReadError::Io {
                            err,
                            observed: Vec::new(),
                        });
                    }
                }
            }
            let take = self.available().len().min(READ_SLICE_BYTES);
            if body
                .len()
                .checked_add(take)
                .is_none_or(|tot| tot > max_body_bytes)
            {
                let obs = self.available()[..take].to_vec();
                self.consume(take);
                return Err(BodyReadError::Truncated {
                    reason: format!(
                        "close-delimited body exceeded max_body_bytes {max_body_bytes}"
                    ),
                    observed: obs,
                });
            }
            let part = self.available()[..take].to_vec();
            self.consume(take);
            let at = (self.clock)();
            self.record_received(KIND_BODY_PART, part.clone(), at)
                .map_err(BodyReadError::Tape)?;
            body.extend_from_slice(&part);
        }
    }

    fn read_crlf_line(&mut self, max_len: usize, label: &str) -> Result<Vec<u8>, BodyReadError> {
        loop {
            let avail = self.available();
            let mut i = 0usize;
            while i + 1 < avail.len() {
                if avail[i] == b'\r' && avail[i + 1] == b'\n' {
                    let line = avail[..i].to_vec();
                    self.consume(i + 2);
                    return Ok(line);
                }
                i += 1;
            }
            if avail.len() > max_len {
                let observed = avail.to_vec();
                self.consume(observed.len());
                return Err(BodyReadError::Truncated {
                    reason: format!("{label} exceeded {max_len} bytes"),
                    observed,
                });
            }
            match self.fill_more() {
                Ok(0) => {
                    let observed = self.available().to_vec();
                    self.consume(observed.len());
                    return Err(BodyReadError::Truncated {
                        reason: format!("eof while reading {label}"),
                        observed,
                    });
                }
                Ok(_) => {}
                Err(err) => {
                    let observed = self.available().to_vec();
                    self.consume(observed.len());
                    return Err(BodyReadError::Io { err, observed });
                }
            }
        }
    }

    fn read_exact_raw(&mut self, len: usize, label: &str) -> Result<Vec<u8>, BodyReadError> {
        let mut out = Vec::with_capacity(len.min(64 * 1024));
        while out.len() < len {
            if self.available().is_empty() {
                match self.fill_more() {
                    Ok(0) => {
                        return Err(BodyReadError::Truncated {
                            reason: format!(
                                "eof while reading {label}: got {} of {len} bytes",
                                out.len()
                            ),
                            observed: out,
                        });
                    }
                    Ok(_) => {}
                    Err(err) => return Err(BodyReadError::Io { err, observed: out }),
                }
            }
            let need = len - out.len();
            let take = need.min(self.available().len());
            out.extend_from_slice(&self.available()[..take]);
            self.consume(take);
        }
        Ok(out)
    }
}

enum HeadError {
    MalformedOrTruncated { reason: String, observed: Vec<u8> },
    Io { err: io::Error, observed: Vec<u8> },
}

enum BodyReadError {
    Truncated { reason: String, observed: Vec<u8> },
    Io { err: io::Error, observed: Vec<u8> },
    Tape(Shut),
}

struct ParsedHead {
    status: u16,
    reason: String,
    headers: Vec<(String, String)>,
    peer_requested_close: bool,
}

enum Framing {
    NoBody,
    ContentLength(u64),
    Chunked,
    CloseDelimited,
}

pub(crate) fn find_header_end(buf: &[u8]) -> Option<usize> {
    let mut i = 0usize;
    while i + 3 < buf.len() {
        if buf[i] == b'\r' && buf[i + 1] == b'\n' && buf[i + 2] == b'\r' && buf[i + 3] == b'\n' {
            return Some(i + 4);
        }
        i += 1;
    }
    None
}

fn build_request_bytes(host_header: &str, req: &Request) -> (Vec<u8>, Vec<u8>) {
    let mut wire = Vec::new();
    let mut tape = Vec::new();
    let req_line = format!("{} {} HTTP/1.1\r\n", req.method, req.target);
    wire.extend_from_slice(req_line.as_bytes());
    tape.extend_from_slice(req_line.as_bytes());

    let mut has_host = false;
    let mut has_content_length = false;
    let mut has_accept_encoding = false;
    for h in &req.headers {
        if h.name.eq_ignore_ascii_case("host") {
            has_host = true;
        }
        if h.name.eq_ignore_ascii_case("content-length") {
            has_content_length = true;
        }
        if h.name.eq_ignore_ascii_case("accept-encoding") {
            has_accept_encoding = true;
        }
    }
    if !has_host {
        let line = format!("Host: {host_header}\r\n");
        wire.extend_from_slice(line.as_bytes());
        tape.extend_from_slice(line.as_bytes());
    }
    if !has_accept_encoding {
        let line = b"Accept-Encoding: identity\r\n";
        wire.extend_from_slice(line);
        tape.extend_from_slice(line);
    }
    if !req.body.is_empty() && !has_content_length {
        let line = format!("Content-Length: {}\r\n", req.body.len());
        wire.extend_from_slice(line.as_bytes());
        tape.extend_from_slice(line.as_bytes());
    }
    for h in &req.headers {
        let wline = format!("{}: {}\r\n", h.name, h.wire_value());
        let tline = format!("{}: {}\r\n", h.name, h.tape_value());
        wire.extend_from_slice(wline.as_bytes());
        tape.extend_from_slice(tline.as_bytes());
    }
    wire.extend_from_slice(b"\r\n");
    tape.extend_from_slice(b"\r\n");
    wire.extend_from_slice(&req.body);
    tape.extend_from_slice(&req.body);
    (wire, tape)
}

fn parse_response_head(raw: &[u8]) -> Result<ParsedHead, String> {
    let max_cap = (raw.len() / 2).max(64);
    let mut cap = 64usize;
    loop {
        let mut headers_buf = vec![httparse::EMPTY_HEADER; cap];
        let mut resp = httparse::Response::new(&mut headers_buf);
        match resp.parse(raw) {
            Ok(httparse::Status::Complete(_)) => {
                let Some(status) = resp.code else {
                    return Err("missing http status code".to_owned());
                };
                let reason = match resp.reason {
                    Some(r) => r.to_owned(),
                    None => String::new(),
                };
                let http_10 = resp.version == Some(0);
                let mut headers = Vec::with_capacity(resp.headers.len());
                let mut conn_close = http_10;
                let mut conn_keep_alive = false;
                for h in resp.headers {
                    let val = std::str::from_utf8(h.value)
                        .map_err(|_| format!("non-utf8 value in header {:?}", h.name))?
                        .trim()
                        .to_owned();
                    if h.name.eq_ignore_ascii_case("connection") {
                        for token in val.split(',') {
                            let tok = token.trim();
                            if tok.eq_ignore_ascii_case("close") {
                                conn_close = true;
                            } else if tok.eq_ignore_ascii_case("keep-alive") {
                                conn_keep_alive = true;
                            }
                        }
                    }
                    headers.push((h.name.to_owned(), val));
                }
                let peer_requested_close = if http_10 {
                    !conn_keep_alive || conn_close
                } else {
                    conn_close
                };
                return Ok(ParsedHead {
                    status,
                    reason,
                    headers,
                    peer_requested_close,
                });
            }
            Ok(httparse::Status::Partial) => {
                return Err("incomplete http/1.1 response head".to_owned());
            }
            Err(httparse::Error::TooManyHeaders) if cap < max_cap => {
                cap = match cap.checked_mul(2) {
                    Some(next) => next.min(max_cap),
                    None => max_cap,
                };
            }
            Err(err) => return Err(format!("malformed http/1.1 response head: {err}")),
        }
    }
}

fn select_framing(
    method: &str,
    status: u16,
    headers: &[(String, String)],
) -> Result<Framing, String> {
    if method.eq_ignore_ascii_case("HEAD")
        || (100..200).contains(&status)
        || status == 204
        || status == 304
    {
        return Ok(Framing::NoBody);
    }

    let mut transfer_encodings: Vec<String> = Vec::new();
    let mut content_lengths: Vec<u64> = Vec::new();
    for (name, val) in headers {
        if name.eq_ignore_ascii_case("transfer-encoding") {
            for part in val.split(',') {
                let t = part.trim().to_ascii_lowercase();
                if !t.is_empty() {
                    transfer_encodings.push(t);
                }
            }
        } else if name.eq_ignore_ascii_case("content-length") {
            for part in val.split(',') {
                let n = part
                    .trim()
                    .parse::<u64>()
                    .map_err(|_| format!("invalid content-length {val:?}"))?;
                content_lengths.push(n);
            }
        }
    }

    if !transfer_encodings.is_empty() {
        if !content_lengths.is_empty() {
            return Err("response carries both Transfer-Encoding and Content-Length".to_owned());
        }
        if transfer_encodings.last().is_some_and(|t| t == "chunked")
            && transfer_encodings.len() == 1
        {
            return Ok(Framing::Chunked);
        }
        return Err(format!(
            "unsupported Transfer-Encoding: {transfer_encodings:?}"
        ));
    }

    if let Some(first) = content_lengths.first() {
        for other in &content_lengths[1..] {
            if other != first {
                return Err(format!(
                    "conflicting Content-Length headers: {content_lengths:?}"
                ));
            }
        }
        return Ok(Framing::ContentLength(*first));
    }

    Ok(Framing::CloseDelimited)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ContentEncoding {
    Identity,
    Gzip,
    Deflate,
    Other(Vec<String>),
}

fn content_encoding_kind(headers: &[(String, String)]) -> ContentEncoding {
    let mut tokens: Vec<String> = Vec::new();
    for (name, val) in headers {
        if name.eq_ignore_ascii_case("content-encoding") {
            for part in val.split(',') {
                let tok = part.trim().to_ascii_lowercase();
                if !tok.is_empty() && tok != "identity" {
                    tokens.push(tok);
                }
            }
        }
    }
    match tokens.as_slice() {
        [] => ContentEncoding::Identity,
        [single] if single == "gzip" || single == "x-gzip" => ContentEncoding::Gzip,
        [single] if single == "deflate" => ContentEncoding::Deflate,
        _ => ContentEncoding::Other(tokens),
    }
}

/// Key identifying one persistent HTTP/1.1 keep-alive connection pool lane.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PoolKey {
    pub connect_addr: String,
    pub server_name: String,
    pub origin: String,
    pub channel: String,
}

struct PooledConn {
    conn: Connection,
    last_used: Instant,
}

/// Explicit caller-supplied policy for a reused idle pooled connection that faults with
/// `Error::AfterWrite { response_bytes_received: 0, .. }` before any response byte arrives.
///
/// Chosen from the operation's actual semantics (e.g. `NormalizedOperationKind` in `rows/world.json`),
/// NEVER guessed from HTTP method strings (e.g. a read-only `POST` query may opt into retry, while
/// any state-mutating request passes `NeverRetry`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StaleConnectionPolicy {
    /// Never auto-retry: surface `Error::AfterWrite` immediately so indeterminate state is retained.
    NeverRetry,
    /// Safe read-only operation: open at most ONE fresh connection and retry once if a reused idle
    /// socket closed before any response byte arrived.
    RetryOnceBeforeResponseBytes,
}

/// Persistent HTTP/1.1-over-TLS keep-alive pool keyed by `(connect_addr, server_name, origin,
/// channel)` with idle-TTL expiration and strict idempotent-only stale-EOF retry.
pub struct KeepAlivePool {
    trust: TrustStore,
    connect_timeout: Duration,
    io_timeout: Option<Duration>,
    idle_ttl: Duration,
    max_idle_per_key: usize,
    idle: Mutex<BTreeMap<PoolKey, VecDeque<PooledConn>>>,
}

impl KeepAlivePool {
    pub fn new(
        trust: TrustStore,
        connect_timeout: Duration,
        io_timeout: Option<Duration>,
        idle_ttl: Duration,
        max_idle_per_key: usize,
    ) -> Self {
        Self {
            trust,
            connect_timeout,
            io_timeout,
            idle_ttl,
            max_idle_per_key,
            idle: Mutex::new(BTreeMap::new()),
        }
    }

    /// Number of currently idle pooled connections held for `key`.
    pub fn idle_count(&self, key: &PoolKey) -> usize {
        let guard = self.idle.lock().expect("no panic under http1 pool lock");
        match guard.get(key) {
            Some(q) => q.len(),
            None => 0,
        }
    }

    /// Close every idle pooled connection cleanly (`Why::Desk`).
    pub fn close_all(&self) {
        let drained: Vec<PooledConn> = {
            let mut guard = self.idle.lock().expect("no panic under http1 pool lock");
            let mut all = Vec::new();
            for (_, mut q) in std::mem::take(&mut *guard) {
                while let Some(item) = q.pop_front() {
                    all.push(item);
                }
            }
            all
        };
        for item in drained {
            let _ = item.conn.close();
        }
    }

    /// Execute one HTTP/1.1 exchange using a warm pooled connection (or opening a new one) under
    /// an explicit [`StaleConnectionPolicy`].
    #[allow(clippy::too_many_arguments)]
    pub fn exchange(
        &self,
        key: &PoolKey,
        host_header: &str,
        endpoint_label: &str,
        receipt: &Receipt,
        clock: Clock,
        req: &Request,
        max_body_bytes: usize,
        stale_policy: StaleConnectionPolicy,
    ) -> Result<Response, Error> {
        self.exchange_with_hook(
            key,
            host_header,
            endpoint_label,
            receipt,
            clock,
            req,
            max_body_bytes,
            stale_policy,
            |_| Ok(()),
        )
    }

    /// Execute one HTTP/1.1 exchange with an explicit [`StaleConnectionPolicy`] and a
    /// `pre_write_check` hook evaluated AFTER acquiring a warm TLS connection and microseconds
    /// BEFORE socket `write_all`.
    ///
    /// - Under [`StaleConnectionPolicy::RetryOnceBeforeResponseBytes`], retries ONCE on a fresh
    ///   connection if a reused idle socket fails with `Error::AfterWrite { response_bytes_received: 0, .. }`.
    /// - Under [`StaleConnectionPolicy::NeverRetry`], NEVER auto-retries; any fault after write
    ///   entry returns `Error::AfterWrite` immediately so the caller retains indeterminate state
    ///   until exchange read-back.
    #[allow(clippy::too_many_arguments)]
    pub fn exchange_with_hook<F>(
        &self,
        key: &PoolKey,
        host_header: &str,
        endpoint_label: &str,
        receipt: &Receipt,
        clock: Clock,
        req: &Request,
        max_body_bytes: usize,
        stale_policy: StaleConnectionPolicy,
        mut pre_write_check: F,
    ) -> Result<Response, Error>
    where
        F: FnMut(Stamp) -> Result<(), String>,
    {
        if let Some(mut pooled) = self.take_idle(key) {
            match pooled.exchange_with_hook(req, max_body_bytes, &mut pre_write_check) {
                Ok(resp) => {
                    self.put_idle(key, pooled);
                    return Ok(resp);
                }
                Err(Error::PreWriteRejected(reason)) => {
                    self.put_idle(key, pooled);
                    return Err(Error::PreWriteRejected(reason));
                }
                Err(Error::AfterWrite {
                    response_bytes_received: 0,
                    ..
                }) if stale_policy == StaleConnectionPolicy::RetryOnceBeforeResponseBytes => {
                    // Reused idle connection closed by peer before any response bytes arrived;
                    // caller explicitly declared this operation safe to retry once.
                }
                Err(err) => return Err(err),
            }
        }

        let mut fresh = Connection::connect(
            receipt,
            &key.origin,
            &key.channel,
            endpoint_label,
            &key.connect_addr,
            &key.server_name,
            host_header,
            &self.trust,
            self.connect_timeout,
            self.io_timeout,
            clock,
        )?;
        match fresh.exchange_with_hook(req, max_body_bytes, pre_write_check) {
            Ok(resp) => {
                self.put_idle(key, fresh);
                Ok(resp)
            }
            Err(Error::PreWriteRejected(reason)) => {
                self.put_idle(key, fresh);
                Err(Error::PreWriteRejected(reason))
            }
            Err(err) => Err(err),
        }
    }

    /// Execute one HTTP/1.1 exchange consuming a single-use [`AuthorizedRequest`] witness strictly
    /// ONCE on a warm, liveness-probed TLS connection (zero silent retry on move-consumed writes).
    ///
    /// Any idle pooled connections that have been closed by the peer (`!conn.probe_alive()`) are
    /// closed and evicted BEFORE `auth.materialize_at(gate_at)` is invoked; if none remain live,
    /// a fresh warm TLS connection is established BEFORE consuming `auth`.
    #[allow(clippy::too_many_arguments)]
    pub fn exchange_authorized<A>(
        &self,
        key: &PoolKey,
        host_header: &str,
        endpoint_label: &str,
        receipt: &Receipt,
        clock: Clock,
        auth: A,
        max_body_bytes: usize,
        decode_policy: ContentDecodePolicy,
    ) -> Result<Response, Error>
    where
        A: AuthorizedRequest,
    {
        let mut conn = match self.take_live_idle(key) {
            Some(live) => live,
            None => Connection::connect(
                receipt,
                &key.origin,
                &key.channel,
                endpoint_label,
                &key.connect_addr,
                &key.server_name,
                host_header,
                &self.trust,
                self.connect_timeout,
                self.io_timeout,
                clock,
            )?,
        };
        match conn.exchange_authorized(auth, max_body_bytes, decode_policy) {
            Ok(resp) => {
                self.put_idle(key, conn);
                Ok(resp)
            }
            Err(Error::PreWriteRejected(reason)) => {
                self.put_idle(key, conn);
                Err(Error::PreWriteRejected(reason))
            }
            Err(err) => Err(err),
        }
    }

    fn take_live_idle(&self, key: &PoolKey) -> Option<Connection> {
        while let Some(conn) = self.take_idle(key) {
            if conn.probe_alive() {
                return Some(conn);
            }
            let _ = conn.close();
        }
        None
    }

    fn take_idle(&self, key: &PoolKey) -> Option<Connection> {
        let mut expired = Vec::new();
        let chosen = {
            let mut guard = self.idle.lock().expect("no panic under http1 pool lock");
            let mut found = None;
            if let Some(queue) = guard.get_mut(key) {
                while let Some(item) = queue.pop_back() {
                    if item.last_used.elapsed() <= self.idle_ttl && item.conn.is_reusable() {
                        found = Some(item.conn);
                        break;
                    }
                    expired.push(item.conn);
                }
                if queue.is_empty() {
                    guard.remove(key);
                }
            }
            found
        };
        for conn in expired {
            let _ = conn.close();
        }
        chosen
    }

    fn put_idle(&self, key: &PoolKey, conn: Connection) {
        if !conn.is_reusable() || self.max_idle_per_key == 0 {
            let _ = conn.close();
            return;
        }
        let evicted = {
            let mut guard = self.idle.lock().expect("no panic under http1 pool lock");
            let queue = guard.entry(key.clone()).or_default();
            let ev = if queue.len() >= self.max_idle_per_key {
                queue.pop_front().map(|item| item.conn)
            } else {
                None
            };
            queue.push_back(PooledConn {
                conn,
                last_used: Instant::now(),
            });
            ev
        };
        if let Some(old) = evicted {
            let _ = old.close();
        }
    }
}

impl Drop for KeepAlivePool {
    fn drop(&mut self) {
        self.close_all();
    }
}
