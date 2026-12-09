//! HTTP/1.1 (RFC 9112), over TLS.
//!
//! One connection carries one exchange at a time: a request the desk sent, then the response
//! that answers it. Its frames are those of [`codec::transport::http1`].
//!
//! - A request enters the wire only under its right ([`Connection::send`], on the path
//!   [`crate::gate`] states): the request the right's act is, written for this connection by
//!   [`codec::encode`], with the fields that authenticate it under the key the act names, made
//!   just before the write is asked for, and none where it names none. Its bytes go to the socket
//!   and to the tape, each credential on the tape as its marker; its parts are stamped with the
//!   reading the gate permitted it at, and its end with the reading after the write returned.
//! - The response's head is handed to the tape line by line as its lines arrive, each credential's
//!   value as its marker, then the head's end. An interim (1xx) response is a head alone, and the
//!   final response follows it.
//! - The body is handed over as it arrives, as its framing gives it (RFC 9112 section 6.3): a
//!   chunk's payload, or a slice of a body framed by its length or by the connection's close,
//!   then the body's end. Nothing is decoded here and no body is too large: [`codec::framing`]
//!   reads the exchange whole at the body's end.

use std::collections::BTreeMap;
use std::fmt;
use std::io::{self, Write as _};
use std::net::TcpStream;
use std::sync::Mutex;
use std::time::{Duration, SystemTime};

use codec::encode::{self, Bound};
use codec::http1::{body_framing, response_head, BodyFraming, ACCEPTED_CODINGS};
use codec::transport::http1::{
    ADDRESSES, BODY_END, BODY_PART, PARTIAL_OR_MALFORMED, PEER_VERIFICATION, REQUEST_END,
    REQUEST_PART, RESPONSE_HEAD_END, RESPONSE_HEAD_PART, TRANSPORT,
};
use codec::transport::{BodyEnd, Endpoints, PeerVerification};
use rustls::{ClientConnection, StreamOwned};
use tape::gate::Gate;
use tape::receipt::{Receipt, Shut};
use tape::record::{Seq, StreamId, Why};

use crate::auth::{line_ending, Header, ResponseLines};
use crate::buffer::Buffer;
use crate::gate::{self, Sent, Unit, Write};
use crate::head::{read_head, HeadFault, HeadKinds};
use crate::recording::{Opening, Recording};
use crate::ring::Ring;
use crate::tls::{connect_tls, Peer};

/// An HTTP/1.1 request: its method, its target, its header fields and its body. The transport
/// states `Host`, `Accept-Encoding` and `Content-Length` itself.
struct Request {
    method: String,
    target: String,
    headers: Vec<Header>,
    /// Its body, where it has one.
    body: Option<Vec<u8>>,
}

/// A request prepared for a connection: its method, and its bytes for the socket and for the
/// tape, each credential as its marker on the tape.
struct Prepared {
    method: String,
    wire: Vec<u8>,
    tape: Vec<u8>,
}

/// The fields the transport states of every request, which a request does not state itself.
const TRANSPORT_FIELDS: [&str; 4] = [
    "host",
    "accept-encoding",
    "content-length",
    "transfer-encoding",
];

/// The methods that give an enclosed body a meaning (RFC 9110 sections 9.3.3 to 9.3.4, RFC
/// 5789), whose requests state their length even when it is zero (RFC 9110 section 8.6).
const METHODS_WITH_CONTENT: [&str; 3] = ["POST", "PUT", "PATCH"];

/// The final response to a request, whole on the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Answer {
    pub status: u16,
    pub end: BodyEnd,
    /// The record of the body's end: the exchange is whole there.
    pub recorded: Seq,
    /// Whether the connection can carry another exchange.
    pub reusable: bool,
}

#[derive(Debug)]
pub enum Error {
    /// The tape takes nothing more.
    Tape(Shut),
    /// The connection was not made, in the transport's words; its stream ended for it.
    Connect(String),
    /// The request cannot be written as it is stated, in the transport's words.
    Request(String),
    /// No request is in flight on the connection, so no response is awaited.
    NotAsked,
    /// The transport observed a fault, which is on the tape at its extent; the stream ended for
    /// it.
    Fault(String),
    /// The socket's mode could not be set.
    Io(io::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Tape(shut) => write!(f, "the tape takes nothing more: {shut}"),
            Error::Connect(message) => write!(f, "the connection was not made: {message}"),
            Error::Request(message) => write!(f, "the request cannot be written: {message}"),
            Error::NotAsked => write!(f, "no request is in flight"),
            Error::Fault(message) => write!(f, "the exchange failed: {message}"),
            Error::Io(error) => write!(f, "the socket: {error}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<Shut> for Error {
    fn from(shut: Shut) -> Self {
        Error::Tape(shut)
    }
}

/// An HTTP/1.1 connection over TLS, and its stream on the tape.
pub struct Connection {
    tls: StreamOwned<ClientConnection, TcpStream>,
    recording: Recording,
    buffer: Buffer,
    host: String,
    /// The origin and the channel the connection's stream was opened for: the only acts it
    /// carries.
    origin: String,
    channel: String,
    /// Which of the run's connections this is: the endpoint it reaches, and its ordinal there.
    endpoint: String,
    ordinal: u64,
    /// The method of the request whose response is still to be read.
    asked: Option<String>,
    endpoints: Endpoints,
    peer_verification: PeerVerification,
}

impl Connection {
    /// A handle by which another thread shuts this connection's socket, ending a receive in
    /// progress however steadily its peer keeps sending ([`crate::tls::ShutdownHandle`]).
    pub fn shutdown_handle(&self) -> io::Result<crate::tls::ShutdownHandle> {
        crate::tls::ShutdownHandle::of(&self.tls.sock)
    }

    /// Open a stream and connect to the peer, recording the connection's addresses and the peer's
    /// verification (a failed one included).
    pub fn connect(
        receipt: &Receipt,
        opening: &Opening<'_>,
        peer: &Peer<'_>,
        host: &str,
        io_timeout: Option<Duration>,
    ) -> Result<Self, Error> {
        let mut recording = Recording::open(receipt, opening, TRANSPORT)?;
        let tls = match connect_tls(peer) {
            Ok(tls) => tls,
            Err(failed) => {
                if let Some(endpoints) = &failed.endpoints {
                    recording.received_now(ADDRESSES, endpoints.encode())?;
                }
                if let Some(verification) = &failed.peer_verification {
                    recording.received_now(PEER_VERIFICATION, verification.encode())?;
                }
                recording.end(Why::Failed(failed.message.clone()))?;
                return Err(Error::Connect(failed.message));
            }
        };
        recording.received_now(ADDRESSES, tls.endpoints.encode())?;
        recording.received_now(PEER_VERIFICATION, tls.peer_verification.encode())?;
        let timeouts = tls
            .stream
            .sock
            .set_read_timeout(io_timeout)
            .and_then(|()| tls.stream.sock.set_write_timeout(io_timeout));
        if let Err(error) = timeouts {
            let reason = format!("setting the socket's timeouts: {error}");
            recording.end(Why::Failed(reason.clone()))?;
            return Err(Error::Connect(reason));
        }
        Ok(Self {
            tls: tls.stream,
            recording,
            buffer: Buffer::default(),
            host: host.to_owned(),
            origin: opening.origin.to_owned(),
            channel: opening.channel.to_owned(),
            endpoint: opening.endpoint.to_owned(),
            ordinal: opening.ordinal,
            asked: None,
            endpoints: tls.endpoints,
            peer_verification: tls.peer_verification,
        })
    }

    pub fn endpoints(&self) -> &Endpoints {
        &self.endpoints
    }

    pub fn peer_verification(&self) -> &PeerVerification {
        &self.peer_verification
    }

    /// The connection's stream on the tape, while it is open.
    pub fn stream(&self) -> Option<StreamId> {
        self.recording.name()
    }

    /// Whether the connection can carry another exchange: its stream is open and no response is
    /// awaited on it.
    pub fn is_reusable(&self) -> bool {
        self.recording.is_open() && self.asked.is_none()
    }

    /// Prepare a request for this connection: its request line, `Host`, the request's fields,
    /// the content codings the reader decodes, its length where it has a body or its method gives
    /// one meaning, then its body.
    fn prepare(&self, request: &Request) -> Result<Prepared, Error> {
        for header in &request.headers {
            if TRANSPORT_FIELDS
                .iter()
                .any(|field| header.name.eq_ignore_ascii_case(field))
            {
                return Err(Error::Request(format!(
                    "the transport states {:?} itself",
                    header.name
                )));
            }
        }
        let mut wire = Vec::new();
        let mut tape = Vec::new();
        let mut both = |line: &str| {
            wire.extend_from_slice(line.as_bytes());
            tape.extend_from_slice(line.as_bytes());
        };
        both(&format!(
            "{} {} HTTP/1.1\r\n",
            request.method, request.target
        ));
        both(&format!("Host: {}\r\n", self.host));
        for header in &request.headers {
            wire.extend_from_slice(
                format!("{}: {}\r\n", header.name, header.wire_value()).as_bytes(),
            );
            tape.extend_from_slice(
                format!("{}: {}\r\n", header.name, header.tape_value()).as_bytes(),
            );
        }
        let mut both = |line: &str| {
            wire.extend_from_slice(line.as_bytes());
            tape.extend_from_slice(line.as_bytes());
        };
        both(&format!("Accept-Encoding: {ACCEPTED_CODINGS}\r\n"));
        let length = match &request.body {
            Some(body) => Some(body.len()),
            None => METHODS_WITH_CONTENT
                .iter()
                .any(|method| request.method == *method)
                .then_some(0),
        };
        if let Some(length) = length {
            both(&format!("Content-Length: {length}\r\n"));
        }
        both("\r\n");
        if let Some(body) = &request.body {
            wire.extend_from_slice(body);
            tape.extend_from_slice(body);
        }
        Ok(Prepared {
            method: request.method.clone(),
            wire,
            tape,
        })
    }

    /// Put an act on the wire under its right: the request the right's act is, written for this
    /// connection by [`codec::encode`], with the fields that authenticate it under the key the act
    /// names, made by the ring's key for the act's origin just before the write is asked for. An
    /// act that names no key goes unsigned, whatever the ring holds. The right is withheld before
    /// any byte is written where the connection cannot carry the act (its stream has ended, or a
    /// response is still awaited), where the act is not to this connection's origin on its channel,
    /// where it names a key the ring does not hold for its origin, where it does not encode as a
    /// request, and where its fields cannot be signed.
    pub fn send<R: Gate + Bound>(&mut self, right: R, ring: &Ring) -> Sent<R::Permit, R::Withheld> {
        if !self.recording.is_open() {
            return Err(gate::unready(right, "the connection's stream has ended"));
        }
        if self.asked.is_some() {
            return Err(gate::unready(
                right,
                "the response to the request before is still to be read",
            ));
        }
        if let Some(reason) = gate::not_of(
            &right,
            &self.origin,
            &self.channel,
            &self.endpoint,
            self.ordinal,
        ) {
            return Err(gate::unready(right, reason));
        }
        let signer = match right.credential() {
            Some(credential) => match ring.signer(right.origin(), credential) {
                Some(held) => Some(held),
                None => {
                    let reason = format!(
                        "no key is held for {} under the credential {credential}",
                        right.origin()
                    );
                    return Err(gate::unready(right, reason));
                }
            },
            None => None,
        };
        let (method, target, fields, body) =
            match encode::unit(TRANSPORT, right.grammar(), right.act()) {
                Ok(encode::Unit::Http {
                    method,
                    target,
                    fields,
                    body,
                }) => (method, target, fields, body),
                Ok(
                    encode::Unit::Text(_)
                    | encode::Unit::Datagram(_)
                    | encode::Unit::Command(_)
                    | encode::Unit::Session(_),
                ) => return Err(gate::unready(right, "the act is no request")),
                Err(refusal) => {
                    let reason = format!("the act does not encode as a request: {refusal}");
                    return Err(gate::unready(right, reason));
                }
            };
        let mut headers: Vec<Header> = fields
            .into_iter()
            .map(|(name, value)| Header::plain(name, value))
            .collect();
        if let Some(held) = signer {
            match held.headers(&method, &self.host, &target, SystemTime::now()) {
                Ok(signed) => headers.extend(signed),
                Err(error) => {
                    let reason = format!("signing the request: {error}");
                    return Err(gate::unready(right, reason));
                }
            }
        }
        let request = Request {
            method,
            target,
            headers,
            body,
        };
        let Prepared { method, wire, tape } = match self.prepare(&request) {
            Ok(prepared) => prepared,
            Err(error) => return Err(gate::unready(right, error.to_string())),
        };
        let tls = &mut self.tls;
        let sent = gate::attempt(
            right,
            &mut self.recording,
            Unit {
                part: REQUEST_PART,
                end: REQUEST_END,
                end_bytes: Vec::new(),
            },
            &tape,
            || {
                tls.write_all(&wire)?;
                tls.flush()
            },
        );
        if let Ok(attempted) = &sent {
            match attempted.write {
                Write::Whole { .. } => self.asked = Some(method),
                Write::Failed { .. } => {}
            }
        }
        sent
    }

    /// Read the response to the request in flight, handing the tape each of its frames as it
    /// arrives: the final response, after any interim one.
    pub fn receive(&mut self) -> Result<Answer, Error> {
        let Some(method) = self.asked.take() else {
            return Err(Error::NotAsked);
        };
        let head = loop {
            let raw = match read_head(
                &mut self.tls,
                &mut self.buffer,
                &self.recording,
                &HeadKinds {
                    part: RESPONSE_HEAD_PART,
                    end: RESPONSE_HEAD_END,
                },
            ) {
                Ok(raw) => raw,
                Err(HeadFault::Tape(shut)) => return Err(Error::Tape(shut)),
                Err(HeadFault::Closed { observed }) => {
                    return Err(self.fail(
                        "the connection closed before the response's head ended".to_owned(),
                        observed,
                    ))
                }
                Err(HeadFault::Io { error, observed }) => {
                    return Err(self.fail(format!("reading the response's head: {error}"), observed))
                }
            };
            let head = match response_head(&raw) {
                Ok(head) => head,
                Err(refusal) => {
                    return Err(self.fail(
                        format!("the response's head is not of HTTP/1.1: {refusal}"),
                        Vec::new(),
                    ))
                }
            };
            if head.status == 101 {
                return Err(self.fail(
                    "a 101 (Switching Protocols) answers no request this transport sends"
                        .to_owned(),
                    Vec::new(),
                ));
            }
            if (100..200).contains(&head.status) {
                continue;
            }
            break head;
        };
        let framing = match body_framing(&method, head.status, &head.headers) {
            Ok(framing) => framing,
            Err(refusal) => {
                return Err(self.fail(
                    format!("the response's body cannot be framed: {refusal}"),
                    Vec::new(),
                ))
            }
        };
        let end = match framing {
            BodyFraming::NoBody => BodyEnd::NoBody,
            BodyFraming::Length(length) => {
                self.read_body_bytes(length, "the body")?;
                BodyEnd::StatedLength(length)
            }
            BodyFraming::Chunked => self.read_chunked()?,
            BodyFraming::ToClose => self.read_to_close()?,
        };
        let recorded = self.recording.received_now(BODY_END, end.encode())?;
        let closes = head.closes || framing == BodyFraming::ToClose;
        if closes {
            self.recording.end(Why::Origin)?;
        }
        Ok(Answer {
            status: head.status,
            end,
            recorded,
            reusable: !closes,
        })
    }

    /// Whether this idle connection is still open and quiet. One the origin closed, or on which
    /// bytes arrived that answer no request, ends here.
    pub fn probe(&mut self) -> Result<bool, Error> {
        if !self.is_reusable() {
            return Ok(false);
        }
        if !self.buffer.is_empty() {
            let observed = self.buffer.take_all();
            return self.unsolicited(observed);
        }
        self.tls.sock.set_nonblocking(true).map_err(Error::Io)?;
        let read = self.buffer.fill(&mut self.tls);
        self.tls.sock.set_nonblocking(false).map_err(Error::Io)?;
        match read {
            Err(error) if error.kind() == io::ErrorKind::WouldBlock => Ok(true),
            Ok(0) => {
                self.recording.end(Why::Origin)?;
                Ok(false)
            }
            Ok(_) => {
                let observed = self.buffer.take_all();
                self.unsolicited(observed)
            }
            Err(error) => {
                match self.fail(format!("probing the idle connection: {error}"), Vec::new()) {
                    Error::Tape(shut) => Err(Error::Tape(shut)),
                    Error::Fault(_)
                    | Error::Connect(_)
                    | Error::Request(_)
                    | Error::NotAsked
                    | Error::Io(_) => Ok(false),
                }
            }
        }
    }

    fn unsolicited(&mut self, observed: Vec<u8>) -> Result<bool, Error> {
        match self.fail(
            "bytes arrived on the idle connection that answer no request".to_owned(),
            observed,
        ) {
            Error::Tape(shut) => Err(Error::Tape(shut)),
            Error::Fault(_)
            | Error::Connect(_)
            | Error::Request(_)
            | Error::NotAsked
            | Error::Io(_) => Ok(false),
        }
    }

    /// End the connection by the desk's rule.
    pub fn close(mut self) -> Result<(), Shut> {
        if self.recording.is_open() {
            self.recording.end(Why::Desk)?;
        }
        Ok(())
    }

    /// A fault, recorded at its extent, and the stream's end for it.
    fn fail(&mut self, reason: String, observed: Vec<u8>) -> Error {
        self.asked = None;
        if let Err(shut) = self
            .recording
            .fault(PARTIAL_OR_MALFORMED, &reason, observed)
        {
            return Error::Tape(shut);
        }
        if let Err(shut) = self.recording.end(Why::Failed(reason.clone())) {
            return Error::Tape(shut);
        }
        Error::Fault(reason)
    }

    /// Wait until bytes are available; `what` names what is being read, for a fault.
    fn await_bytes(&mut self, what: &str) -> Result<(), Error> {
        if !self.buffer.is_empty() {
            return Ok(());
        }
        match self.buffer.fill(&mut self.tls) {
            Ok(0) => Err(self.fail(format!("the connection closed within {what}"), Vec::new())),
            Ok(_) => Ok(()),
            Err(error) => Err(self.fail(format!("reading {what}: {error}"), Vec::new())),
        }
    }

    /// Hand over `length` bytes of the body as they arrive.
    fn read_body_bytes(&mut self, length: u64, what: &str) -> Result<(), Error> {
        let mut remaining = length;
        while remaining > 0 {
            self.await_bytes(what)?;
            let available =
                u64::try_from(self.buffer.available().len()).expect("a length fits 64 bits");
            let count =
                usize::try_from(remaining.min(available)).expect("no more than is in memory");
            let part = self.buffer.take(count);
            self.recording.received_now(BODY_PART, part)?;
            remaining -= u64::try_from(count).expect("a length fits 64 bits");
        }
        Ok(())
    }

    /// One line, through its ending, held whole: a chunk's size line, or a trailer field.
    fn read_line(&mut self, what: &str) -> Result<Vec<u8>, Error> {
        loop {
            if let Some(at) = self
                .buffer
                .available()
                .iter()
                .position(|byte| *byte == b'\n')
            {
                return Ok(self.buffer.take(at + 1));
            }
            match self.buffer.fill(&mut self.tls) {
                Ok(0) => {
                    let observed = self.buffer.take_all();
                    return Err(self.fail(format!("the connection closed within {what}"), observed));
                }
                Ok(_) => {}
                Err(error) => {
                    let observed = self.buffer.take_all();
                    return Err(self.fail(format!("reading {what}: {error}"), observed));
                }
            }
        }
    }

    /// A body in the chunked transfer coding (RFC 9112 section 7.1): each chunk's payload handed
    /// over as it arrives, then the trailer section.
    fn read_chunked(&mut self) -> Result<BodyEnd, Error> {
        let mut total: u64 = 0;
        loop {
            let line = self.read_line("a chunk's size line")?;
            let size = match chunk_size(&line) {
                Ok(size) => size,
                Err(reason) => return Err(self.fail(reason, line)),
            };
            if size == 0 {
                let mut trailers = Vec::new();
                let mut lines = ResponseLines::trailers();
                loop {
                    let trailer = self.read_line("the trailer section")?;
                    // The empty line ends the message; the trailer section is the field lines
                    // before it (RFC 9112 section 7.1.2).
                    if line_ending(&trailer).0.is_empty() {
                        return Ok(BodyEnd::FinalChunk {
                            total_bytes: total,
                            trailers,
                        });
                    }
                    trailers.extend_from_slice(&lines.on_tape(&trailer));
                }
            }
            self.read_body_bytes(size, "a chunk")?;
            total = match total.checked_add(size) {
                Some(total) => total,
                None => {
                    return Err(
                        self.fail("the body's chunks sum past 64 bits".to_owned(), Vec::new())
                    )
                }
            };
            let ending = self.read_line("the line end after a chunk")?;
            if !line_ending(&ending).0.is_empty() {
                return Err(self.fail(
                    "a chunk's payload is not followed by a line end".to_owned(),
                    ending,
                ));
            }
        }
    }

    /// A body framed by the connection's close: what arrives until the origin closes it, which,
    /// over TLS, is its close_notify.
    fn read_to_close(&mut self) -> Result<BodyEnd, Error> {
        let mut total: u64 = 0;
        loop {
            if !self.buffer.is_empty() {
                let part = self.buffer.take_all();
                total += u64::try_from(part.len()).expect("a length fits 64 bits");
                self.recording.received_now(BODY_PART, part)?;
                continue;
            }
            match self.buffer.fill(&mut self.tls) {
                Ok(0) => return Ok(BodyEnd::ConnectionClose { total_bytes: total }),
                Ok(_) => {}
                Err(error) => {
                    return Err(self.fail(
                        format!("reading a body framed by the connection's close: {error}"),
                        Vec::new(),
                    ))
                }
            }
        }
    }
}

/// A chunk's size (RFC 9112 section 7.1): the hexadecimal digits before its extensions, if any.
fn chunk_size(line: &[u8]) -> Result<u64, String> {
    let (content, _) = line_ending(line);
    let size = content
        .split(|byte| *byte == b';')
        .next()
        .expect("a split yields at least one piece");
    let trailing = size
        .iter()
        .rev()
        .take_while(|byte| matches!(byte, b' ' | b'\t'))
        .count();
    let digits = &size[..size.len() - trailing];
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_hexdigit) {
        return Err("a chunk's size is not hexadecimal digits".to_owned());
    }
    let text = std::str::from_utf8(digits).expect("hexadecimal digits are ASCII");
    u64::from_str_radix(text, 16).map_err(|error| format!("a chunk's size: {error}"))
}

/// The connections of one origin and channel at one peer.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PoolKey {
    pub connect_addr: String,
    pub server_name: String,
    pub origin: String,
    pub channel: String,
}

/// Connections kept open between exchanges (RFC 9112 section 9.3), by their key.
#[derive(Default)]
pub struct Pool {
    idle: Mutex<BTreeMap<PoolKey, Vec<Connection>>>,
}

impl Pool {
    /// An open, quiet connection for `key`, the one used last first, where there is one. Each
    /// idle connection is probed, and one found closed ends.
    pub fn checkout(&self, key: &PoolKey) -> Result<Option<Connection>, Error> {
        loop {
            let candidate = {
                let mut idle = self.idle.lock().expect("no thread panics holding the pool");
                match idle.get_mut(key) {
                    Some(connections) => connections.pop(),
                    None => None,
                }
            };
            let Some(mut connection) = candidate else {
                return Ok(None);
            };
            if connection.probe()? {
                return Ok(Some(connection));
            }
        }
    }

    /// Keep a connection for its key, where it can carry another exchange; end it by the desk's
    /// rule where it is open and cannot.
    pub fn checkin(&self, key: PoolKey, connection: Connection) -> Result<(), Shut> {
        if !connection.is_reusable() {
            return connection.close();
        }
        self.idle
            .lock()
            .expect("no thread panics holding the pool")
            .entry(key)
            .or_default()
            .push(connection);
        Ok(())
    }

    /// The connections idle for `key`.
    pub fn idle_count(&self, key: &PoolKey) -> usize {
        match self
            .idle
            .lock()
            .expect("no thread panics holding the pool")
            .get(key)
        {
            Some(connections) => connections.len(),
            None => 0,
        }
    }

    /// End every idle connection by the desk's rule.
    pub fn close_all(&self) -> Result<(), Shut> {
        let idle =
            std::mem::take(&mut *self.idle.lock().expect("no thread panics holding the pool"));
        for connection in idle.into_values().flatten() {
            connection.close()?;
        }
        Ok(())
    }
}
