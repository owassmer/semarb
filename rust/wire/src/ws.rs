//! The WebSocket Protocol (RFC 6455), over TLS, with no extension offered.
//!
//! A stream's frames are those of [`codec::transport::ws`].
//!
//! - The upgrade request is the transport's own, recorded whole once written, each credential as
//!   its marker. The upgrade response's head is handed over line by line as it arrives, then its
//!   end, and is held to RFC 6455 section 4.1 before any frame is read.
//! - A data message's payload is handed over as it arrives, each frame's bytes as they come in
//!   parts no larger than the read buffer, then the message's end, which states its opcode. A
//!   text message is checked as UTF-8 as it arrives (RFC 6455 section 8.1), and the connection
//!   fails at the first invalid byte, with the parts before it on the tape.
//! - A control frame is whole by its length, at most 125 bytes. A ping is answered with a pong at
//!   once, and an origin's close with the desk's side's close.
//! - A data message the desk sends is an act: it enters the wire only under its right
//!   ([`Connection::send`], on the path [`crate::gate`] states), the act the right is bound to,
//!   written as a text message for this stream by [`codec::encode`], under the key the
//!   connection's upgrade went under.

use std::fmt;
use std::io::{self, Write as _};
use std::net::TcpStream;
use std::time::{Duration, SystemTime};

use aws_lc_rs::digest::{digest, SHA1_FOR_LEGACY_USE_ONLY};
use base64::Engine as _;
use codec::encode::{self, Bound};
use codec::http1::{response_head, ResponseHead};
use codec::transport::ws::{
    ADDRESSES, BACKLOG, CLOSE, MESSAGE_END, MESSAGE_PART, OPCODE_BINARY, OPCODE_TEXT,
    PARTIAL_OR_MALFORMED, PEER_VERIFICATION, PING, PONG, TRANSPORT, UPGRADE_REQUEST,
    UPGRADE_RESPONSE_END, UPGRADE_RESPONSE_PART,
};
use codec::transport::{Endpoints, PeerVerification};
use rustls::{ClientConnection, StreamOwned};
use tape::gate::Gate;
use tape::receipt::{Receipt, Shut};
use tape::record::{Seq, StreamId, Why};

use crate::auth::Header;
use crate::backlog::{socket_pending_bytes, Backlog};
use crate::buffer::Buffer;
use crate::gate::{self, Sent, Unit};
use crate::head::{read_head, HeadFault, HeadKinds};
use crate::poll::{Ready, WakeablePoll};
use crate::recording::{Opening, Recording};
use crate::ring::Held;
use crate::tls::{connect_tls, Peer};

/// RFC 6455 section 1.3.
const GUID: &[u8] = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11";

/// The status codes a close frame may carry (RFC 6455 section 7.4 and the IANA registry it
/// establishes): those defined for use in a close frame, and those reserved for libraries,
/// frameworks and applications.
fn is_close_code(code: u16) -> bool {
    matches!(code, 1000..=1003 | 1007..=1014 | 3000..=4999)
}

/// A protocol error (RFC 6455 section 7.4.1).
const PROTOCOL_ERROR: u16 = 1002;
/// Data in a message that is not consistent with its type: invalid UTF-8 in a text message.
const INVALID_PAYLOAD: u16 = 1007;

/// What an upgrade asks for: the target and the `Host` it names, the subprotocols it offers, and
/// each further header of its own. The fields that authenticate it are made as it is written,
/// under the key the connection goes under ([`Connection::connect`]).
#[derive(Debug, Clone, Copy)]
pub struct Upgrade<'a> {
    pub host: &'a str,
    pub target: &'a str,
    pub headers: &'a [Header],
    pub subprotocols: &'a [&'a str],
}

/// A data message's type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Opcode {
    Text,
    Binary,
}

impl Opcode {
    fn byte(self) -> u8 {
        match self {
            Opcode::Text => OPCODE_TEXT,
            Opcode::Binary => OPCODE_BINARY,
        }
    }
}

/// What one read of the stream brought, already on the tape.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Event {
    /// Payload bytes of a data message that is not yet whole.
    Part,
    /// A data message is whole: its end, and its last bytes where they arrived in this read.
    Message(Opcode),
    /// A ping, which was answered.
    Ping,
    Pong,
    /// The origin's close frame, which the desk's side answered where it had not closed first.
    Close,
}

#[derive(Debug)]
pub enum Error {
    /// The tape takes nothing more.
    Tape(Shut),
    /// The connection was not made, in the transport's words; its stream ended for it.
    Connect(String),
    /// The origin did not upgrade the connection as RFC 6455 section 4.1 requires, in the
    /// transport's words; the stream ended for it.
    Upgrade(String),
    /// A message cannot be sent as it is stated.
    Request(String),
    /// The stream had ended before this call.
    Ended,
    /// The origin closed the connection after the close handshake; the stream ended for it.
    Closed,
    /// The transport observed a fault, which is on the tape at its extent; the stream ended for
    /// it.
    Fault(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Tape(shut) => write!(f, "the tape takes nothing more: {shut}"),
            Error::Connect(message) => write!(f, "the connection was not made: {message}"),
            Error::Upgrade(message) => write!(f, "the upgrade failed: {message}"),
            Error::Request(message) => write!(f, "the message cannot be sent: {message}"),
            Error::Ended => write!(f, "the stream has ended"),
            Error::Closed => write!(f, "the origin closed the connection"),
            Error::Fault(message) => write!(f, "the connection failed: {message}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<Shut> for Error {
    fn from(shut: Shut) -> Self {
        Error::Tape(shut)
    }
}

/// The frame whose payload is being read: how much of it is still to come, and whether it is
/// its message's last.
#[derive(Debug, Clone, Copy)]
struct DataFrame {
    remaining: u64,
    fin: bool,
}

/// The data message whose frames are being read: its type, and, of a text message, the bytes at
/// the end of what arrived that do not yet complete a UTF-8 code point.
struct Reading {
    opcode: Opcode,
    carry: Vec<u8>,
}

/// A WebSocket connection over TLS, and its stream on the tape.
pub struct Connection {
    tls: StreamOwned<ClientConnection, TcpStream>,
    recording: Recording,
    backlog: Backlog,
    buffer: Buffer,
    frame: Option<DataFrame>,
    message: Option<Reading>,
    /// The desk's side has sent its close frame.
    closed_here: bool,
    /// The origin has sent its close frame.
    closed_there: bool,
    protocol: Option<String>,
    endpoints: Endpoints,
    peer_verification: PeerVerification,
    /// The origin and the channel the connection's stream was opened for: the only acts it
    /// carries.
    origin: String,
    channel: String,
    /// Which of the run's connections this is: the endpoint it reaches, and its ordinal there.
    endpoint: String,
    ordinal: u64,
    /// The key the upgrade went under, by its credential, or none: every act on the connection
    /// goes under it.
    credential: Option<String>,
}

/// `Sec-WebSocket-Accept` for a key (RFC 6455 section 1.3).
pub fn accept_key(key: &str) -> String {
    let mut input = Vec::with_capacity(key.len() + GUID.len());
    input.extend_from_slice(key.as_bytes());
    input.extend_from_slice(GUID);
    base64::engine::general_purpose::STANDARD.encode(digest(&SHA1_FOR_LEGACY_USE_ONLY, &input))
}

/// A client's frame (RFC 6455 section 5.2): final, of `opcode`, its payload masked with `mask`.
fn client_frame(opcode: u8, payload: &[u8], mask: [u8; 4]) -> Vec<u8> {
    let mut frame = Vec::with_capacity(14 + payload.len());
    frame.push(0x80 | opcode);
    let length = payload.len();
    match (u8::try_from(length), u16::try_from(length)) {
        (Ok(short), _) if short < 126 => frame.push(0x80 | short),
        (_, Ok(medium)) => {
            frame.push(0x80 | 126);
            frame.extend_from_slice(&medium.to_be_bytes());
        }
        (_, Err(_)) => {
            frame.push(0x80 | 127);
            frame.extend_from_slice(
                &u64::try_from(length)
                    .expect("a length in memory fits 64 bits")
                    .to_be_bytes(),
            );
        }
    }
    frame.extend_from_slice(&mask);
    frame.extend(
        payload
            .iter()
            .zip(mask.iter().cycle())
            .map(|(byte, key)| byte ^ key),
    );
    frame
}

fn masking_key() -> Result<[u8; 4], String> {
    let mut mask = [0u8; 4];
    getrandom::fill(&mut mask).map_err(|error| format!("a masking key: {error}"))?;
    Ok(mask)
}

/// The upgrade request (RFC 6455 section 4.1): for the socket, and for the tape with each
/// credential as its marker.
fn upgrade_request(upgrade: &Upgrade<'_>, key: &str) -> (Vec<u8>, Vec<u8>) {
    let mut base = format!(
        "GET {} HTTP/1.1\r\nHost: {}\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n\
         Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: 13\r\n",
        upgrade.target, upgrade.host
    );
    if !upgrade.subprotocols.is_empty() {
        base.push_str(&format!(
            "Sec-WebSocket-Protocol: {}\r\n",
            upgrade.subprotocols.join(", ")
        ));
    }
    let mut wire = base.clone().into_bytes();
    let mut tape = base.into_bytes();
    for header in upgrade.headers {
        wire.extend_from_slice(format!("{}: {}\r\n", header.name, header.wire_value()).as_bytes());
        tape.extend_from_slice(format!("{}: {}\r\n", header.name, header.tape_value()).as_bytes());
    }
    wire.extend_from_slice(b"\r\n");
    tape.extend_from_slice(b"\r\n");
    (wire, tape)
}

/// Every value of the fields of a name, compared whole without regard to case.
fn field_values<'a>(head: &'a ResponseHead, name: &'a str) -> impl Iterator<Item = &'a str> + 'a {
    head.headers
        .iter()
        .filter(move |(field, _)| field.eq_ignore_ascii_case(name))
        .map(|(_, value)| value.as_str())
}

/// The upgrade response held to RFC 6455 section 4.1: the subprotocol it chose, if any, or why it
/// fails.
fn upgraded(head: &ResponseHead, accept: &str, offered: &[&str]) -> Result<Option<String>, String> {
    if head.status != 101 {
        return Err(format!("the response's status is {}, not 101", head.status));
    }
    if !field_values(head, "upgrade").any(|value| value.eq_ignore_ascii_case("websocket")) {
        return Err("no Upgrade field states websocket".to_owned());
    }
    if !field_values(head, "connection")
        .flat_map(|value| value.split(','))
        .any(|option| option.trim().eq_ignore_ascii_case("upgrade"))
    {
        return Err("no Connection field states upgrade".to_owned());
    }
    if !field_values(head, "sec-websocket-accept").any(|value| value == accept) {
        return Err("no Sec-WebSocket-Accept field is the key's".to_owned());
    }
    if let Some(extensions) =
        field_values(head, "sec-websocket-extensions").find(|value| !value.is_empty())
    {
        return Err(format!(
            "the origin chose an extension none was offered: {extensions:?}"
        ));
    }
    let mut chosen = field_values(head, "sec-websocket-protocol");
    let protocol = chosen.next();
    if chosen.next().is_some() {
        return Err("the origin chose more than one subprotocol".to_owned());
    }
    match protocol {
        None => Ok(None),
        Some(protocol) if offered.contains(&protocol) => Ok(Some(protocol.to_owned())),
        Some(protocol) => Err(format!(
            "the origin chose the subprotocol {protocol:?}, which was not offered"
        )),
    }
}

/// A text message's bytes checked as they arrive: `carry` holds the bytes after its last whole
/// code point, which the next bytes complete. Whether the bytes are UTF-8 so far.
fn utf8_so_far(carry: &mut Vec<u8>, bytes: &[u8]) -> bool {
    carry.extend_from_slice(bytes);
    match std::str::from_utf8(carry) {
        Ok(_) => {
            carry.clear();
            true
        }
        Err(error) => match error.error_len() {
            Some(_) => false,
            None => {
                let whole = error.valid_up_to();
                carry.drain(..whole);
                true
            }
        },
    }
}

impl Connection {
    /// A handle by which another thread shuts this connection's socket, ending a read or write in
    /// progress ([`crate::tls::ShutdownHandle`]).
    pub fn shutdown_handle(&self) -> io::Result<crate::tls::ShutdownHandle> {
        crate::tls::ShutdownHandle::of(&self.tls.sock)
    }

    /// Open a stream, connect to the peer, and upgrade the connection: the connection's addresses,
    /// the peer's verification, the upgrade request and the upgrade response's head go on the tape
    /// before any frame is read. Where the connection goes under a key, the upgrade is signed with
    /// it as it is written, and every act on the connection goes under that key; where it goes
    /// under none, the upgrade is unsigned and so is every act on it. `io_timeout` bounds every
    /// read and write on the socket, the upgrade's included: a frame that has begun and stalls
    /// that long is a fault, and a stream at rest is waited on by its owner's poll, not by a read.
    pub fn connect(
        receipt: &Receipt,
        opening: &Opening<'_>,
        peer: &Peer<'_>,
        upgrade: &Upgrade<'_>,
        signer: Option<&Held>,
        io_timeout: Option<Duration>,
    ) -> Result<Self, Error> {
        let mut recording = Recording::open(receipt, opening, TRANSPORT)?;
        let mut tls = match connect_tls(peer) {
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

        let mut key = [0u8; 16];
        if let Err(error) = getrandom::fill(&mut key) {
            let reason = format!("the upgrade's key: {error}");
            recording.end(Why::Failed(reason.clone()))?;
            return Err(Error::Connect(reason));
        }
        let key = base64::engine::general_purpose::STANDARD.encode(key);
        let signed = match signer {
            Some(held) => {
                match held.headers("GET", upgrade.host, upgrade.target, SystemTime::now()) {
                    Ok(signed) => signed,
                    Err(error) => {
                        let reason = format!("signing the upgrade: {error}");
                        recording.end(Why::Failed(reason.clone()))?;
                        return Err(Error::Connect(reason));
                    }
                }
            }
            None => Vec::new(),
        };
        let mut headers = upgrade.headers.to_vec();
        headers.extend(signed);
        let (wire, tape) = upgrade_request(
            &Upgrade {
                headers: &headers,
                ..*upgrade
            },
            &key,
        );
        if let Err(error) = tls
            .stream
            .write_all(&wire)
            .and_then(|()| tls.stream.flush())
        {
            let reason = format!("writing the upgrade request: {error}");
            recording.end(Why::Failed(reason.clone()))?;
            return Err(Error::Connect(reason));
        }
        recording.sent(UPGRADE_REQUEST, tape, recording.now())?;

        let mut buffer = Buffer::default();
        let failure = match read_head(
            &mut tls.stream,
            &mut buffer,
            &recording,
            &HeadKinds {
                part: UPGRADE_RESPONSE_PART,
                end: UPGRADE_RESPONSE_END,
            },
        ) {
            Err(HeadFault::Tape(shut)) => return Err(Error::Tape(shut)),
            Err(HeadFault::Closed { observed }) => (
                "the connection closed before the upgrade response's head ended".to_owned(),
                observed,
            ),
            Err(HeadFault::Io { error, observed }) => (
                format!("reading the upgrade response's head: {error}"),
                observed,
            ),
            Ok(raw) => match response_head(&raw) {
                Err(refusal) => (
                    format!("the upgrade response's head is not of HTTP/1.1: {refusal}"),
                    Vec::new(),
                ),
                Ok(head) => match upgraded(&head, &accept_key(&key), upgrade.subprotocols) {
                    Err(reason) => (reason, Vec::new()),
                    Ok(protocol) => {
                        return Ok(Self {
                            tls: tls.stream,
                            recording,
                            backlog: Backlog::new(BACKLOG),
                            buffer,
                            frame: None,
                            message: None,
                            closed_here: false,
                            closed_there: false,
                            protocol,
                            endpoints: tls.endpoints,
                            peer_verification: tls.peer_verification,
                            origin: opening.origin.to_owned(),
                            channel: opening.channel.to_owned(),
                            endpoint: opening.endpoint.to_owned(),
                            ordinal: opening.ordinal,
                            credential: signer.map(|held| held.fingerprint().to_owned()),
                        })
                    }
                },
            },
        };
        let (reason, observed) = failure;
        recording.fault(PARTIAL_OR_MALFORMED, &reason, observed)?;
        recording.end(Why::Failed(reason.clone()))?;
        Err(Error::Upgrade(reason))
    }

    pub fn endpoints(&self) -> &Endpoints {
        &self.endpoints
    }

    pub fn peer_verification(&self) -> &PeerVerification {
        &self.peer_verification
    }

    /// The subprotocol the origin chose, if it chose one.
    pub fn protocol(&self) -> Option<&str> {
        self.protocol.as_deref()
    }

    /// The connection's stream on the tape, while it is open.
    pub fn stream(&self) -> Option<StreamId> {
        self.recording.name()
    }

    /// Wait until bytes are ready to read, the socket fails, the wake handle wakes this thread,
    /// or `timeout` passes.
    pub fn wait(&self, poll: &WakeablePoll, timeout: Option<Duration>) -> io::Result<Ready> {
        if !self.buffer.is_empty() {
            return Ok(Ready {
                socket_readable: true,
                socket_hangup_or_err: false,
                woken: false,
            });
        }
        poll.wait(&self.tls.sock, timeout)
    }

    /// Put an act on the wire under its right, as a text message: the act the right is bound to,
    /// written for this stream by [`codec::encode`] and masked with a fresh key (RFC 6455 section
    /// 5.3). The right is withheld before any byte is written where the connection cannot carry
    /// the act (its stream has ended, or either side has closed), where the act is not to this
    /// connection's origin on its channel, where it goes under another key than the connection's
    /// upgrade went under (or under one where the upgrade went under none), and where it does not
    /// encode as a message.
    pub fn send<R: Gate + Bound>(&mut self, right: R) -> Sent<R::Permit, R::Withheld> {
        if !self.recording.is_open() {
            return Err(gate::unready(right, "the connection's stream has ended"));
        }
        if self.closed_here || self.closed_there {
            return Err(gate::unready(right, "the WebSocket is closing"));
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
        if right.credential() != self.credential.as_deref() {
            return Err(gate::unready(
                right,
                "the act goes under another key than the connection's upgrade went under",
            ));
        }
        let text = match encode::unit(TRANSPORT, right.grammar(), right.act()) {
            Ok(encode::Unit::Text(text)) => text,
            Ok(
                encode::Unit::Http { .. }
                | encode::Unit::Datagram(_)
                | encode::Unit::Command(_)
                | encode::Unit::Session(_),
            ) => return Err(gate::unready(right, "the act is no message")),
            Err(refusal) => {
                let reason = format!("the act does not encode as a message: {refusal}");
                return Err(gate::unready(right, reason));
            }
        };
        let mask = match masking_key() {
            Ok(mask) => mask,
            Err(reason) => return Err(gate::unready(right, reason)),
        };
        let opcode = Opcode::Text.byte();
        let frame = client_frame(opcode, text.as_bytes(), mask);
        let tls = &mut self.tls;
        gate::attempt(
            right,
            &mut self.recording,
            Unit {
                part: MESSAGE_PART,
                end: MESSAGE_END,
                end_bytes: vec![opcode],
            },
            text.as_bytes(),
            || {
                tls.write_all(&frame)?;
                tls.flush()
            },
        )
    }

    /// Send a ping, the transport's own.
    pub fn ping(&mut self, payload: &[u8]) -> Result<Seq, Error> {
        if payload.len() > 125 {
            return Err(Error::Request(
                "a ping's payload is at most 125 bytes".to_owned(),
            ));
        }
        self.control(0x9, PING, payload)
    }

    /// Send the desk's side's close frame (RFC 6455 section 5.5.1), the transport's own. The
    /// origin's close, and its closing of the connection, are then read as they come.
    pub fn close(&mut self, code: u16, reason: &str) -> Result<Seq, Error> {
        if !is_close_code(code) {
            return Err(Error::Request(format!(
                "{code} is no close frame's status code"
            )));
        }
        let mut payload = code.to_be_bytes().to_vec();
        payload.extend_from_slice(reason.as_bytes());
        if payload.len() > 125 {
            return Err(Error::Request(
                "a close frame's payload is at most 125 bytes".to_owned(),
            ));
        }
        let seq = self.control(0x8, CLOSE, &payload)?;
        self.closed_here = true;
        Ok(seq)
    }

    /// End the stream by the desk's rule, with no close handshake.
    pub fn end(mut self) -> Result<(), Shut> {
        if self.recording.is_open() {
            let at = self.recording.now();
            self.backlog.close(at, &self.recording)?;
            self.recording.end_at(Why::Desk, at)?;
        }
        Ok(())
    }

    /// Write a control frame of the transport's own, and record it once written.
    fn control(&mut self, opcode: u8, kind: u8, payload: &[u8]) -> Result<Seq, Error> {
        if !self.recording.is_open() {
            return Err(Error::Ended);
        }
        let mask = masking_key().map_err(Error::Request)?;
        let frame = client_frame(opcode, payload, mask);
        if let Err(error) = self.tls.write_all(&frame).and_then(|()| self.tls.flush()) {
            return Err(self.fail(
                None,
                format!("writing a control frame: {error}"),
                Vec::new(),
            ));
        }
        Ok(self
            .recording
            .sent(kind, payload.to_vec(), self.recording.now())?)
    }

    /// A fault, recorded at its extent; the desk's side's close with `code` where the connection
    /// was established and can still carry it (RFC 6455 section 7.1.7); and the stream's end.
    fn fail(&mut self, code: Option<u16>, reason: String, observed: Vec<u8>) -> Error {
        self.frame = None;
        self.message = None;
        if let Err(shut) = self
            .recording
            .fault(PARTIAL_OR_MALFORMED, &reason, observed)
        {
            return Error::Tape(shut);
        }
        if let (Some(code), false) = (code, self.closed_here) {
            self.closed_here = true;
            if let Ok(mask) = masking_key() {
                let payload = code.to_be_bytes();
                let frame = client_frame(0x8, &payload, mask);
                if self
                    .tls
                    .write_all(&frame)
                    .and_then(|()| self.tls.flush())
                    .is_ok()
                {
                    if let Err(shut) =
                        self.recording
                            .sent(CLOSE, payload.to_vec(), self.recording.now())
                    {
                        return Error::Tape(shut);
                    }
                }
            }
        }
        let at = self.recording.now();
        if let Err(shut) = self.backlog.close(at, &self.recording) {
            return Error::Tape(shut);
        }
        if let Err(shut) = self.recording.end_at(Why::Failed(reason.clone()), at) {
            return Error::Tape(shut);
        }
        Error::Fault(reason)
    }

    fn observe_backlog(&mut self) -> Result<(), Shut> {
        let at = self.recording.now();
        let buffered = u64::try_from(self.buffer.available().len()).expect("a length fits 64 bits");
        self.backlog.observe(
            buffered,
            socket_pending_bytes(&self.tls.sock),
            at,
            &self.recording,
        )
    }

    /// Wait until `count` bytes are available: within a frame, where the connection's close is
    /// a fault.
    fn await_bytes(&mut self, count: usize, what: &str) -> Result<(), Error> {
        while self.buffer.available().len() < count {
            match self.buffer.fill(&mut self.tls) {
                Ok(0) => {
                    let observed = self.buffer.take_all();
                    return Err(self.fail(
                        None,
                        format!("the connection closed within {what}"),
                        observed,
                    ));
                }
                Ok(_) => {}
                Err(error) => {
                    let observed = self.buffer.take_all();
                    return Err(self.fail(None, format!("reading {what}: {error}"), observed));
                }
            }
        }
        Ok(())
    }

    /// Read until one thing has arrived and is on the tape: a part of a message, a message's
    /// end, or a control frame.
    pub fn recv(&mut self) -> Result<Event, Error> {
        if !self.recording.is_open() {
            return Err(Error::Ended);
        }
        loop {
            if let Some(DataFrame { remaining, fin }) = self.frame {
                if remaining > 0 {
                    self.await_bytes(1, "a frame's payload")?;
                    let available = u64::try_from(self.buffer.available().len())
                        .expect("a length fits 64 bits");
                    let count = usize::try_from(remaining.min(available))
                        .expect("no more than is in memory");
                    let bytes = self.buffer.take(count);
                    let text = match &mut self.message {
                        Some(Reading {
                            opcode: Opcode::Text,
                            carry,
                        }) => Some(utf8_so_far(carry, &bytes)),
                        Some(Reading {
                            opcode: Opcode::Binary,
                            ..
                        }) => None,
                        None => unreachable!("a data frame belongs to a message"),
                    };
                    if text == Some(false) {
                        return Err(self.fail(
                            Some(INVALID_PAYLOAD),
                            "a text message is not UTF-8 (RFC 6455 section 8.1)".to_owned(),
                            bytes,
                        ));
                    }
                    self.recording.received_now(MESSAGE_PART, bytes)?;
                    self.observe_backlog()?;
                    let left = remaining - u64::try_from(count).expect("a length fits 64 bits");
                    self.frame = Some(DataFrame {
                        remaining: left,
                        fin,
                    });
                    if left > 0 || !fin {
                        return Ok(Event::Part);
                    }
                }
                self.frame = None;
                if fin {
                    return self.message_end();
                }
                continue;
            }
            if let Some(event) = self.frame_head()? {
                return Ok(event);
            }
        }
    }

    /// A data message is whole.
    fn message_end(&mut self) -> Result<Event, Error> {
        let Some(message) = self.message.take() else {
            unreachable!("a data frame belongs to a message")
        };
        if !message.carry.is_empty() {
            return Err(self.fail(
                Some(INVALID_PAYLOAD),
                "a text message ends within a UTF-8 code point".to_owned(),
                message.carry,
            ));
        }
        self.recording
            .received_now(MESSAGE_END, vec![message.opcode.byte()])?;
        self.observe_backlog()?;
        Ok(Event::Message(message.opcode))
    }

    /// Read a frame's head (RFC 6455 section 5.2). A control frame is read whole and is the
    /// event; a data frame's payload follows, and there is no event yet.
    fn frame_head(&mut self) -> Result<Option<Event>, Error> {
        if self.buffer.is_empty() {
            match self.buffer.fill(&mut self.tls) {
                Ok(0) => return Err(self.closed_between_frames()),
                Ok(_) => {}
                Err(error) => {
                    return Err(self.fail(None, format!("reading a frame: {error}"), Vec::new()))
                }
            }
        }
        self.await_bytes(2, "a frame's head")?;
        let [first, second] = [self.buffer.available()[0], self.buffer.available()[1]];
        let fin = first & 0x80 != 0;
        let rsv = (first >> 4) & 0x07;
        let opcode = first & 0x0f;
        let masked = second & 0x80 != 0;
        let extended = match second & 0x7f {
            126 => 2,
            127 => 8,
            _ => 0,
        };
        let head_length = 2 + extended + if masked { 4 } else { 0 };
        self.await_bytes(head_length, "a frame's head")?;
        let head = self.buffer.take(head_length);
        let length = match extended {
            2 => u64::from(u16::from_be_bytes([head[2], head[3]])),
            8 => {
                let mut octets = [0u8; 8];
                octets.copy_from_slice(&head[2..10]);
                u64::from_be_bytes(octets)
            }
            _ => u64::from(second & 0x7f),
        };
        if length >> 63 != 0 {
            return Err(self.fail(
                Some(PROTOCOL_ERROR),
                "a frame's 64-bit length has its high bit set (RFC 6455 section 5.2)".to_owned(),
                head,
            ));
        }
        if rsv != 0 {
            return Err(self.fail(
                Some(PROTOCOL_ERROR),
                "a frame sets an RSV bit, and no extension was negotiated".to_owned(),
                head,
            ));
        }
        if masked {
            return Err(self.fail(
                Some(PROTOCOL_ERROR),
                "the origin masked a frame (RFC 6455 section 5.1)".to_owned(),
                head,
            ));
        }
        match opcode {
            0x8..=0xa => self.control_frame(opcode, fin, length, head).map(Some),
            0x1 | 0x2 => {
                if self.message.is_some() {
                    return Err(self.fail(
                        Some(PROTOCOL_ERROR),
                        "a message began before the one in progress ended".to_owned(),
                        head,
                    ));
                }
                let opcode = if opcode == 0x1 {
                    Opcode::Text
                } else {
                    Opcode::Binary
                };
                self.message = Some(Reading {
                    opcode,
                    carry: Vec::new(),
                });
                self.frame = Some(DataFrame {
                    remaining: length,
                    fin,
                });
                Ok(None)
            }
            0x0 => {
                if self.message.is_none() {
                    return Err(self.fail(
                        Some(PROTOCOL_ERROR),
                        "a continuation frame arrived with no message in progress".to_owned(),
                        head,
                    ));
                }
                self.frame = Some(DataFrame {
                    remaining: length,
                    fin,
                });
                Ok(None)
            }
            other => Err(self.fail(
                Some(PROTOCOL_ERROR),
                format!("a frame of the reserved opcode {other:#x}"),
                head,
            )),
        }
    }

    /// A control frame, whole: recorded, and answered where it asks for an answer.
    fn control_frame(
        &mut self,
        opcode: u8,
        fin: bool,
        length: u64,
        head: Vec<u8>,
    ) -> Result<Event, Error> {
        if !fin {
            return Err(self.fail(
                Some(PROTOCOL_ERROR),
                "a control frame is fragmented".to_owned(),
                head,
            ));
        }
        if length > 125 {
            return Err(self.fail(
                Some(PROTOCOL_ERROR),
                "a control frame's payload is longer than 125 bytes".to_owned(),
                head,
            ));
        }
        let length = usize::try_from(length).expect("at most 125");
        self.await_bytes(length, "a control frame")?;
        let payload = self.buffer.take(length);
        match opcode {
            0x9 => {
                self.recording.received_now(PING, payload.clone())?;
                self.observe_backlog()?;
                if !self.closed_here {
                    self.control(0xa, PONG, &payload)?;
                }
                Ok(Event::Ping)
            }
            0xa => {
                self.recording.received_now(PONG, payload)?;
                self.observe_backlog()?;
                Ok(Event::Pong)
            }
            _ => {
                let code = match payload.as_slice() {
                    [] => None,
                    [_] => {
                        return Err(self.fail(
                            Some(PROTOCOL_ERROR),
                            "a close frame's payload is one byte".to_owned(),
                            payload,
                        ))
                    }
                    [high, low, reason @ ..] => {
                        let code = u16::from_be_bytes([*high, *low]);
                        if !is_close_code(code) || std::str::from_utf8(reason).is_err() {
                            return Err(self.fail(
                                Some(PROTOCOL_ERROR),
                                "a close frame's code or reason is not of RFC 6455 section 5.5.1"
                                    .to_owned(),
                                payload,
                            ));
                        }
                        Some(code)
                    }
                };
                self.recording.received_now(CLOSE, payload)?;
                self.closed_there = true;
                if !self.closed_here {
                    let echo = match code {
                        Some(code) => code.to_be_bytes().to_vec(),
                        None => Vec::new(),
                    };
                    self.control(0x8, CLOSE, &echo)?;
                    self.closed_here = true;
                }
                Ok(Event::Close)
            }
        }
    }

    /// The connection closed where a frame would begin: after the close handshake, the origin's
    /// end of the stream; otherwise, a fault (RFC 6455 section 7.1.5, code 1006).
    fn closed_between_frames(&mut self) -> Error {
        if self.closed_there && self.message.is_none() {
            let at = self.recording.now();
            if let Err(shut) = self.backlog.close(at, &self.recording) {
                return Error::Tape(shut);
            }
            return match self.recording.end_at(Why::Origin, at) {
                Ok(_) => Error::Closed,
                Err(shut) => Error::Tape(shut),
            };
        }
        let reason = if self.message.is_some() {
            "the connection closed within a message"
        } else {
            "the connection closed with no close frame (1006)"
        };
        self.fail(None, reason.to_owned(), Vec::new())
    }
}
