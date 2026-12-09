//! The IBKR TWS API socket: length-prefixed units over TCP to IB Gateway or TWS.
//!
//! A session's frames are those of [`codec::transport::tws`]. The client opens with `API\0`, a
//! 4-byte big-endian length and the range of API versions it speaks; every unit after that, in
//! either direction, is a 4-byte big-endian length and that many bytes.
//!
//! - The opening is the transport's own, recorded whole once written. The first unit the session
//!   receives is the server's reply to it, by its place. The API's start is made from that reply
//!   by the caller, who knows the API's messages, and is the transport's own too, recorded whole
//!   once written. Then every unit the server sends is read, and on the tape, until the one the
//!   caller says makes the session ready (for IBKR, its next valid order id: requests before it
//!   may be dropped or close the session, by IBKR's own documentation). No request is written
//!   before it. A server that does not say so within the time the caller gives ends the session.
//! - A unit's bytes are handed over as they arrive, in parts no larger than the read buffer, then
//!   its end. Nothing caps a unit: its length is its own, up to the 32 bits that state it.
//! - A unit the desk sends is an act: a request, which enters the wire only under its right, written
//!   by [`codec::encode`] as IBKR's protobuf frame and recorded as that frame's bytes, the session's
//!   4-byte length before it on the wire alone. A session takes no key: the gateway holds the login.

use std::fmt;
use std::io::{self, Write as _};
use std::net::TcpStream;
use std::time::Duration;

use codec::encode::{self, Bound};
use codec::transport::tws::{
    ADDRESSES, BACKLOG, CLIENT_OPENING, PARTIAL_OR_MALFORMED, SESSION_UNIT, TRANSPORT, UNIT_END,
    UNIT_PART,
};
use codec::transport::Endpoints;
use tape::gate::Gate;
use tape::receipt::{Receipt, Shut};
use tape::record::{StreamId, Why};

use crate::backlog::{socket_pending_bytes, Backlog};
use crate::buffer::Buffer;
use crate::gate::{self, Sent, Unit};
use crate::poll::{Ready, WakeablePoll};
use crate::recording::{Opening, Recording};
use crate::tls::connect_tcp_with_timeout;

const MAGIC: &[u8; 4] = b"API\0";

/// How a session opens: the API versions the client speaks (`v{min}..{max}`, with any options);
/// the API's start, made from the server's reply to the opening; which unit the server sends after
/// the start makes the session ready for requests; and how long it may take to send it.
pub struct Start<'a, F, G>
where
    F: FnOnce(&[u8]) -> Result<Vec<u8>, String>,
    G: FnMut(&[u8]) -> bool,
{
    pub versions: &'a str,
    pub start_api: F,
    pub ready: G,
    pub ready_within: Duration,
}

/// What one read of the session brought, already on the tape.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Event {
    /// Bytes of a unit.
    Part,
    /// A unit is whole.
    Unit,
}

#[derive(Debug)]
pub enum Error {
    /// The tape takes nothing more.
    Tape(Shut),
    /// The connection was not made, in the transport's words; its stream ended for it.
    Connect(String),
    /// The session did not open, in the transport's or the caller's words; its stream ended for
    /// it.
    Session(String),
    /// A unit cannot be sent as it is stated.
    Request(String),
    /// The stream had ended before this call.
    Ended,
    /// The server closed the session between units; the stream ended for it.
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
            Error::Session(message) => write!(f, "the session did not open: {message}"),
            Error::Request(message) => write!(f, "the unit cannot be sent: {message}"),
            Error::Ended => write!(f, "the stream has ended"),
            Error::Closed => write!(f, "the server closed the session"),
            Error::Fault(message) => write!(f, "the session failed: {message}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<Shut> for Error {
    fn from(shut: Shut) -> Self {
        Error::Tape(shut)
    }
}

/// A connection's addresses, with Nagle's algorithm off: a unit leaves when it is written.
fn connected(sock: &TcpStream) -> io::Result<Endpoints> {
    let endpoints = Endpoints::from_addrs(sock.local_addr()?, sock.peer_addr()?);
    sock.set_nodelay(true)?;
    Ok(endpoints)
}

/// A TWS API session, and its stream on the tape.
pub struct Connection {
    sock: TcpStream,
    recording: Recording,
    backlog: Backlog,
    buffer: Buffer,
    /// How many bytes of the unit being read are still to come.
    unit: Option<u64>,
    endpoints: Endpoints,
    /// The origin and the channel the session's stream was opened for: the only acts it carries.
    origin: String,
    channel: String,
    /// Which of the run's connections this is: the endpoint it reaches, and its ordinal there.
    endpoint: String,
    ordinal: u64,
}

impl Connection {
    /// A handle by which another thread shuts this session's socket, ending a read or write in
    /// progress ([`crate::tls::ShutdownHandle`]).
    pub fn shutdown_handle(&self) -> io::Result<crate::tls::ShutdownHandle> {
        crate::tls::ShutdownHandle::of(&self.sock)
    }

    /// Open a stream, connect, and open the session: the opening, the server's reply, the API's
    /// start made from it, and every unit the server sends until the one that makes the session
    /// ready, each on the tape.
    pub fn connect<F, G>(
        receipt: &Receipt,
        opening: &Opening<'_>,
        connect_addr: &str,
        connect_timeout: Duration,
        start: Start<'_, F, G>,
    ) -> Result<Self, Error>
    where
        F: FnOnce(&[u8]) -> Result<Vec<u8>, String>,
        G: FnMut(&[u8]) -> bool,
    {
        let Start {
            versions,
            start_api,
            mut ready,
            ready_within,
        } = start;
        let mut recording = Recording::open(receipt, opening, TRANSPORT)?;
        let sock = match connect_tcp_with_timeout(connect_addr, connect_timeout) {
            Ok(sock) => sock,
            Err(error) => {
                let reason = format!("tcp connect {connect_addr}: {error}");
                recording.end(Why::Failed(reason.clone()))?;
                return Err(Error::Connect(reason));
            }
        };
        let endpoints = match connected(&sock) {
            Ok(endpoints) => endpoints,
            Err(error) => {
                let reason = format!("the connection's addresses: {error}");
                recording.end(Why::Failed(reason.clone()))?;
                return Err(Error::Connect(reason));
            }
        };
        recording.received_now(ADDRESSES, endpoints.encode())?;
        let mut session = Self {
            sock,
            recording,
            backlog: Backlog::new(BACKLOG),
            buffer: Buffer::default(),
            unit: None,
            endpoints,
            origin: opening.origin.to_owned(),
            channel: opening.channel.to_owned(),
            endpoint: opening.endpoint.to_owned(),
            ordinal: opening.ordinal,
        };

        let Ok(length) = u32::try_from(versions.len()) else {
            return Err(session.fail("the version range is longer than 32 bits state".to_owned()));
        };
        let mut opening_bytes = MAGIC.to_vec();
        opening_bytes.extend_from_slice(&length.to_be_bytes());
        opening_bytes.extend_from_slice(versions.as_bytes());
        session.own(CLIENT_OPENING, &opening_bytes, opening_bytes.clone())?;

        let mut reply = Vec::new();
        loop {
            match session.next(Some(&mut reply))? {
                Event::Part => {}
                Event::Unit => break,
            }
        }
        let unit = match start_api(&reply) {
            Ok(unit) => unit,
            Err(reason) => {
                session.recording.end(Why::Failed(reason.clone()))?;
                return Err(Error::Session(reason));
            }
        };
        let Ok(length) = u32::try_from(unit.len()) else {
            return Err(session.fail("the API's start is longer than 32 bits state".to_owned()));
        };
        let mut framed = length.to_be_bytes().to_vec();
        framed.extend_from_slice(&unit);
        session.own(SESSION_UNIT, &framed, unit)?;

        // Hold every request until the server says the session is ready, reading what it sends
        // meanwhile onto the tape; a server silent past the time given ends the session.
        if let Err(error) = session.sock.set_read_timeout(Some(ready_within)) {
            return Err(session.fail(format!("holding the session until it is ready: {error}")));
        }
        loop {
            let mut sent = Vec::new();
            loop {
                match session.next(Some(&mut sent)) {
                    Ok(Event::Part) => {}
                    Ok(Event::Unit) => break,
                    Err(Error::Fault(reason)) => {
                        return Err(Error::Session(format!(
                            "the server did not say the session is ready within {ready_within:?}: \
                             {reason}"
                        )))
                    }
                    Err(other) => return Err(other),
                }
            }
            if ready(&sent) {
                break;
            }
        }
        if let Err(error) = session.sock.set_read_timeout(None) {
            return Err(session.fail(format!("releasing the session's hold: {error}")));
        }
        Ok(session)
    }

    pub fn endpoints(&self) -> &Endpoints {
        &self.endpoints
    }

    /// Send a request under its right: the act the right is bound to, written for this session by
    /// [`codec::encode`] as IBKR's protobuf frame, with its 4-byte length before it on the wire.
    /// The right is withheld before any byte is written where the session has ended, where the act
    /// is not to this session's origin on its channel, where it names a key, which a session takes
    /// none of, and where it does not encode as a request.
    pub fn send<R: Gate + Bound>(&mut self, right: R) -> Sent<R::Permit, R::Withheld> {
        if !self.recording.is_open() {
            return Err(gate::unready(right, "the session's stream has ended"));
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
        if right.credential().is_some() {
            return Err(gate::unready(
                right,
                "a TWS session takes no key: the gateway holds the login",
            ));
        }
        let payload = match encode::unit(TRANSPORT, right.grammar(), right.act()) {
            Ok(encode::Unit::Session(payload)) => payload,
            Ok(
                encode::Unit::Http { .. }
                | encode::Unit::Text(_)
                | encode::Unit::Datagram(_)
                | encode::Unit::Command(_),
            ) => return Err(gate::unready(right, "the act is no TWS request")),
            Err(refusal) => {
                let reason = format!("the act does not encode as a TWS request: {refusal}");
                return Err(gate::unready(right, reason));
            }
        };
        let Ok(length) = u32::try_from(payload.len()) else {
            return Err(gate::unready(
                right,
                "the request is longer than 32 bits state",
            ));
        };
        let mut framed = length.to_be_bytes().to_vec();
        framed.extend_from_slice(&payload);
        let sock = &mut self.sock;
        gate::attempt(
            right,
            &mut self.recording,
            Unit {
                part: UNIT_PART,
                end: UNIT_END,
                end_bytes: Vec::new(),
            },
            &payload,
            || sock.write_all(&framed).and_then(|()| sock.flush()),
        )
    }

    /// The session's stream on the tape, while it is open.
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
        poll.wait(&self.sock, timeout)
    }

    /// Read until one thing has arrived and is on the tape: a part of a unit, or a unit's end.
    pub fn recv(&mut self) -> Result<Event, Error> {
        if !self.recording.is_open() {
            return Err(Error::Ended);
        }
        self.next(None)
    }

    /// End the session by the desk's rule.
    pub fn end(mut self) -> Result<(), Shut> {
        if self.recording.is_open() {
            let at = self.recording.now();
            self.backlog.close(at, &self.recording)?;
            self.recording.end_at(Why::Desk, at)?;
        }
        Ok(())
    }

    /// Write bytes of the session's own, and record them once written, as `kind`.
    fn own(&mut self, kind: u8, wire: &[u8], tape: Vec<u8>) -> Result<(), Error> {
        if let Err(error) = self.sock.write_all(wire).and_then(|()| self.sock.flush()) {
            return Err(self.fail(format!("writing the session's own bytes: {error}")));
        }
        self.recording.sent(kind, tape, self.recording.now())?;
        Ok(())
    }

    /// A fault, and the stream's end for it.
    fn fail(&mut self, reason: String) -> Error {
        self.fault(reason, Vec::new())
    }

    /// A fault recorded at its extent, and the stream's end for it.
    fn fault(&mut self, reason: String, observed: Vec<u8>) -> Error {
        self.unit = None;
        if let Err(shut) = self
            .recording
            .fault(PARTIAL_OR_MALFORMED, &reason, observed)
        {
            return Error::Tape(shut);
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
            socket_pending_bytes(&self.sock),
            at,
            &self.recording,
        )
    }

    /// Read until a part of a unit or a unit's end is on the tape, keeping the unit's bytes in
    /// `kept` where it is given.
    fn next(&mut self, mut kept: Option<&mut Vec<u8>>) -> Result<Event, Error> {
        loop {
            if let Some(remaining) = self.unit {
                if remaining == 0 {
                    self.unit = None;
                    self.recording.received_now(UNIT_END, Vec::new())?;
                    self.observe_backlog()?;
                    return Ok(Event::Unit);
                }
                if self.buffer.is_empty() {
                    match self.buffer.fill(&mut self.sock) {
                        Ok(0) => {
                            return Err(self.fail("the session closed within a unit".to_owned()))
                        }
                        Ok(_) => {}
                        Err(error) => return Err(self.fail(format!("reading a unit: {error}"))),
                    }
                }
                let available =
                    u64::try_from(self.buffer.available().len()).expect("a length fits 64 bits");
                let count =
                    usize::try_from(remaining.min(available)).expect("no more than is in memory");
                let part = self.buffer.take(count);
                if let Some(kept) = kept.as_deref_mut() {
                    kept.extend_from_slice(&part);
                }
                self.recording.received_now(UNIT_PART, part)?;
                self.unit = Some(remaining - u64::try_from(count).expect("a length fits 64 bits"));
                return Ok(Event::Part);
            }
            while self.buffer.available().len() < 4 {
                match self.buffer.fill(&mut self.sock) {
                    Ok(0) if self.buffer.is_empty() => {
                        let at = self.recording.now();
                        self.backlog.close(at, &self.recording)?;
                        self.recording.end_at(Why::Origin, at)?;
                        return Err(Error::Closed);
                    }
                    Ok(0) => {
                        let observed = self.buffer.take_all();
                        return Err(self.fault(
                            "the session closed within a unit's length".to_owned(),
                            observed,
                        ));
                    }
                    Ok(_) => {}
                    Err(error) => {
                        let observed = self.buffer.take_all();
                        return Err(
                            self.fault(format!("reading a unit's length: {error}"), observed)
                        );
                    }
                }
            }
            let length = self.buffer.take(4);
            let length = u32::from_be_bytes([length[0], length[1], length[2], length[3]]);
            self.unit = Some(u64::from(length));
        }
    }
}
