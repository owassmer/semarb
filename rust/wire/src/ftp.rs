//! FTP (RFC 959), with extended passive mode (RFC 2428).
//!
//! One stream is one session: its control connection and every data connection opened in it.
//! Its frames are those of [`codec::transport::ftp`].
//!
//! - The control connection's bytes are handed over as they arrive. The session's own commands
//!   (`USER`, `PASS` as its marker, `TYPE`, `EPSV`, `QUIT`) are recorded whole once written.
//! - A transfer is prepared first: `EPSV`, whose reply names the port, and the data connection
//!   to the control connection's own peer (RFC 2428 section 3), whose addresses go on the tape.
//!   The command that opens it (`RETR`, `NLST`) is an act: it enters the wire under a gate
//!   ([`crate::gate`]).
//! - The data connection's bytes are handed over as they arrive, then the transfer's end, which
//!   states how it ended: completed or not by the control connection's reply, or interrupted.

use std::fmt;
use std::io::{self, Read as _, Write as _};
use std::net::{IpAddr, SocketAddr, TcpStream};
use std::time::Duration;

use codec::encode::{self, Bound};
use codec::transport::ftp::{
    ADDRESSES, CONTROL_RECEIVED_PART, CONTROL_SENT, DATA_ADDRESSES, DATA_END, DATA_PART,
    PARTIAL_OR_MALFORMED, TRANSFER_COMMAND_END, TRANSFER_COMMAND_PART, TRANSPORT,
};
use codec::transport::{Endpoints, TransferEnd, PART_BYTES};
use tape::gate::Gate;
use tape::receipt::{Receipt, Shut};
use tape::record::{StreamId, Why};

use crate::auth::RedactedCredential;
use crate::buffer::Buffer;
use crate::gate::{self, Sent, Unit, Write};
use crate::recording::{Opening, Recording};
use crate::tls::connect_tcp_with_timeout;

/// The password a session logs in with: the anonymous convention's text, or a credential.
#[derive(Debug, Clone)]
pub enum Password {
    Anonymous(String),
    Secret(RedactedCredential),
}

/// How a session logs in.
#[derive(Debug, Clone)]
pub struct Login {
    pub user: String,
    pub password: Password,
}

/// How long a session's connections may take: to connect, and to read or write once connected.
#[derive(Debug, Clone, Copy)]
pub struct Timeouts {
    pub connect: Duration,
    pub io: Option<Duration>,
}

/// A transfer prepared: its command line, and the data connection opened for it.
struct Prepared {
    line: Vec<u8>,
    data: TcpStream,
}

#[derive(Debug)]
pub enum Error {
    /// The tape takes nothing more.
    Tape(Shut),
    /// The connection was not made, in the transport's words; its stream ended for it.
    Connect(String),
    /// The server refused a step of the session's own, by its reply; the stream ended for it.
    Refused { step: &'static str, reply: u16 },
    /// A command cannot be sent as it is stated.
    Request(String),
    /// No transfer is in flight on the session.
    NotAsked,
    /// The stream had ended before this call.
    Ended,
    /// The transport observed a fault, which is on the tape at its extent; the stream ended for
    /// it.
    Fault(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Tape(shut) => write!(f, "the tape takes nothing more: {shut}"),
            Error::Connect(message) => write!(f, "the connection was not made: {message}"),
            Error::Refused { step, reply } => write!(f, "the server refused {step} with {reply}"),
            Error::Request(message) => write!(f, "the command cannot be sent: {message}"),
            Error::NotAsked => write!(f, "no transfer is in flight"),
            Error::Ended => write!(f, "the stream has ended"),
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

/// A control connection's reply (RFC 959 section 4.2): its code, and its last line.
struct Reply {
    code: u16,
    last: Vec<u8>,
}

/// A reply line's code and the character after it: a space on a reply's last line, a hyphen on
/// the first line of one that continues (RFC 959 section 4.2).
fn reply_code(line: &[u8]) -> Option<(u16, u8)> {
    match line {
        [hundreds, tens, units, separator, ..]
            if hundreds.is_ascii_digit()
                && tens.is_ascii_digit()
                && units.is_ascii_digit()
                && matches!(separator, b' ' | b'-') =>
        {
            let digit = |byte: &u8| u16::from(byte - b'0');
            Some((
                digit(hundreds) * 100 + digit(tens) * 10 + digit(units),
                *separator,
            ))
        }
        _ => None,
    }
}

/// The port an `EPSV` reply names (RFC 2428 section 3): `(<d><d><d><port><d>)`, the delimiter the
/// first character inside the parentheses.
fn epsv_port(line: &[u8]) -> Result<u16, String> {
    let text = std::str::from_utf8(line).map_err(|_| "the EPSV reply is not UTF-8".to_owned())?;
    let inside = text
        .split_once('(')
        .and_then(|(_, after)| after.split_once(')'))
        .map(|(inside, _)| inside)
        .ok_or_else(|| format!("the EPSV reply names no port in parentheses: {text:?}"))?;
    let delimiter = inside
        .chars()
        .next()
        .ok_or_else(|| "the EPSV reply's parentheses are empty".to_owned())?;
    match inside.split(delimiter).collect::<Vec<_>>().as_slice() {
        ["", "", "", port, ""] => port
            .parse::<u16>()
            .map_err(|error| format!("the EPSV reply's port {port:?}: {error}")),
        _ => Err(format!(
            "the EPSV reply's parentheses are not of RFC 2428's form: {inside:?}"
        )),
    }
}

/// An FTP session, and its stream on the tape.
pub struct Session {
    control: TcpStream,
    recording: Recording,
    buffer: Buffer,
    /// The control connection's peer: every data connection goes to it.
    peer: IpAddr,
    timeouts: Timeouts,
    /// The data connection of the transfer in flight.
    data: Option<TcpStream>,
    /// The origin and the channel the session's stream was opened for: the only acts it carries.
    origin: String,
    channel: String,
    /// Which of the run's connections this is: the endpoint it reaches, and its ordinal there.
    endpoint: String,
    ordinal: u64,
}

impl Session {
    /// Open a stream, connect, and log in: the greeting, `USER`, `PASS` where the server asks for
    /// it, and `TYPE I`.
    pub fn connect(
        receipt: &Receipt,
        opening: &Opening<'_>,
        connect_addr: &str,
        login: &Login,
        timeouts: Timeouts,
    ) -> Result<Self, Error> {
        let mut recording = Recording::open(receipt, opening, TRANSPORT)?;
        let control = match connect_tcp_with_timeout(connect_addr, timeouts.connect) {
            Ok(control) => control,
            Err(error) => {
                let reason = format!("tcp connect {connect_addr}: {error}");
                recording.end(Why::Failed(reason.clone()))?;
                return Err(Error::Connect(reason));
            }
        };
        let addresses = connected(&control, timeouts.io);
        let (endpoints, peer) = match addresses {
            Ok(addresses) => addresses,
            Err(error) => {
                let reason = format!("the control connection: {error}");
                recording.end(Why::Failed(reason.clone()))?;
                return Err(Error::Connect(reason));
            }
        };
        recording.received_now(ADDRESSES, endpoints.encode())?;
        let mut session = Self {
            control,
            recording,
            buffer: Buffer::default(),
            peer: peer.ip(),
            timeouts,
            data: None,
            origin: opening.origin.to_owned(),
            channel: opening.channel.to_owned(),
            endpoint: opening.endpoint.to_owned(),
            ordinal: opening.ordinal,
        };
        session.expect("the greeting", &[220])?;
        session.command(&format!("USER {}\r\n", login.user), None)?;
        match session.reply()?.code {
            230 => {}
            331 => {
                let (wire, tape) = match &login.password {
                    Password::Anonymous(text) => (format!("PASS {text}\r\n"), None),
                    Password::Secret(credential) => (
                        format!("PASS {}\r\n", credential.wire_value()),
                        Some(format!("PASS {}\r\n", credential.authorized_marker())),
                    ),
                };
                session.command(&wire, tape.as_deref())?;
                session.expect("PASS", &[230])?;
            }
            other => return Err(session.refused("USER", other)),
        }
        session.command("TYPE I\r\n", None)?;
        session.expect("TYPE I", &[200])?;
        Ok(session)
    }

    /// The session's stream on the tape, while it is open.
    pub fn stream(&self) -> Option<StreamId> {
        self.recording.name()
    }

    /// Prepare a transfer opened by `command` (`RETR` or `NLST` and its argument): `EPSV`, then
    /// the data connection to the port its reply names.
    fn prepare(&mut self, command: &str) -> Result<Prepared, Error> {
        if !self.recording.is_open() {
            return Err(Error::Ended);
        }
        if self.data.is_some() {
            return Err(Error::Request("a transfer is already in flight".to_owned()));
        }
        if command.bytes().any(|byte| byte == b'\r' || byte == b'\n') {
            return Err(Error::Request("a command is one line".to_owned()));
        }
        self.command("EPSV\r\n", None)?;
        let reply = self.reply()?;
        if reply.code != 229 {
            return Err(self.refused("EPSV", reply.code));
        }
        let port = match epsv_port(&reply.last) {
            Ok(port) => port,
            Err(reason) => return Err(self.fail(reason, reply.last)),
        };
        let address = SocketAddr::new(self.peer, port);
        let data = match TcpStream::connect_timeout(&address, self.timeouts.connect) {
            Ok(data) => data,
            Err(error) => {
                return Err(self.fail(
                    format!("the data connection to {address}: {error}"),
                    Vec::new(),
                ))
            }
        };
        let endpoints = match connected(&data, self.timeouts.io) {
            Ok((endpoints, _)) => endpoints,
            Err(error) => {
                return Err(self.fail(format!("the data connection: {error}"), Vec::new()))
            }
        };
        self.recording
            .received_now(DATA_ADDRESSES, endpoints.encode())?;
        Ok(Prepared {
            line: format!("{command}\r\n").into_bytes(),
            data,
        })
    }

    /// Put a transfer's command on the wire under its right: the act the right is bound to,
    /// written for this stream by [`codec::encode`], after `EPSV` and the data connection to the
    /// port its reply names, so every wait comes before the right is asked. The right is withheld
    /// before the command's bytes are written where the session's stream has ended, where the act
    /// is not to this session's origin on its channel, where it names a key (the session logged in
    /// when it opened), where it does not encode as a command, and where the transfer cannot be
    /// prepared.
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
                "a transfer's command goes under no key: the session logged in when it opened",
            ));
        }
        let command = match encode::unit(TRANSPORT, right.grammar(), right.act()) {
            Ok(encode::Unit::Command(command)) => command,
            Ok(
                encode::Unit::Http { .. }
                | encode::Unit::Text(_)
                | encode::Unit::Datagram(_)
                | encode::Unit::Session(_),
            ) => return Err(gate::unready(right, "the act is no command")),
            Err(refusal) => {
                let reason = format!("the act does not encode as a command: {refusal}");
                return Err(gate::unready(right, reason));
            }
        };
        let Prepared { line, data } = match self.prepare(&command) {
            Ok(prepared) => prepared,
            Err(error) => return Err(gate::unready(right, error.to_string())),
        };
        let control = &mut self.control;
        let sent = gate::attempt(
            right,
            &mut self.recording,
            Unit {
                part: TRANSFER_COMMAND_PART,
                end: TRANSFER_COMMAND_END,
                end_bytes: Vec::new(),
            },
            &line,
            || {
                control.write_all(&line)?;
                control.flush()
            },
        );
        if let Ok(attempted) = &sent {
            match attempted.write {
                Write::Whole { .. } => self.data = Some(data),
                Write::Failed { .. } => {}
            }
        }
        sent
    }

    /// Read the transfer in flight: the control connection's preliminary reply, the data
    /// connection's bytes as they arrive, and the reply that ends it.
    pub fn receive(&mut self) -> Result<TransferEnd, Error> {
        let Some(mut data) = self.data.take() else {
            return Err(Error::NotAsked);
        };
        let opened = self.reply()?;
        if !matches!(opened.code, 125 | 150) {
            drop(data);
            let end = TransferEnd::NotCompleted {
                total_bytes: 0,
                reply_code: opened.code,
            };
            self.recording.received_now(DATA_END, end.encode())?;
            return Ok(end);
        }
        let mut total: u64 = 0;
        let mut part = vec![0u8; PART_BYTES];
        loop {
            match data.read(&mut part) {
                Ok(0) => break,
                Ok(count) => {
                    total += u64::try_from(count).expect("a length fits 64 bits");
                    self.recording
                        .received_now(DATA_PART, part[..count].to_vec())?;
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(error) => {
                    let reason = format!("reading the data connection: {error}");
                    let end = TransferEnd::Interrupted {
                        total_bytes: total,
                        reason: reason.clone(),
                    };
                    self.recording.received_now(DATA_END, end.encode())?;
                    return Err(self.fail(reason, Vec::new()));
                }
            }
        }
        drop(data);
        let closing = self.reply()?;
        let end = if matches!(closing.code, 226 | 250) {
            TransferEnd::Completed {
                total_bytes: total,
                reply_code: closing.code,
            }
        } else {
            TransferEnd::NotCompleted {
                total_bytes: total,
                reply_code: closing.code,
            }
        };
        self.recording.received_now(DATA_END, end.encode())?;
        Ok(end)
    }

    /// `QUIT`, its reply, and the stream's end by the desk's rule.
    pub fn quit(mut self) -> Result<(), Error> {
        self.command("QUIT\r\n", None)?;
        self.expect("QUIT", &[221])?;
        self.recording.end(Why::Desk)?;
        Ok(())
    }

    /// Write a command line of the session's own, and record it once written: as written, or, for
    /// a credential, as `tape`.
    fn command(&mut self, wire: &str, tape: Option<&str>) -> Result<(), Error> {
        if let Err(error) = self
            .control
            .write_all(wire.as_bytes())
            .and_then(|()| self.control.flush())
        {
            return Err(self.fail(format!("writing a command: {error}"), Vec::new()));
        }
        let recorded = match tape {
            Some(tape) => tape,
            None => wire,
        };
        self.recording.sent(
            CONTROL_SENT,
            recorded.as_bytes().to_vec(),
            self.recording.now(),
        )?;
        Ok(())
    }

    /// Read a reply whose code is one of `codes`; any other refuses the step.
    fn expect(&mut self, step: &'static str, codes: &[u16]) -> Result<Reply, Error> {
        let reply = self.reply()?;
        if codes.contains(&reply.code) {
            Ok(reply)
        } else {
            Err(self.refused(step, reply.code))
        }
    }

    /// A reply (RFC 959 section 4.2): one line, or the lines from `ddd-` through `ddd `.
    fn reply(&mut self) -> Result<Reply, Error> {
        let first = self.control_line()?;
        let Some((code, separator)) = reply_code(&first) else {
            return Err(self.fail("a control line is no reply's first line".to_owned(), first));
        };
        if separator == b' ' {
            return Ok(Reply { code, last: first });
        }
        loop {
            let line = self.control_line()?;
            if reply_code(&line) == Some((code, b' ')) {
                return Ok(Reply { code, last: line });
            }
        }
    }

    /// One control line, through its line feed, the control connection's bytes handed over as
    /// they arrive.
    fn control_line(&mut self) -> Result<Vec<u8>, Error> {
        if !self.recording.is_open() {
            return Err(Error::Ended);
        }
        loop {
            if let Some(at) = self
                .buffer
                .available()
                .iter()
                .position(|byte| *byte == b'\n')
            {
                return Ok(self.buffer.take(at + 1));
            }
            match self.buffer.fill(&mut self.control) {
                Ok(0) => {
                    let observed = self.buffer.take_all();
                    return Err(self.fail(
                        "the control connection closed within a reply".to_owned(),
                        observed,
                    ));
                }
                Ok(count) => {
                    let arrived = self.buffer.newest(count).to_vec();
                    self.recording
                        .received_now(CONTROL_RECEIVED_PART, arrived)?;
                }
                Err(error) => {
                    let observed = self.buffer.take_all();
                    return Err(
                        self.fail(format!("reading the control connection: {error}"), observed)
                    );
                }
            }
        }
    }

    /// A step the server refused, and the stream's end for it.
    fn refused(&mut self, step: &'static str, reply: u16) -> Error {
        match self.recording.end(Why::Failed(format!(
            "the server refused {step} with {reply}"
        ))) {
            Ok(_) => Error::Refused { step, reply },
            Err(shut) => Error::Tape(shut),
        }
    }

    /// A fault recorded at its extent, and the stream's end for it.
    fn fail(&mut self, reason: String, observed: Vec<u8>) -> Error {
        self.data = None;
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
}

/// A connection's addresses and its peer, its timeouts set.
fn connected(sock: &TcpStream, io: Option<Duration>) -> io::Result<(Endpoints, SocketAddr)> {
    let peer = sock.peer_addr()?;
    let endpoints = Endpoints::from_addrs(sock.local_addr()?, peer);
    sock.set_read_timeout(io)?;
    sock.set_write_timeout(io)?;
    Ok((endpoints, peer))
}
