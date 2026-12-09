//! NTPv4 (RFC 5905), one datagram exchange over UDP.
//!
//! A stream is one UDP socket connected to one time server. Its frames are those of
//! [`codec::transport::ntp`]. The client's datagram is an act: it enters the wire under a gate
//! ([`crate::gate`]), stamped with the reading the gate permitted it at, and its end with the
//! reading after the send returned. A datagram is whole by its transport, and the server's is
//! received into a buffer as large as any datagram IP carries, so none is cut short.
//!
//! What the exchange says of the host's clock (the offset and its bound, RFC 5905 section 8) is
//! read from the tape, from the datagrams and the stamps around them.

use std::fmt;
use std::io;
use std::net::{ToSocketAddrs, UdpSocket};
use std::time::Duration;

use codec::encode::{self, Bound};
use codec::transport::ntp::{
    ADDRESSES, CLIENT_DATAGRAM, CLIENT_DATAGRAM_END, DATAGRAM_BYTES, SERVER_DATAGRAM, TRANSPORT,
};
use codec::transport::Endpoints;
use tape::gate::Gate;
use tape::receipt::{Receipt, Shut};
use tape::record::{Seq, StreamId, Why};

use crate::gate::{self, Sent, Unit};
use crate::recording::{Opening, Recording};

#[derive(Debug)]
pub enum Error {
    /// The tape takes nothing more.
    Tape(Shut),
    /// The socket was not made, in the transport's words; its stream ended for it.
    Connect(String),
    /// The stream had ended before this call.
    Ended,
    /// No datagram arrived, or the receive failed, in the socket's words. The stream is open.
    Io(io::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Tape(shut) => write!(f, "the tape takes nothing more: {shut}"),
            Error::Connect(message) => write!(f, "the socket was not made: {message}"),
            Error::Ended => write!(f, "the stream has ended"),
            Error::Io(error) => write!(f, "receiving: {error}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<Shut> for Error {
    fn from(shut: Shut) -> Self {
        Error::Tape(shut)
    }
}

/// A UDP socket connected to the first address `peer_addr` resolves to, and its addresses.
fn connected(peer_addr: &str, timeout: Duration) -> io::Result<(UdpSocket, Endpoints)> {
    let peer = peer_addr.to_socket_addrs()?.next().ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{peer_addr:?} resolves to no socket address"),
        )
    })?;
    let any = if peer.is_ipv4() {
        "0.0.0.0:0"
    } else {
        "[::]:0"
    };
    let sock = UdpSocket::bind(any)?;
    sock.connect(peer)?;
    sock.set_read_timeout(Some(timeout))?;
    sock.set_write_timeout(Some(timeout))?;
    let endpoints = Endpoints::from_addrs(sock.local_addr()?, peer);
    Ok((sock, endpoints))
}

/// One exchange with a time server, and its stream on the tape.
pub struct Exchange {
    sock: UdpSocket,
    recording: Recording,
    /// The origin and the channel the exchange's stream was opened for: the only acts it carries.
    origin: String,
    channel: String,
    /// Which of the run's connections this is: the endpoint it reaches, and its ordinal there.
    endpoint: String,
    ordinal: u64,
}

impl Exchange {
    /// Open a stream and a UDP socket connected to the server: the first address the resolver
    /// gives for `peer_addr` (RFC 6724), as a datagram socket's connect does not try an address.
    /// `timeout` bounds a receive.
    pub fn open(
        receipt: &Receipt,
        opening: &Opening<'_>,
        peer_addr: &str,
        timeout: Duration,
    ) -> Result<Self, Error> {
        let mut recording = Recording::open(receipt, opening, TRANSPORT)?;
        let (sock, endpoints) = match connected(peer_addr, timeout) {
            Ok(made) => made,
            Err(error) => {
                let reason = format!("the socket to {peer_addr}: {error}");
                recording.end(Why::Failed(reason.clone()))?;
                return Err(Error::Connect(reason));
            }
        };
        recording.received_now(ADDRESSES, endpoints.encode())?;
        Ok(Self {
            sock,
            recording,
            origin: opening.origin.to_owned(),
            channel: opening.channel.to_owned(),
            endpoint: opening.endpoint.to_owned(),
            ordinal: opening.ordinal,
        })
    }

    /// The exchange's stream on the tape, while it is open.
    pub fn stream(&self) -> Option<StreamId> {
        self.recording.name()
    }

    /// Send the client's datagram under its right: the act the right is bound to, written for this
    /// stream by [`codec::encode`]. The right is withheld before any byte is written where the
    /// stream has ended, where the act is not to this exchange's origin on its channel, where it
    /// names a key, which a time server takes none of, and where it does not encode as a datagram.
    pub fn send<R: Gate + Bound>(&mut self, right: R) -> Sent<R::Permit, R::Withheld> {
        if !self.recording.is_open() {
            return Err(gate::unready(right, "the exchange's stream has ended"));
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
            return Err(gate::unready(right, "a time server takes no key"));
        }
        let datagram = match encode::unit(TRANSPORT, right.grammar(), right.act()) {
            Ok(encode::Unit::Datagram(datagram)) => datagram,
            Ok(
                encode::Unit::Http { .. }
                | encode::Unit::Text(_)
                | encode::Unit::Command(_)
                | encode::Unit::Session(_),
            ) => return Err(gate::unready(right, "the act is no datagram")),
            Err(refusal) => {
                let reason = format!("the act does not encode as a datagram: {refusal}");
                return Err(gate::unready(right, reason));
            }
        };
        let datagram = datagram.as_slice();
        let sock = &self.sock;
        gate::attempt(
            right,
            &mut self.recording,
            Unit {
                part: CLIENT_DATAGRAM,
                end: CLIENT_DATAGRAM_END,
                end_bytes: Vec::new(),
            },
            datagram,
            || {
                let sent = sock.send(datagram)?;
                if sent == datagram.len() {
                    Ok(())
                } else {
                    Err(io::Error::other(format!(
                        "{sent} of the datagram's {} bytes were sent",
                        datagram.len()
                    )))
                }
            },
        )
    }

    /// Receive the next datagram from the server, whole: its record.
    pub fn receive(&mut self) -> Result<Seq, Error> {
        if !self.recording.is_open() {
            return Err(Error::Ended);
        }
        let mut datagram = vec![0u8; DATAGRAM_BYTES];
        let count = self.sock.recv(&mut datagram).map_err(Error::Io)?;
        datagram.truncate(count);
        Ok(self.recording.received_now(SERVER_DATAGRAM, datagram)?)
    }

    /// End the exchange by the desk's rule.
    pub fn end(mut self) -> Result<(), Shut> {
        if self.recording.is_open() {
            self.recording.end(Why::Desk)?;
        }
        Ok(())
    }
}
