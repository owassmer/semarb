//! IBKR TWS API socket transport (length-prefixed TCP frames).
//!
//! # Capture boundary and frame kinds
//!
//! Transport name: [`TRANSPORT`] (`"TWS API socket"`).
//! One stream is one TCP session under one client id to IB Gateway / TWS (local host).
//! Both legacy NUL-delimited ASCII (`v100..187 +PACEAPI`) and native protobuf (`v226..228`)
//! share this exact wire framing:
//! - Opening client send: `b"API\0" || u32_be(ver_str.len()) || ver_str`.
//! - Every subsequent unit in both directions: `u32_be(payload.len()) || payload`.
//!
//! Frame kinds (`kind: u8`):
//! - `0` ([`KIND_ADDRESSES`], `Received`): [`crate::encoding::Endpoints`] local & peer addrs.
//! - `1` ([`KIND_CLIENT_OPENING`], `Sent`): exact opening bytes `b"API\0" || u32_be(len) || ver_str`.
//! - `2` ([`KIND_UNIT`], `Received` / `Sent`): exact `payload` bytes of one length-prefixed TWS
//!   frame (the 4-byte length prefix frames the unit; the first received `KIND_UNIT` is the
//!   server handshake reply `"<serverVersion>\0<connectionTime>\0"`).
//! - `3` ([`KIND_PARTIAL_OR_MALFORMED`], `Received`): [`crate::encoding::PartialUnit`] recording
//!   exact observed bytes on truncated length prefix, truncated payload, zero-length frame, or
//!   oversized frame exceeding `max_unit_bytes`.

use std::fmt;
use std::io::{self, Read as _, Write as _};
use std::net::TcpStream;
use std::time::Duration;

use tape::receipt::{Clock, Receipt, Shut, Stream};
use tape::record::{Frame, Seq, Stamp, StreamId, Why};

use crate::backlog::{socket_pending_bytes, BacklogTracker};
use crate::encoding::{Endpoints, PartialUnit};
use crate::poll::{Ready, WakeablePoll};
use crate::tls::connect_tcp_with_timeout;

pub const TRANSPORT: &str = "TWS API socket";

pub const KIND_ADDRESSES: u8 = 0;
pub const KIND_CLIENT_OPENING: u8 = 1;
pub const KIND_UNIT: u8 = 2;
pub const KIND_PARTIAL_OR_MALFORMED: u8 = 3;

const TWS_MAGIC: &[u8; 4] = b"API\0";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Delivered {
    pub at: Stamp,
    pub payload: Vec<u8>,
}

#[derive(Debug)]
pub enum Error {
    Tape(Shut),
    Connect(String),
    Io(io::Error),
    Protocol(String),
    Closed,
}

/// Move-consumed authorization witness for outbound TWS socket units.
///
/// Downstream LCF kernels implement this trait on a single-use, non-`Clone` witness type so write
/// bytes are materialized strictly at the pre-write host clock `Stamp` immediately before socket
/// `write_all`.
pub trait AuthorizedUnit {
    type Rejection: Into<String>;

    /// Consume the authorization token at `gate_at` and yield the exact TWS payload bytes.
    fn materialize_at(self, gate_at: Stamp) -> Result<Vec<u8>, Self::Rejection>;
}

/// Checked send fault separating pre-wire refusals (zero bytes touched the socket) from
/// post-write indeterminate socket failures (request bytes were witnessed at `(stream_id, sent_seq)`).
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
            SendError::BeforeWire(err) => write!(f, "tws send refused before wire: {err}"),
            SendError::AfterWrite {
                stream_id,
                sent_seq,
                cause,
            } => write!(
                f,
                "tws send fault after write entry (stream={stream_id:?}, sent_seq={sent_seq:?}): {cause}"
            ),
        }
    }
}

impl std::error::Error for SendError {}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Tape(shut) => write!(f, "tape shut: {shut}"),
            Error::Connect(msg) => write!(f, "tws connect failed: {msg}"),
            Error::Io(err) => write!(f, "tws io error: {err}"),
            Error::Protocol(msg) => write!(f, "tws framing fault: {msg}"),
            Error::Closed => write!(f, "tws socket closed cleanly by peer"),
        }
    }
}

impl std::error::Error for Error {}

impl From<Shut> for Error {
    fn from(value: Shut) -> Self {
        Error::Tape(value)
    }
}

/// An open IBKR TWS API socket stream bound to its [`tape::receipt::Stream`].
pub struct Connection {
    sock: TcpStream,
    receipt: Receipt,
    stream: Option<Stream>,
    backlog: BacklogTracker,
    clock: Clock,
    buf: Vec<u8>,
    pos: usize,
    max_unit_bytes: usize,
    endpoints: Endpoints,
    last_sent_seq: Option<Seq>,
    last_received_seq: Option<Seq>,
    last_ended_seq: Option<Seq>,
}

impl Connection {
    /// Connect TCP to IB Gateway / TWS and transmit the opening `"API\0" + len + version_range`
    /// banner (e.g. `"v100..187 +PACEAPI"` or `"v226..228 +PACEAPI"`).
    ///
    /// Records the stream open, socket addresses, and opening bytes onto `receipt`. The caller
    /// then reads the server's handshake reply via [`Connection::recv`].
    #[allow(clippy::too_many_arguments)]
    pub fn connect(
        receipt: &Receipt,
        origin: &str,
        channel: &str,
        endpoint_label: &str,
        connect_addr: &str,
        version_range: &str,
        connect_timeout: Duration,
        max_unit_bytes: usize,
        clock: Clock,
    ) -> Result<Self, Error> {
        let stream = receipt.open(origin, channel, TRANSPORT, endpoint_label, clock())?;
        let sock = match connect_tcp_with_timeout(connect_addr, connect_timeout) {
            Ok(sock) => sock,
            Err(err) => {
                let msg = format!("tws tcp connect {connect_addr}: {err}");
                let _ = stream.end(Why::Failed(msg.clone()), clock());
                return Err(Error::Connect(msg));
            }
        };
        let _ = sock.set_nodelay(true);
        let endpoints = match (sock.local_addr(), sock.peer_addr()) {
            (Ok(local), Ok(peer)) => Endpoints::from_addrs(local, peer),
            (Err(err), _) | (_, Err(err)) => {
                let msg = format!("tws sock addr: {err}");
                let _ = stream.end(Why::Failed(msg.clone()), clock());
                return Err(Error::Connect(msg));
            }
        };
        stream.received(
            Frame {
                kind: KIND_ADDRESSES,
                bytes: endpoints.encode(),
            },
            clock(),
        )?;

        let ver_bytes = version_range.as_bytes();
        let ver_len = match u32::try_from(ver_bytes.len()) {
            Ok(len) => len,
            Err(_) => {
                let msg = "tws version range exceeds u32".to_owned();
                let _ = stream.end(Why::Failed(msg.clone()), clock());
                return Err(Error::Protocol(msg));
            }
        };
        let mut opening = Vec::with_capacity(8 + ver_bytes.len());
        opening.extend_from_slice(TWS_MAGIC);
        opening.extend_from_slice(&ver_len.to_be_bytes());
        opening.extend_from_slice(ver_bytes);

        let stream_id = stream.name();
        let mut conn = Self {
            sock,
            receipt: receipt.clone(),
            stream: Some(stream),
            backlog: BacklogTracker::new(stream_id),
            clock,
            buf: Vec::with_capacity(16 * 1024),
            pos: 0,
            max_unit_bytes,
            endpoints,
            last_sent_seq: None,
            last_received_seq: None,
            last_ended_seq: None,
        };

        if let Err(err) = conn
            .sock
            .write_all(&opening)
            .and_then(|()| conn.sock.flush())
        {
            let msg = format!("tws opening write: {err}");
            conn.finish_stream(Why::Failed(msg))?;
            return Err(Error::Io(err));
        }
        conn.record_sent(KIND_CLIENT_OPENING, opening, (conn.clock)())?;
        Ok(conn)
    }

    pub fn endpoints(&self) -> &Endpoints {
        &self.endpoints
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

    pub fn wait(&self, poll: &WakeablePoll, timeout: Option<Duration>) -> io::Result<Ready> {
        if !self.available().is_empty() {
            return Ok(Ready {
                socket_readable: true,
                socket_hangup_or_err: false,
                woken: false,
            });
        }
        poll.wait(&self.sock, timeout)
    }

    /// Send one length-prefixed TWS message payload, recording the payload bytes onto the tape.
    pub fn send(&mut self, payload: &[u8]) -> Result<Stamp, Error> {
        match self.send_unit_checked(payload) {
            Ok((_seq, at)) => Ok(at),
            Err(SendError::BeforeWire(err) | SendError::AfterWrite { cause: err, .. }) => Err(err),
        }
    }

    /// Send one length-prefixed TWS unit while separating pre-wire validation failures
    /// (`SendError::BeforeWire`) from post-write-entry socket failures (`SendError::AfterWrite`),
    /// recording `KIND_UNIT` (`What::Sent`) immediately on write entry so indeterminate order or
    /// `whatIf` sends stay witnessed on the tape.
    pub fn send_unit_checked(&mut self, payload: &[u8]) -> Result<(Seq, Stamp), SendError> {
        self.send_unit_with_hook(payload, |_| Ok(()))
    }

    /// Checked TWS send with an optional pre-write gate evaluated immediately before `write_all`.
    pub fn send_unit_with_hook<F>(
        &mut self,
        payload: &[u8],
        pre_write_check: F,
    ) -> Result<(Seq, Stamp), SendError>
    where
        F: FnOnce(Stamp) -> Result<(), String>,
    {
        struct BorrowedHookedUnit<'a, F> {
            payload: &'a [u8],
            hook: F,
        }
        impl<F> AuthorizedUnit for BorrowedHookedUnit<'_, F>
        where
            F: FnOnce(Stamp) -> Result<(), String>,
        {
            type Rejection = String;
            fn materialize_at(self, gate_at: Stamp) -> Result<Vec<u8>, String> {
                (self.hook)(gate_at)?;
                Ok(self.payload.to_vec())
            }
        }
        self.send_unit_authorized(BorrowedHookedUnit {
            payload,
            hook: pre_write_check,
        })
    }

    /// Checked TWS send consuming a single-use [`AuthorizedUnit`] witness right before `write_all`.
    ///
    /// Verifies the stream is open before consuming `auth`, evaluates `auth.materialize_at(gate_at)`,
    /// records `KIND_UNIT` (`What::Sent`) immediately on write entry, and separates `BeforeWire`
    /// from post-write indeterminate `AfterWrite` faults.
    pub fn send_unit_authorized<A>(&mut self, auth: A) -> Result<(Seq, Stamp), SendError>
    where
        A: AuthorizedUnit,
    {
        let Some(stream_id) = self.stream_id() else {
            return Err(SendError::BeforeWire(Error::Closed));
        };

        let gate_at = (self.clock)();
        let payload = match auth.materialize_at(gate_at) {
            Ok(bytes) => bytes,
            Err(rejection) => {
                return Err(SendError::BeforeWire(Error::Protocol(rejection.into())));
            }
        };
        let len_u32 = u32::try_from(payload.len()).map_err(|_| {
            SendError::BeforeWire(Error::Protocol(
                "tws outbound payload exceeds u32".to_owned(),
            ))
        })?;
        let mut framed = Vec::with_capacity(4 + payload.len());
        framed.extend_from_slice(&len_u32.to_be_bytes());
        framed.extend_from_slice(&payload);

        let sent_at = (self.clock)();
        let sent_seq = match self.record_sent(KIND_UNIT, payload, sent_at) {
            Ok(seq) => seq,
            Err(shut) => return Err(SendError::BeforeWire(Error::Tape(shut))),
        };

        if let Err(err) = self
            .sock
            .write_all(&framed)
            .and_then(|()| self.sock.flush())
        {
            let msg = format!("tws write: {err}");
            let _ = self.finish_stream(Why::Failed(msg));
            return Err(SendError::AfterWrite {
                stream_id: Some(stream_id),
                sent_seq,
                cause: Error::Io(err),
            });
        }
        let seq = sent_seq.expect("stream was open when recording sent frame");
        Ok((seq, sent_at))
    }

    /// Receive the next length-prefixed TWS payload, stamping at completion and handing it to the
    /// tape BEFORE returning it to the caller.
    pub fn recv(&mut self) -> Result<Delivered, Error> {
        // Read 4-byte big-endian length prefix.
        while self.available().len() < 4 {
            match self.fill_more() {
                Ok(0) => {
                    if self.available().is_empty() {
                        self.finish_stream(Why::Origin)?;
                        return Err(Error::Closed);
                    }
                    let obs = self.available().to_vec();
                    self.consume(obs.len());
                    let reason = format!(
                        "tws eof mid-length prefix: observed {} of 4 bytes",
                        obs.len()
                    );
                    self.record_partial(&reason, obs)?;
                    self.finish_stream(Why::Failed(reason.clone()))?;
                    return Err(Error::Protocol(reason));
                }
                Ok(_) => {}
                Err(err) => {
                    let obs = self.available().to_vec();
                    self.consume(obs.len());
                    let reason = format!("tws io during length prefix: {err}");
                    if !obs.is_empty() {
                        self.record_partial(&reason, obs)?;
                    }
                    self.finish_stream(Why::Failed(reason))?;
                    return Err(Error::Io(err));
                }
            }
        }
        let len_bytes = [
            self.available()[0],
            self.available()[1],
            self.available()[2],
            self.available()[3],
        ];
        self.consume(4);
        let payload_len =
            usize::try_from(u32::from_be_bytes(len_bytes)).expect("u32 fits usize on 64-bit host");
        if payload_len == 0 || payload_len > self.max_unit_bytes {
            let reason = format!(
                "tws invalid unit length {payload_len} (allowed 1..={})",
                self.max_unit_bytes
            );
            self.record_partial(&reason, len_bytes.to_vec())?;
            self.finish_stream(Why::Failed(reason.clone()))?;
            return Err(Error::Protocol(reason));
        }

        let mut payload = Vec::with_capacity(payload_len.min(64 * 1024));
        while payload.len() < payload_len {
            if self.available().is_empty() {
                match self.fill_more() {
                    Ok(0) => {
                        let mut obs = len_bytes.to_vec();
                        obs.extend_from_slice(&payload);
                        let reason = format!(
                            "tws eof mid-unit: got {} of {payload_len} payload bytes",
                            payload.len()
                        );
                        self.record_partial(&reason, obs)?;
                        self.finish_stream(Why::Failed(reason.clone()))?;
                        return Err(Error::Protocol(reason));
                    }
                    Ok(_) => {}
                    Err(err) => {
                        let mut obs = len_bytes.to_vec();
                        obs.extend_from_slice(&payload);
                        let reason = format!("tws io mid-unit: {err}");
                        self.record_partial(&reason, obs)?;
                        self.finish_stream(Why::Failed(reason))?;
                        return Err(Error::Io(err));
                    }
                }
            }
            let need = payload_len - payload.len();
            let take = need.min(self.available().len());
            payload.extend_from_slice(&self.available()[..take]);
            self.consume(take);
        }

        let at = (self.clock)();
        self.record_received(KIND_UNIT, payload.clone(), at)?;
        self.observe_backlog(at)?;
        Ok(Delivered { at, payload })
    }

    /// Close the TWS session explicitly by desk rule.
    pub fn close(mut self) -> Result<(), Shut> {
        self.finish_stream(Why::Desk)
    }

    /// Close the TWS session explicitly by desk rule if still open, returning the witnessed
    /// `What::Ended` sequence number (including when an earlier read/write fault already ended it).
    pub fn close_with_seq(mut self) -> Result<Option<Seq>, Shut> {
        self.finish_stream(Why::Desk)?;
        Ok(self.last_ended_seq)
    }

    fn observe_backlog(&mut self, at: Stamp) -> Result<(), Shut> {
        let user_pending = u64::try_from(self.available().len()).expect("usize fits u64");
        match socket_pending_bytes(&self.sock) {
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

    fn record_sent(&mut self, kind: u8, bytes: Vec<u8>, at: Stamp) -> Result<Option<Seq>, Shut> {
        if let Some(stream) = &self.stream {
            let seq = stream.sent(Frame { kind, bytes }, at)?;
            self.last_sent_seq = Some(seq);
            return Ok(Some(seq));
        }
        Ok(None)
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
        let mut tmp = [0u8; 16 * 1024];
        loop {
            match self.sock.read(&mut tmp) {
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
}
