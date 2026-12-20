//! Local mode-0600 Unix domain socket boundary between key-less `desk` and key-holding `capture`.

use std::fs;
use std::io::{self, IoSlice, Read, Write};
use std::os::fd::{AsFd, BorrowedFd};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// Socket filename inside a tape directory.
pub const SOCKET_NAME: &str = "submissions";
/// Independent derived-record lane. Persisting shadow decisions must never require order
/// authorization or occupy the order admission queue.
pub const DECISIONS_SOCKET_NAME: &str = "decisions";
/// The catalog's lane: a fresh pin of a listing custody holds pinned, which capture records as
/// `capture:custody/pin-listing`. A pin never occupies the order admission queue, and an order
/// never waits behind a pin.
pub const PINS_SOCKET_NAME: &str = "pins";

/// Maximum size of one submission message (4 MiB).
const MAX_SUBMISSION_BYTES: usize = 4 * 1024 * 1024;
/// The derived-record lane accepts up to the tape's record bound. The order lane keeps its own
/// smaller wire-message bound; whole-view witnesses do not occupy the order admission queue.
const MAX_DECISION_BYTES: usize = crate::record::MAX_ENVELOPE_BYTES;
/// Maximum size of one reply message (64 KiB).
const MAX_REPLY_BYTES: usize = 64 * 1024;
/// Bounded socket I/O timeout so a stalled client can never hang `order-boundary` or shutdown.
const IO_TIMEOUT: Duration = Duration::from_secs(5);

enum ReplyChannel {
    Socket(UnixStream),
    Local(Option<std::sync::mpsc::SyncSender<(bool, String)>>),
}

/// Accepted submission awaiting validation, WAL commit, and explicit acknowledgement reply.
pub struct PendingSubmission {
    pub payload: Vec<u8>,
    reply_limit: usize,
    reply: ReplyChannel,
}

impl PendingSubmission {
    /// Create an in-process submission without a Unix socket round-trip, delivering the
    /// admission reply onto an optional bounded channel.
    pub fn local(
        payload: Vec<u8>,
        reply: Option<std::sync::mpsc::SyncSender<(bool, String)>>,
    ) -> Self {
        Self {
            payload,
            reply_limit: MAX_REPLY_BYTES,
            reply: ReplyChannel::Local(reply),
        }
    }

    /// Reply to the submitting client with explicit status (`accepted`) and detail message.
    pub fn reply(self, accepted: bool, detail: &str) -> io::Result<()> {
        let (accepted, bytes) = if detail.len() > self.reply_limit {
            (false, "reply_exceeds_maximum_size".as_bytes())
        } else {
            (accepted, detail.as_bytes())
        };
        match self.reply {
            ReplyChannel::Socket(mut stream) => {
                if bytes.len() > MAX_REPLY_BYTES {
                    // Large decision replies are written by the preparation worker.
                    // Use the accepted socket's bounded write timeout for backpressure.
                    stream.set_nonblocking(false)?;
                }
                let len = u32::try_from(bytes.len()).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidInput, "reply too long")
                })?;
                let mut message = Vec::with_capacity(5 + bytes.len());
                message.push(u8::from(accepted));
                message.extend_from_slice(&len.to_le_bytes());
                message.extend_from_slice(bytes);
                stream.write_all(&message)?;
                stream.flush()
            }
            ReplyChannel::Local(tx) => {
                if let Some(tx) = tx {
                    let text = String::from_utf8_lossy(bytes).into_owned();
                    let _ = tx.try_send((accepted, text));
                }
                Ok(())
            }
        }
    }
}

/// Listener owned by `capture` to accept order intents or durable forecasts from `desk`.
pub struct Submissions {
    path: PathBuf,
    listener: UnixListener,
    max_bytes: usize,
    reply_limit: usize,
}

impl AsFd for Submissions {
    fn as_fd(&self) -> BorrowedFd<'_> {
        self.listener.as_fd()
    }
}

impl Submissions {
    pub fn bind(tape_dir: &Path) -> io::Result<Self> {
        Self::bind_at(tape_dir, SOCKET_NAME, ".orders", MAX_SUBMISSION_BYTES)
    }

    pub fn bind_decisions(tape_dir: &Path) -> io::Result<Self> {
        Self::bind_at(tape_dir, DECISIONS_SOCKET_NAME, ".records", MAX_DECISION_BYTES)
    }

    /// The catalog's lane ([`PINS_SOCKET_NAME`]). A pin carries the governing documents its
    /// listing cites and becomes one record, so it takes the tape's record bound.
    pub fn bind_pins(tape_dir: &Path) -> io::Result<Self> {
        Self::bind_at(tape_dir, PINS_SOCKET_NAME, ".pn", MAX_DECISION_BYTES)
    }

    fn bind_at(tape_dir: &Path, name: &str, staging: &str, max_bytes: usize) -> io::Result<Self> {
        fs::create_dir_all(tape_dir)?;
        fs::set_permissions(tape_dir, fs::Permissions::from_mode(0o700))?;
        let path = tape_dir.join(name);
        // bind(2) creates a name before listen(2). Publish only a ready
        // listener; retrying a submission is not a safe readiness protocol.
        // The tape writer holds the exclusive directory lock. Each lane stages
        // under a name of its own, shorter than its public name for sockaddr_un
        // path limits, so two lanes bound together never share one.
        let staging = tape_dir.join(staging);
        match fs::remove_file(&staging) {
            Ok(()) => (),
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            Err(e) => return Err(e),
        }
        let listener = UnixListener::bind(&staging)?;
        fs::set_permissions(&staging, fs::Permissions::from_mode(0o600))?;
        listener.set_nonblocking(true)?;
        fs::rename(staging, &path)?;
        Ok(Self {
            path,
            listener,
            max_bytes,
            reply_limit: if name == DECISIONS_SOCKET_NAME { MAX_DECISION_BYTES } else { MAX_REPLY_BYTES },
        })
    }

    /// Accept one connection without waiting for its header or body.
    pub fn try_begin(&self) -> io::Result<Option<Incoming>> {
        match self.listener.accept() {
            Ok((stream, _)) => {
                for res in [
                    stream.set_nonblocking(true),
                    stream.set_write_timeout(Some(IO_TIMEOUT)),
                ] {
                    match res {
                        Ok(()) => {}
                        Err(e)
                            if matches!(
                                e.kind(),
                                io::ErrorKind::InvalidInput
                                    | io::ErrorKind::ConnectionReset
                                    | io::ErrorKind::BrokenPipe
                            ) =>
                        {
                            // macOS XNU returns EINVAL/ECONNRESET/EPIPE when a peer drops a
                            // UnixStream before `accept()` completes; discard the dead connection.
                            return Ok(None);
                        }
                        Err(e) => return Err(e),
                    }
                }
                Ok(Some(Incoming {
                    stream,
                    expires: Instant::now() + IO_TIMEOUT,
                    max_bytes: self.max_bytes,
                    reply_limit: self.reply_limit,
                    header: [0; 4],
                    used: 0,
                    payload: Vec::new(),
                }))
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => Ok(None),
            Err(e) => Err(e),
        }
    }
}

/// The header and payload belong to one socket. No allocation of the declared
/// frame size just because a client has sent four bytes.
pub struct Incoming {
    stream: UnixStream,
    expires: Instant,
    max_bytes: usize,
    reply_limit: usize,
    header: [u8; 4],
    used: usize,
    payload: Vec<u8>,
}

pub enum Progress {
    Partial(Incoming),
    Complete(PendingSubmission),
}

impl AsFd for Incoming {
    fn as_fd(&self) -> BorrowedFd<'_> {
        self.stream.as_fd()
    }
}

impl Incoming {
    pub fn payload_bytes(&self) -> usize {
        self.payload.len()
    }

    pub fn reject(self, reason: &str) {
        let _ = PendingSubmission {
            payload: Vec::new(),
            reply: ReplyChannel::Socket(self.stream),
            reply_limit: self.reply_limit,
        }
        .reply(false, reason);
    }

    pub fn expires(&self) -> Instant {
        self.expires
    }

    /// Read only this length-prefixed message. WouldBlock retains the exact
    /// bytes and the original deadline. EOF cannot promote a truncated frame.
    pub fn advance(mut self) -> io::Result<Progress> {
        let eof = || io::Error::new(io::ErrorKind::UnexpectedEof, "incomplete submission");
        let expired = || io::Error::new(io::ErrorKind::TimedOut, "submission timed out");
        if Instant::now() >= self.expires {
            return Err(expired());
        }
        while self.used < self.header.len() {
            match self.stream.read(&mut self.header[self.used..]) {
                Ok(0) => return Err(eof()),
                Ok(n) => self.used += n,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    return Ok(Progress::Partial(self))
                }
                Err(e) => return Err(e),
            }
        }
        let len = u32::from_le_bytes(self.header);
        let size = usize::try_from(len).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidData, "submission length overflow")
        })?;
        if size > self.max_bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "submission exceeds maximum size",
            ));
        }
        let remaining = u64::try_from(size - self.payload.len()).expect("bounded by frame length");
        match (&mut self.stream)
            .take(remaining)
            .read_to_end(&mut self.payload)
        {
            Ok(_) if self.payload.len() != size => return Err(eof()),
            Ok(_) => {}
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Ok(Progress::Partial(self)),
            Err(e) => return Err(e),
        }
        if Instant::now() >= self.expires {
            return Err(expired());
        }
        // Neither listener may wait on a client that stopped reading.
        Ok(Progress::Complete(PendingSubmission {
            payload: self.payload,
            reply: ReplyChannel::Socket(self.stream),
            reply_limit: self.reply_limit,
        }))
    }
}

impl Drop for Submissions {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

/// Client used by `desk` to submit a payload to `capture`.
pub struct Submitter {
    path: PathBuf,
    max_bytes: usize,
    reply_limit: usize,
}

impl Submitter {
    pub fn new(tape_dir: &Path) -> Self {
        Self {
            path: tape_dir.join(SOCKET_NAME),
            max_bytes: MAX_SUBMISSION_BYTES,
            reply_limit: MAX_REPLY_BYTES,
        }
    }

    pub fn decisions(tape_dir: &Path) -> Self {
        Self {
            path: tape_dir.join(DECISIONS_SOCKET_NAME),
            max_bytes: MAX_DECISION_BYTES,
            reply_limit: MAX_DECISION_BYTES,
        }
    }

    /// The catalog's lane ([`PINS_SOCKET_NAME`]).
    pub fn pins(tape_dir: &Path) -> Self {
        Self {
            path: tape_dir.join(PINS_SOCKET_NAME),
            max_bytes: MAX_DECISION_BYTES,
            reply_limit: MAX_REPLY_BYTES,
        }
    }

    /// Submit `payload` and wait for `capture`'s post-validation, post-WAL reply.
    pub fn send(&self, payload: &[u8]) -> io::Result<String> {
        self.begin(payload)?.finish()
    }

    /// Submit `payload` and wait for `capture`'s answer: its reply once it has recorded the
    /// submission, or why it is not recorded.
    pub fn record(&self, payload: &[u8]) -> Result<String, Unrecorded> {
        if payload.len() > self.max_bytes {
            return Err(Unrecorded::Refused(format!(
                "{} bytes, over this lane's {}",
                payload.len(),
                self.max_bytes
            )));
        }
        self.begin(payload).map_err(Unrecorded::Unanswered)?.reply()
    }

    /// Submit `payload` and wait up to `wait` for the reply. Capture answers an order once the
    /// fold has taken every receipt sequenced before it, so the reply can come as late as the
    /// order's own deadline; its sender waits that long, and the I/O bound after it.
    pub fn send_within(&self, payload: &[u8], wait: Duration) -> io::Result<String> {
        self.begin(payload)?.finish_within(wait)
    }

    fn connect(&self) -> io::Result<UnixStream> {
        let stream = UnixStream::connect(&self.path)?;
        stream.set_read_timeout(Some(Duration::from_secs(20)))?;
        Ok(stream)
    }

    /// Prepare a single-use connection off the publication thread. The
    /// client starts its expiry before connect, never later than accept.
    pub fn prepare(&self) -> io::Result<PreparedSubmission> {
        let expires = Instant::now() + IO_TIMEOUT;
        let stream = self.connect()?;
        stream.set_nonblocking(true)?;
        Ok(PreparedSubmission { stream, expires, max_bytes: self.max_bytes, reply_limit: self.reply_limit })
    }

    /// Submit a complete frame without waiting for venue feedback.
    pub fn begin(&self, payload: &[u8]) -> io::Result<PendingReply> {
        let header = header(payload, self.max_bytes)?;
        let mut stream = self.connect()?;
        stream.set_write_timeout(Some(IO_TIMEOUT))?;
        let mut offset = 0;
        while offset < header.len() + payload.len() {
            match write_chunk(&mut stream, &header, payload, offset) {
                Ok(n) => offset += n,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) => return Err(e),
            }
        }
        Ok(PendingReply { stream, status: None, reply_limit: self.reply_limit })
    }
}

fn header(payload: &[u8], limit: usize) -> io::Result<[u8; 4]> {
    if payload.len() > limit {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "submission exceeds maximum size"));
    }
    let size = u32::try_from(payload.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "submission length overflow"))?;
    Ok(size.to_le_bytes())
}

/// A partial transmission must be reconciled and cannot be retried from byte zero.
#[derive(Debug)]
pub enum WriteFailure {
    Unsent(io::Error),
    Uncertain(io::Error),
}

fn write_chunk(
    stream: &mut UnixStream,
    header: &[u8; 4],
    payload: &[u8],
    written: usize,
) -> io::Result<usize> {
    let mut frame = [IoSlice::new(header), IoSlice::new(payload)];
    let mut remaining = &mut frame[..];
    IoSlice::advance_slices(&mut remaining, written);
    match stream.write_vectored(remaining)? {
        0 => Err(io::ErrorKind::WriteZero.into()),
        n => Ok(n),
    }
}

pub struct PreparedSubmission {
    stream: UnixStream,
    expires: Instant,
    max_bytes: usize,
    reply_limit: usize,
}

impl PreparedSubmission {
    pub fn expired(&self) -> bool {
        Instant::now() >= self.expires
    }

    /// Only one nonblocking write on the market thread. A partial frame
    /// carries its exact bytes, position and socket to the submission worker.
    pub fn start(self, payload: Vec<u8>, authorized: impl FnOnce() -> bool) -> Result<Writing, WriteFailure> {
        let header = header(&payload, self.max_bytes).map_err(WriteFailure::Unsent)?;
        let mut frame = Writing { connection: self, header, payload, written: 0 };
        frame.advance(authorized)?;
        Ok(frame)
    }
}

pub struct Writing {
    connection: PreparedSubmission,
    header: [u8; 4],
    payload: Vec<u8>,
    written: usize,
}

impl Writing {
    pub fn complete(&self) -> bool {
        self.written == self.header.len() + self.payload.len()
    }

    /// Attempt one nonblocking write on an incomplete frame at its current offset.
    pub fn advance(&mut self, authorized: impl FnOnce() -> bool) -> Result<(), WriteFailure> {
        let failure = |e| if self.written > 0 { WriteFailure::Uncertain(e) } else { WriteFailure::Unsent(e) };
        if self.connection.expired() {
            return Err(failure(io::ErrorKind::TimedOut.into()));
        }
        if !authorized() {
            return Err(failure(io::ErrorKind::PermissionDenied.into()));
        }
        match write_chunk(&mut self.connection.stream, &self.header, &self.payload, self.written) {
            Ok(n) => self.written += n,
            Err(e) if matches!(e.kind(), io::ErrorKind::Interrupted | io::ErrorKind::WouldBlock) => {}
            Err(e) => return Err(failure(e)),
        }
        Ok(())
    }

    /// Recheck until the final byte. Once sent, a reply must be collected
    /// even if a new grant superseded this one in the meantime.
    pub fn finish(mut self, mut authorized: impl FnMut() -> bool) -> Result<PendingReply, WriteFailure> {
        while !self.complete() {
            self.advance(&mut authorized)?;
        }
        Ok(PendingReply { stream: self.connection.stream, status: None, reply_limit: self.connection.reply_limit })
    }
}

pub struct PendingReply {
    stream: UnixStream,
    status: Option<u8>,
    reply_limit: usize,
}
impl PendingReply {
    /// Preserve the standard response allowance after the caller's wait.
    pub fn finish_within(self, wait: Duration) -> io::Result<String> {
        let wait = wait
            .checked_add(IO_TIMEOUT)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "wait overflows"))?;
        self.stream.set_read_timeout(Some(wait))?;
        self.finish()
    }


    pub fn ready(&mut self) -> io::Result<bool> {
        if self.status.is_some() {
            return Ok(true);
        }
        self.stream.set_nonblocking(true)?;
        let mut byte = [0; 1];
        let read = self.stream.read(&mut byte);
        self.stream.set_nonblocking(false)?;
        match read {
            Ok(0) => Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "custody closed before receipt",
            )),
            Ok(_) => {
                self.status = Some(byte[0]);
                Ok(true)
            }
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                ) =>
            {
                Ok(false)
            }
            Err(e) => Err(e),
        }
    }
    pub fn finish(self) -> io::Result<String> {
        self.reply().map_err(|unrecorded| match unrecorded {
            Unrecorded::Refused(text) => io::Error::other(format!("submission refused: {text}")),
            Unrecorded::Unanswered(e) => e,
        })
    }

    /// `capture`'s answer: its reply once it has recorded the submission, or why it is not
    /// recorded.
    pub fn reply(self) -> Result<String, Unrecorded> {
        let mut stream = self.stream;
        stream.set_nonblocking(false).map_err(Unrecorded::Unanswered)?;
        let mut status = [0u8; 1];
        if let Some(byte) = self.status {
            status[0] = byte;
        } else {
            stream
                .read_exact(&mut status)
                .map_err(Unrecorded::Unanswered)?;
        }
        let mut rlen_buf = [0u8; 4];
        stream
            .read_exact(&mut rlen_buf)
            .map_err(Unrecorded::Unanswered)?;
        let rlen = usize::try_from(u32::from_le_bytes(rlen_buf)).map_err(|_| {
            Unrecorded::Unanswered(io::Error::new(
                io::ErrorKind::InvalidData,
                "reply length overflow",
            ))
        })?;
        if rlen > self.reply_limit {
            return Err(Unrecorded::Unanswered(io::Error::new(
                io::ErrorKind::InvalidData,
                "reply exceeds maximum size",
            )));
        }
        let mut detail = vec![0u8; rlen];
        stream
            .read_exact(&mut detail)
            .map_err(Unrecorded::Unanswered)?;
        let text = String::from_utf8(detail).map_err(|err| {
            Unrecorded::Unanswered(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("utf8: {err}"),
            ))
        })?;
        if status[0] != 1 {
            return Err(Unrecorded::Refused(text));
        }
        Ok(text)
    }
}

/// Why a submission is not recorded: it is refused, and why (by `capture`, or over its lane's
/// bound), or no answer came from `capture` (no socket, a broken connection, a timeout), so
/// whether `capture` recorded it is not known here.
#[derive(Debug)]
pub enum Unrecorded {
    Refused(String),
    Unanswered(io::Error),
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::now;

    #[test]
    fn decision_replies_are_whole_and_other_lanes_refuse_oversize() {
        let path = std::env::temp_dir().join(format!("reply-{}", std::process::id()));
        for (listener, client, large) in [
            (Submissions::bind_decisions(&path).unwrap(), Submitter::decisions(&path), true),
            (Submissions::bind(&path).unwrap(), Submitter::new(&path), false),
            (Submissions::bind_pins(&path).unwrap(), Submitter::pins(&path), false),
        ] {
            let reply = client.begin(b"request").unwrap();
            let incoming = listener.try_begin().unwrap().unwrap();
            let Progress::Complete(pending) = incoming.advance().unwrap() else { panic!("partial") };
            let text = "x".repeat(MAX_REPLY_BYTES + 1);
            let expected = text.clone();
            let writer = std::thread::spawn(move || pending.reply(true, &text));
            if large {
                assert_eq!(reply.finish().unwrap(), expected);
            } else {
                assert_eq!(reply.finish().unwrap_err().to_string(), "submission refused: reply_exceeds_maximum_size");
            }
            writer.join().unwrap().unwrap();
        }
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn revocation_prevents_the_first_byte_and_stops_a_partial_frame() {
        let (client, mut server) = UnixStream::pair().unwrap();
        client.set_nonblocking(true).unwrap();
        let connection = || PreparedSubmission {
            stream: client.try_clone().unwrap(),
            expires: Instant::now() + IO_TIMEOUT,
            max_bytes: MAX_SUBMISSION_BYTES,
            reply_limit: MAX_REPLY_BYTES,
        };
        let bytes = vec![0x41; MAX_SUBMISSION_BYTES];
        let length = header(&bytes, MAX_SUBMISSION_BYTES).unwrap();
        assert!(matches!(connection().start(vec![1], || false), Err(WriteFailure::Unsent(_))));
        let frame = connection().start(bytes.clone(), || true).unwrap();
        assert!(!frame.complete());
        assert!(matches!(frame.finish(|| false), Err(WriteFailure::Uncertain(_))));
        drop(client);
        let mut received = Vec::new();
        server.read_to_end(&mut received).unwrap();
        assert_eq!(received[..4], length);
        assert!(received.len() < length.len() + bytes.len());
        assert_eq!(received[4..], bytes[..received.len() - 4]);
    }

    #[test]
    fn a_short_write_resumes_on_its_original_socket_and_exact_offset() {
        let (client, mut server) = UnixStream::pair().unwrap();
        client.set_nonblocking(true).unwrap();
        let connection = PreparedSubmission {
            stream: client,
            expires: Instant::now() + IO_TIMEOUT,
            max_bytes: MAX_SUBMISSION_BYTES,
            reply_limit: MAX_REPLY_BYTES,
        };
        let bytes = vec![0x41; MAX_SUBMISSION_BYTES];
        let frame = connection.start(bytes.clone(), || true).unwrap();
        assert!(!frame.complete());
        let reader = std::thread::spawn(move || {
            let mut received = Vec::new();
            server.read_to_end(&mut received).unwrap();
            received
        });
        drop(frame.finish(|| true).unwrap());
        let received = reader.join().unwrap();
        assert_eq!(received[..4], header(&bytes, MAX_SUBMISSION_BYTES).unwrap());
        assert_eq!(&received[4..], &bytes);
    }

    #[test]
    fn incomplete_read_keeps_deadline_and_payload() {
        let (stream, mut sender) = UnixStream::pair().expect("pair");
        stream.set_nonblocking(true).expect("nonblocking");
        let expires = Instant::now() + IO_TIMEOUT;
        let incoming = Incoming {
            stream,
            expires,
            max_bytes: MAX_SUBMISSION_BYTES,
            reply_limit: MAX_REPLY_BYTES,
            header: [0; 4],
            used: 0,
            payload: Vec::new(),
        };
        sender.write_all(&[3, 0, 0, 0, 42]).expect("prefix");
        let Progress::Partial(mut partial) = incoming.advance().expect("read") else {
            panic!("early completion")
        };
        assert_eq!(partial.expires(), expires);
        assert_eq!(partial.payload, [42]);
        partial.expires = Instant::now();
        sender.write_all(&[11, 12]).expect("suffix");
        assert!(matches!(partial.advance(),Err(e) if e.kind()==io::ErrorKind::TimedOut));
    }

    #[test]
    fn submission_roundtrip_waits_for_explicit_reply() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-sub-test-{}-{}",
            std::process::id(),
            now().monotonic_ns
        ));
        fs::create_dir_all(&dir).expect("mkdir");
        let server = Submissions::bind(&dir).expect("bind");
        let client = Submitter::new(&dir);
        let handle = std::thread::spawn(move || client.send(b"hello-order"));
        let mut incoming = loop {
            if let Some(sub) = server.try_begin().expect("accept") { break sub; }
            std::thread::yield_now();
        };
        let pending = loop {
            match incoming.advance().expect("read submission") {
                Progress::Partial(next) => {incoming=next;std::thread::yield_now();}
                Progress::Complete(sub) => break sub,
            }
        };
        assert_eq!(pending.payload, b"hello-order");
        pending.reply(true, "accepted").expect("reply");
        let detail = handle.join().expect("join").expect("send");
        assert_eq!(detail, "accepted");
        let _ = fs::remove_dir_all(&dir);
    }
}
