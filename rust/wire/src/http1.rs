//! Stop-interruptible HTTPS/1.1 client (RFC 9112) over `rustls`.

use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::os::fd::{AsFd, BorrowedFd};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use rustix::event::{poll, PollFd, PollFlags, Timespec};
use rustls::{ClientConnection, StreamOwned};

use crate::tcp::Stamped;

use crate::sign::Header;
use crate::tls::{connect_tls_interruptible, ShutdownHandle, TrustStore};
use crate::write::WriteProbe;

// classified(measured_machine): bounded HTTP/1.1 response header cap preventing OOM
/// Maximum HTTP response head size (256 KiB).
const MAX_HTTP_HEAD_BYTES: usize = 256 * 1024;
// classified(measured_machine): bounded HTTP/1.1 response body cap preventing OOM
/// Maximum HTTP response body size (64 MiB).
const MAX_HTTP_BODY_BYTES: usize = 64 * 1024 * 1024;
// classified(measured_machine): bounded HTTP/1.1 chunk/trailer line cap preventing OOM
/// Maximum HTTP chunk size / trailer line length (8 KiB).
const MAX_CHUNK_LINE_BYTES: usize = 8 * 1024;

/// Complete HTTP/1.1 response.
#[derive(Debug, Clone)]
pub struct Response {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

impl Response {
    pub fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }
}

fn check_no_crlf(label: &str, value: &str) -> io::Result<()> {
    if value.as_bytes().iter().any(|&b| b == b'\r' || b == b'\n') {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("CRLF forbidden in HTTP {label}"),
        ));
    }
    Ok(())
}

/// HTTPS/1.1 connection with immediate stop interruption, RFC 9112 keep-alive reuse, and idle
/// socket liveness detection.
pub struct HttpConnection {
    tls: StreamOwned<ClientConnection, Stamped>,
    host: String,
    buf: Vec<u8>,
    req_buf: Vec<u8>,
    closed: bool,
}

impl HttpConnection {
    pub fn connect_interruptible<F>(
        host: &str,
        port: u16,
        trust: &TrustStore,
        connect_timeout: Duration,
        read_timeout: Option<Duration>,
        stop: &AtomicBool,
        on_socket: F,
    ) -> io::Result<Self>
    where
        F: FnOnce(&TcpStream) -> io::Result<()>,
    {
        check_no_crlf("host", host)?;
        let addr = format!("{host}:{port}");
        let tls = connect_tls_interruptible(
            &addr,
            host,
            trust,
            connect_timeout,
            read_timeout,
            stop,
            on_socket,
        )?;
        Ok(Self {
            tls,
            host: host.to_owned(),
            buf: Vec::with_capacity(16 * 1024),
            // classified(measured_machine): initial capacity for reusable HTTP/1.1 order request buffer
            req_buf: Vec::with_capacity(512),
            closed: false,
        })
    }

    pub fn track_order_transmission(&mut self) {
        self.tls.sock.track_orders();
    }

    /// Whether this HTTP/1.1 connection completed its last exchange cleanly without closing and
    /// has zero leftover bytes in its read buffer.
    pub fn is_reusable(&self) -> bool {
        !self.closed && self.buf.is_empty()
    }

    /// Non-blocking zero-timeout TLS-aware liveness check on an idle pooled connection.
    ///
    /// Returns `true` strictly when the connection is reusable AND genuinely alive:
    /// - If `poll(2)` sees no events (`Ok(0)`), the idle socket is alive.
    /// - If `poll(2)` reports `HUP`/`ERR`/`NVAL`, the socket is dead (`false`).
    /// - If `poll(2)` reports `IN` (readable bytes), drains non-blocking through `rustls` so
    ///   TLS 1.3 post-handshake control records (e.g. `NewSessionTicket`) are consumed cleanly
    ///   (`WouldBlock` -> `true`), whereas TLS `close_notify`, TCP FIN (`Ok(0)`), RST/alert
    ///   (`Err`), or unexpected unsolicited HTTP bytes (`Ok(n > 0)`) mark the socket closed
    ///   (`false`) BEFORE any request bytes are written.
    pub fn check_idle_alive(&mut self) -> bool {
        if !self.is_reusable() {
            return false;
        }
        let mut fds = [PollFd::new(
            &self.tls.sock,
            PollFlags::IN | PollFlags::HUP | PollFlags::ERR,
        )];
        let zero = Timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        match poll(&mut fds, Some(&zero)) {
            Ok(0) => return true,
            Ok(_) => {
                let rev = fds[0].revents();
                if rev.contains(PollFlags::HUP)
                    || rev.contains(PollFlags::ERR)
                    || rev.contains(PollFlags::NVAL)
                {
                    self.closed = true;
                    return false;
                }
            }
            Err(_) => {
                self.closed = true;
                return false;
            }
        }
        if self.tls.sock.socket().set_nonblocking(true).is_err() {
            self.closed = true;
            return false;
        }
        let mut tmp = [0u8; 64];
        let alive = loop {
            match self.tls.read(&mut tmp) {
                Err(err) if err.kind() == io::ErrorKind::WouldBlock => break true,
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Ok(0) | Ok(_) | Err(_) => {
                    self.closed = true;
                    break false;
                }
            }
        };
        if self.tls.sock.socket().set_nonblocking(false).is_err() {
            self.closed = true;
            return false;
        }
        alive
    }

    pub fn connect(
        host: &str,
        port: u16,
        trust: &TrustStore,
        connect_timeout: Duration,
        read_timeout: Option<Duration>,
    ) -> io::Result<Self> {
        let never = AtomicBool::new(false);
        Self::connect_interruptible(
            host,
            port,
            trust,
            connect_timeout,
            read_timeout,
            &never,
            |_| Ok(()),
        )
    }

    pub fn shutdown_handle(&self) -> io::Result<ShutdownHandle> {
        ShutdownHandle::of(&self.tls.sock)
    }

    /// The kernel's wall-clock time for the last byte this connection has read from its socket
    /// ([`Stamped::arrived_wall_ns`]): after a response, when its last byte reached this host.
    pub fn arrived_wall_ns(&self) -> Option<u64> {
        self.tls.sock.arrived_wall_ns()
    }

    /// Execute one HTTP/1.1 request and read the full response. Returns `(bytes_written_to_wire,
    /// Result<Response>)` semantics cleanly via `request_tracked` so callers know whether bytes
    /// left the wire before any subsequent read failure.
    pub fn request(
        &mut self,
        method: &str,
        target: &str,
        headers: &[Header],
        body: Option<&[u8]>,
        stop: &AtomicBool,
    ) -> io::Result<Response> {
        let (_, res) = self.request_tracked(method, target, headers, body, stop);
        res
    }

    /// Like [`request`], additionally returning `true` if a write was attempted, even if
    /// it failed (critical for distinguishing `PreSendRefused` vs `WireUncertain`).
    pub fn request_tracked(
        &mut self,
        method: &str,
        target: &str,
        headers: &[Header],
        body: Option<&[u8]>,
        stop: &AtomicBool,
    ) -> (bool, io::Result<Response>) {
        let (attempted, sent) = self.send_request(method, target, headers, body, stop, None);
        let result = sent.and_then(|()| self.read_response(method, stop));
        if result.is_err() && attempted {
            self.closed = true;
        }
        (attempted, result)
    }

    /// Ownership of this HTTP/1.1 stream stays with the response until it
    /// completes. No retry is safe after any attempted TLS write, even WouldBlock.
    pub fn start_order(
        mut self,
        method: &str,
        target: &str,
        headers: &[Header],
        body: Option<&[u8]>,
        stop: &AtomicBool,
        probe: &mut WriteProbe,
    ) -> io::Result<PendingResponse> {
        self.tls.sock.socket().set_nonblocking(true)?;
        crate::tcp::arm_quickack(&self.tls.sock);
        let (_, sent) = self.send_request(method, target, headers, body, stop, Some(probe));
        sent?;
        Ok(PendingResponse {
            conn: self,
            decoder: ResponseDecoder::new(method),
            buffered: true,
        })
    }

    fn send_request(
        &mut self,
        method: &str,
        target: &str,
        headers: &[Header],
        body: Option<&[u8]>,
        stop: &AtomicBool,
        probe: Option<&mut WriteProbe>,
    ) -> (bool, io::Result<()>) {
        if stop.load(Ordering::Acquire) {
            return (
                false,
                Err(io::Error::new(io::ErrorKind::Interrupted, "stopped")),
            );
        }
        if let Err(err) = check_no_crlf("method", method)
            .and_then(|()| check_no_crlf("target", target))
            .and_then(|()| {
                for h in headers {
                    check_no_crlf("header name", &h.name)?;
                    check_no_crlf("header value", &h.value)?;
                }
                Ok(())
            })
        {
            return (false, Err(err));
        }

        let has_connection_hdr = headers
            .iter()
            .any(|h| h.name.eq_ignore_ascii_case("connection"));
        self.req_buf.clear();
        if let Err(err) = (|| -> io::Result<()> {
            write!(self.req_buf, "{method} {target} HTTP/1.1\r\n")?;
            write!(self.req_buf, "Host: {}\r\n", self.host)?;
            write!(self.req_buf, "Accept: application/json\r\n")?;
            if !has_connection_hdr {
                self.req_buf.extend_from_slice(b"Connection: keep-alive\r\n");
            }
            for h in headers {
                write!(self.req_buf, "{}: {}\r\n", h.name, h.value)?;
            }
            if let Some(payload) = body {
                write!(self.req_buf, "Content-Length: {}\r\n", payload.len())?;
            }
            self.req_buf.extend_from_slice(b"\r\n");
            if let Some(payload) = body {
                self.req_buf.extend_from_slice(payload);
            }
            Ok(())
        })() {
            return (false, Err(err));
        }

        // Final pre-write check: catch stop or deadline expiration that occurred during TCP/TLS
        // handshake immediately before writing a single byte of the request onto the wire.
        if stop.load(Ordering::Acquire) {
            return (
                false,
                Err(io::Error::new(io::ErrorKind::Interrupted, "stopped")),
            );
        }
        if let Some(p) = probe.as_ref() {
            match p.deadline.checked_duration_since(Instant::now()) {
                Some(rem) if !rem.is_zero() => {
                    if let Err(err) = self.tls.sock.socket().set_write_timeout(Some(rem)) {
                        return (false, Err(err));
                    }
                }
                _ => {
                    return (
                        false,
                        Err(io::Error::new(
                            io::ErrorKind::TimedOut,
                            "deadline expired immediately before socket write",
                        )),
                    );
                }
            }
        }

        let (attempted, write) = match probe {
            Some(p) => {
                let first = self.tls.sock.sent();
                let result = p.send(&mut self.tls, &self.req_buf, stop);
                self.tls.sock.track_write(first, p);
                (p.attempt().is_some(), result)
            }
            None => (
                true,
                self.tls
                    .write_all(&self.req_buf)
                    .and_then(|()| self.tls.flush()),
            ),
        };
        if let Err(err) = write {
            // Partial writes are uncertain. A failed final time/stop check isn't a write.
            self.closed |= attempted;
            return (attempted, Err(err));
        }

        (attempted, Ok(()))
    }

    fn read_response(&mut self, method: &str, stop: &AtomicBool) -> io::Result<Response> {
        let mut decoder = ResponseDecoder::new(method);
        let mut eof = false;
        loop {
            if let Some(response) = decoder.consume(&mut self.buf, eof, &mut |_| {})? {
                self.closed |= decoder.close;
                return Ok(response);
            }
            eof = self.fill_more(stop)? == 0;
        }
    }

    fn fill_more(&mut self, stop: &AtomicBool) -> io::Result<usize> {
        if stop.load(Ordering::Acquire) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        let mut tmp = [0u8; 16 * 1024];
        let n = self.tls.read(&mut tmp)?;
        // Never discard already-received bytes when `n > 0`.
        if n > 0 {
            crate::tcp::arm_quickack(&self.tls.sock);
            self.buf.extend_from_slice(&tmp[..n]);
        }
        Ok(n)
    }
}

/// Exactly one outstanding application request. Reads at most one TLS buffer
/// per visit; a busy or partially delivered message cannot starve other peers.
pub struct PendingResponse {
    conn: HttpConnection,
    decoder: ResponseDecoder,
    buffered: bool,
}

impl AsFd for PendingResponse {
    fn as_fd(&self) -> BorrowedFd<'_> {
        self.conn.tls.sock.as_fd()
    }
}

impl PendingResponse {
    /// Payload retained for an incomplete reply (header and TLS scratch each
    /// have independent protocol bounds, not a full body allocation per slot).
    pub fn body_bytes(&self) -> usize {
        match &self.decoder.response {
            Some(r) => r.body.len(),
            None => 0,
        }
    }
    pub fn buffered(&self) -> bool {
        self.buffered
    }
    pub fn wants_write(&self) -> bool {
        self.conn.tls.conn.wants_write()
    }
    /// Report final headers exactly once, before a possible wait for the body.
    pub fn advance(
        &mut self,
        stop: &AtomicBool,
        mut headers: impl FnMut(&Response),
    ) -> io::Result<Option<Response>> {
        let eof = match self.conn.fill_more(stop) {
            Ok(n) => {
                self.buffered = n != 0;
                n == 0
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                self.buffered = false;
                return Ok(None);
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted && !stop.load(Ordering::Acquire) => {
                self.buffered = true;
                return Ok(None);
            }
            Err(e) => return Err(e),
        };
        self.decoder.consume(&mut self.conn.buf, eof, &mut headers)
    }

    pub fn into_idle(mut self) -> io::Result<Option<HttpConnection>> {
        if !matches!(self.decoder.phase, Body::Complete)
            || self.decoder.close
            || !self.conn.is_reusable()
        {
            return Ok(None);
        }
        self.conn.tls.sock.socket().set_nonblocking(false)?;
        self.conn.closed = false;
        Ok(Some(self.conn))
    }
}

#[derive(Clone, Copy)]
enum Body {
    Head,
    Length(usize),
    UntilEof,
    ChunkSize,
    Chunk(usize),
    Separator,
    Trailers,
    Complete,
}

/// Shared parser for streaming market reads and multiplexed order replies. All
/// progress survives WouldBlock, including a split CRLF, chunk or trailer.
struct ResponseDecoder {
    head_only: bool,
    phase: Body,
    response: Option<Response>,
    close: bool,
    searched: usize,
    head_bytes: usize,
}

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

impl ResponseDecoder {
    fn new(method: &str) -> Self {
        Self {
            head_only: method.eq_ignore_ascii_case("HEAD"),
            phase: Body::Head,
            response: None,
            close: false,
            searched: 0,
            head_bytes: 0,
        }
    }
    fn head(&mut self, bytes: &[u8], headers: &mut impl FnMut(&Response)) -> io::Result<()> {
        let mut parsed_headers = [httparse::EMPTY_HEADER; 96];
        let mut parsed = httparse::Response::new(&mut parsed_headers);
        let (status_code, minor) = match parsed.parse(bytes) {
            Ok(httparse::Status::Complete(_)) => {
                let code = parsed.code.ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "missing HTTP status")
                })?;
                let minor = parsed.version.ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "missing HTTP version")
                })?;
                (code, minor)
            }
            Ok(httparse::Status::Partial) => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "partial HTTP head",
                ))
            }
            Err(err) => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("HTTP head parse: {err}"),
                ))
            }
        };
        let mut hdrs = Vec::with_capacity(parsed.headers.len());
        for h in parsed.headers.iter() {
            let val = String::from_utf8_lossy(h.value).trim().to_owned();
            hdrs.push((h.name.to_owned(), val));
        }

        if (100..200).contains(&status_code) {
            if status_code == 101 {
                return Err(invalid("unsupported HTTP protocol upgrade"));
            }
            return Ok(());
        }
        let status = status_code;
        let http_minor = minor;
        let reply = Response {
            status,
            headers: hdrs,
            body: Vec::new(),
        };
        headers(&reply);
        let resp_headers = &reply.headers;
        let server_close = resp_headers.iter().any(|(k, v)| {
            k.eq_ignore_ascii_case("connection")
                && v.split(',')
                    .any(|tok| tok.trim().eq_ignore_ascii_case("close"))
        });
        let server_keep_alive = resp_headers.iter().any(|(k, v)| {
            k.eq_ignore_ascii_case("connection")
                && v.split(',')
                    .any(|tok| tok.trim().eq_ignore_ascii_case("keep-alive"))
        });
        if server_close || (http_minor == 0 && !server_keep_alive) {
            self.close = true;
        }

        let is_chunked = resp_headers.iter().any(|(k, v)| {
            k.eq_ignore_ascii_case("transfer-encoding")
                && v.split(',')
                    .any(|tok| tok.trim().eq_ignore_ascii_case("chunked"))
        });

        // Reject conflicting duplicate Content-Length headers (RFC 9112 §6.3).
        let mut content_length: Option<usize> = None;
        for (k, v) in resp_headers {
            if k.eq_ignore_ascii_case("content-length") {
                let parsed_len = v.trim().parse::<usize>().map_err(|_| {
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid Content-Length {v:?}"),
                    )
                })?;
                if let Some(prev) = content_length {
                    if prev != parsed_len {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "conflicting duplicate Content-Length headers",
                        ));
                    }
                }
                content_length = Some(parsed_len);
            }
        }

        self.phase = if self.head_only || status == 204 || status == 304 {
            Body::Complete
        } else if is_chunked {
            Body::ChunkSize
        } else if let Some(len) = content_length {
            if len > MAX_HTTP_BODY_BYTES {
                return Err(invalid("HTTP response exceeds body bound"));
            }
            Body::Length(len)
        } else {
            self.close = true;
            Body::UntilEof
        };
        self.response = Some(reply);
        Ok(())
    }

    fn append(&mut self, bytes: &[u8]) -> io::Result<()> {
        let response = self.response.as_mut().expect("head before body");
        if bytes.len() > MAX_HTTP_BODY_BYTES - response.body.len() {
            return Err(invalid("HTTP response exceeds body bound"));
        }
        response.body.extend_from_slice(bytes);
        Ok(())
    }

    fn consume(
        &mut self,
        buf: &mut Vec<u8>,
        eof: bool,
        headers: &mut impl FnMut(&Response),
    ) -> io::Result<Option<Response>> {
        let mut used = 0;
        loop {
            let rest = &buf[used..];
            match self.phase {
                Body::Head => {
                    let Some(at) = find_crlf_crlf(&rest[self.searched..]) else {
                        if rest.len() > MAX_HTTP_HEAD_BYTES - self.head_bytes {
                            return Err(invalid("HTTP head exceeds limit"));
                        }
                        // classified(wire_fact): RFC 9112 §2.1 CRLFCRLF header terminator spans 4 bytes (overlap 3)
                        self.searched = rest.len() - rest.len().min(3);
                        break;
                    };
                    let n = self.searched + at + 4;
                    if n > MAX_HTTP_HEAD_BYTES - self.head_bytes {
                        return Err(invalid("HTTP head exceeds limit"));
                    }
                    self.head_bytes += n;
                    self.searched = 0;
                    self.head(&rest[..n], headers)?;
                    used += n;
                }
                Body::Length(left) | Body::Chunk(left) => {
                    let n = left.min(rest.len());
                    self.append(&rest[..n])?;
                    used += n;
                    self.phase = match (matches!(self.phase, Body::Length(_)), left - n) {
                        (true, 0) => Body::Complete,
                        (true, n) => Body::Length(n),
                        (false, 0) => Body::Separator,
                        (false, n) => Body::Chunk(n),
                    };
                    if n < left {
                        break;
                    }
                }
                Body::UntilEof => {
                    self.append(rest)?;
                    used += rest.len();
                    if !eof {
                        break;
                    }
                    self.phase = Body::Complete;
                }
                Body::ChunkSize | Body::Trailers => {
                    let Some(at) = find_crlf(&rest[self.searched..]) else {
                        if rest.len() > MAX_CHUNK_LINE_BYTES + 1 {
                            return Err(invalid("chunk line exceeds limit"));
                        }
                        self.searched = rest.len() - rest.len().min(1);
                        break;
                    };
                    let end = self.searched + at;
                    self.searched = 0;
                    if end > MAX_CHUNK_LINE_BYTES {
                        return Err(invalid("chunk line exceeds limit"));
                    }
                    used += end + 2;
                    if matches!(self.phase, Body::Trailers) {
                        if end == 0 {
                            self.phase = Body::Complete;
                        }
                        continue;
                    }
                    let line = std::str::from_utf8(&rest[..end])
                        .map_err(|_| invalid("non-utf8 chunk size"))?;
                    let hex = match line.split_once(';') {
                        Some((part, _)) => part.trim(),
                        None => line.trim(),
                    };
                    if !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
                        return Err(invalid("bad chunk size"));
                    }
                    let n =
                        usize::from_str_radix(hex, 16).map_err(|_| invalid("bad chunk size"))?;
                    if n > MAX_HTTP_BODY_BYTES - self.response.as_ref().expect("header").body.len()
                    {
                        return Err(invalid("chunked response exceeds limit"));
                    }
                    self.phase = if n == 0 {
                        Body::Trailers
                    } else {
                        Body::Chunk(n)
                    };
                }
                Body::Separator => {
                    // classified(wire_fact): RFC 9112 §7.1 chunk terminator is 2-byte CRLF
                    if rest.len() < 2 {
                        break;
                    }
                    if &rest[..2] != b"\r\n" {
                        return Err(invalid("missing chunk CRLF"));
                    }
                    used += 2;
                    self.phase = Body::ChunkSize;
                }
                Body::Complete => {
                    buf.drain(..used);
                    return self
                        .response
                        .take()
                        .map(Some)
                        .ok_or_else(|| invalid("response already consumed"));
                }
            }
        }
        buf.drain(..used);
        if eof {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "truncated HTTP response",
            ));
        }
        Ok(None)
    }
}

fn find_crlf(bytes: &[u8]) -> Option<usize> {
    bytes.windows(2).position(|w| w == b"\r\n")
}

fn find_crlf_crlf(bytes: &[u8]) -> Option<usize> {
    bytes.windows(4).position(|w| w == b"\r\n\r\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_response_split_preserves_progress_and_one_final_head() {
        let messages: &[(&[u8], &[u8])] = &[
            (b"HTTP/1.1 429 Slow\r\nRetry-After: 3\r\nContent-Length: 4\r\n\r\ntest", b"test"),
            (b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2;name=v\r\nte\r\n2\r\nst\r\n0\r\nFoo: ok\r\n\r\n", b"test"),
            (b"HTTP/1.1 204 Empty\r\n\r\n", b""),
        ];
        for &(msg, body) in messages {
            for stride in 1..=msg.len() {
                let mut parser = ResponseDecoder::new("POST");
                let mut out = None;
                let mut buf = vec![];
                let mut count = 0;
                for chunk in msg.chunks(stride) {
                    buf.extend_from_slice(chunk);
                    assert!(out.is_none());
                    out = parser
                        .consume(&mut buf, false, &mut |head| {
                            count += 1;
                            assert!(head.status >= 200);
                            if head.status == 429 {
                                assert_eq!(head.header("retry-after"), Some("3"));
                            }
                            assert!(head.body.is_empty());
                        })
                        .expect("fragment");
                }
                assert_eq!(out.expect("complete").body, body);
                assert!(buf.is_empty());
                assert_eq!(count, 1);
            }
            for end in 0..msg.len() {
                let mut parser = ResponseDecoder::new("POST");
                assert!(parser
                    .consume(&mut msg[..end].to_vec(), true, &mut |_| {})
                    .is_err());
            }
        }
    }

    #[test]
    fn fragmented_reply_errors_do_not_turn_into_partial_acceptance() {
        for data in [
            "HTTP/1.1 200 OK\r\nContent-Length: 0\r\nContent-Length: 4\r\n\r\n",
            "HTTP/1.1 200 OK\r\nContent-Length: 67108865\r\n\r\n",
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nx--",
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n4000001\r\n",
        ] {
            let mut decoder = ResponseDecoder::new("POST");
            assert!(decoder
                .consume(&mut data.as_bytes().to_vec(), false, &mut |_| {})
                .is_err());
        }
        let mut decoder = ResponseDecoder::new("POST");
        let mut buf = b"HTTP/1.0 200 OK\r\n\r\nbody".to_vec();
        assert!(decoder
            .consume(&mut buf, false, &mut |_| {})
            .expect("until close")
            .is_none());
        assert_eq!(
            decoder
                .consume(&mut buf, true, &mut |_| panic!("duplicate headers"))
                .expect("eof")
                .expect("reply")
                .body,
            b"body"
        );
        assert!(decoder.close);
    }

    #[test]
    fn find_delimiters_and_crlf_checks_work() {
        assert_eq!(find_crlf(b"1a\r\nabc"), Some(2));
        assert_eq!(find_crlf_crlf(b"HTTP/1.1 200 OK\r\n\r\n{}"), Some(15));
        assert!(check_no_crlf("target", "/v1/orders").is_ok());
        assert!(check_no_crlf("target", "/v1/orders\r\nX-Inject: 1").is_err());
    }
}
