//! Stop-interruptible HTTPS/1.1 client (RFC 9112) over `rustls`.

use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use rustix::event::{poll, PollFd, PollFlags, Timespec};
use rustls::{ClientConnection, StreamOwned};

use crate::sign::Header;
use crate::tls::{connect_tls_interruptible, ShutdownHandle, TrustStore};
use crate::write::WriteProbe;

/// Maximum HTTP response head size (256 KiB).
const MAX_HTTP_HEAD_BYTES: usize = 256 * 1024;
/// Maximum HTTP response body size (64 MiB).
const MAX_HTTP_BODY_BYTES: usize = 64 * 1024 * 1024;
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
    tls: StreamOwned<ClientConnection, TcpStream>,
    host: String,
    buf: Vec<u8>,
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
            closed: false,
        })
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
        if self.tls.sock.set_nonblocking(true).is_err() {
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
        if self.tls.sock.set_nonblocking(false).is_err() {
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
        self.request_tracked_with_deadline(method, target, headers, body, stop, None)
    }

    /// Like [`request_tracked`], enforcing an explicit monotonic `deadline` immediately before the
    /// first byte of the HTTP request is written to the socket (catching expiration that occurred
    /// during TCP/TLS handshake before anything reaches the wire).
    pub fn request_tracked_with_deadline(
        &mut self,
        method: &str,
        target: &str,
        headers: &[Header],
        body: Option<&[u8]>,
        stop: &AtomicBool,
        probe: Option<&mut WriteProbe>,
    ) -> (bool, io::Result<Response>) {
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
        let mut req = Vec::with_capacity(512);
        if let Err(err) = (|| -> io::Result<()> {
            write!(req, "{method} {target} HTTP/1.1\r\n")?;
            write!(req, "Host: {}\r\n", self.host)?;
            write!(req, "Accept: application/json\r\n")?;
            if !has_connection_hdr {
                write!(req, "Connection: keep-alive\r\n")?;
            }
            for h in headers {
                write!(req, "{}: {}\r\n", h.name, h.value)?;
            }
            if let Some(payload) = body {
                write!(req, "Content-Length: {}\r\n", payload.len())?;
            }
            req.extend_from_slice(b"\r\n");
            if let Some(payload) = body {
                req.extend_from_slice(payload);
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
                    if let Err(err) = self.tls.sock.set_write_timeout(Some(rem)) {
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
                let result = p.send(&mut self.tls, &req, stop);
                (p.attempt().is_some(), result)
            }
            None => (
                true,
                self.tls.write_all(&req).and_then(|()| self.tls.flush()),
            ),
        };
        if let Err(err) = write {
            // Partial writes are uncertain. A failed final time/stop check isn't a write.
            self.closed |= attempted;
            return (attempted, Err(err));
        }

        match self.read_response(method, stop) {
            Ok(resp) => (true, Ok(resp)),
            Err(err) => {
                self.closed = true;
                (true, Err(err))
            }
        }
    }

    fn read_response(&mut self, method: &str, stop: &AtomicBool) -> io::Result<Response> {
        let (status, http_minor, resp_headers) = loop {
            let head_end = self.read_until_head_end(stop)?;
            let mut parsed_headers = [httparse::EMPTY_HEADER; 96];
            let mut parsed = httparse::Response::new(&mut parsed_headers);
            let (status_code, minor) = match parsed.parse(&self.buf[..head_end]) {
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
            self.buf.drain(..head_end);
            if (100..200).contains(&status_code) {
                continue;
            }
            break (status_code, minor, hdrs);
        };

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
            self.closed = true;
        }

        let is_chunked = resp_headers.iter().any(|(k, v)| {
            k.eq_ignore_ascii_case("transfer-encoding")
                && v.split(',')
                    .any(|tok| tok.trim().eq_ignore_ascii_case("chunked"))
        });

        // Reject conflicting duplicate Content-Length headers (RFC 9112 §6.3).
        let mut content_length: Option<usize> = None;
        for (k, v) in &resp_headers {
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

        let resp_body = if method.eq_ignore_ascii_case("HEAD") || status == 204 || status == 304 {
            Vec::new()
        } else if is_chunked {
            self.read_chunked_body(stop)?
        } else if let Some(len) = content_length {
            if len > MAX_HTTP_BODY_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "HTTP Content-Length exceeds MAX_HTTP_BODY_BYTES",
                ));
            }
            self.read_exact_body(len, stop)?
        } else {
            self.closed = true;
            self.read_until_eof(stop)?
        };

        Ok(Response {
            status,
            headers: resp_headers,
            body: resp_body,
        })
    }

    fn fill_more(&mut self, stop: &AtomicBool) -> io::Result<usize> {
        if stop.load(Ordering::Acquire) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        let mut tmp = [0u8; 16 * 1024];
        let n = self.tls.read(&mut tmp)?;
        // Never discard already-received bytes when `n > 0`.
        if n > 0 {
            self.buf.extend_from_slice(&tmp[..n]);
        }
        Ok(n)
    }

    fn read_until_head_end(&mut self, stop: &AtomicBool) -> io::Result<usize> {
        loop {
            if let Some(pos) = find_crlf_crlf(&self.buf) {
                return Ok(pos + 4);
            }
            if self.buf.len() > MAX_HTTP_HEAD_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "HTTP response head exceeds 256 KiB",
                ));
            }
            if self.fill_more(stop)? == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "EOF before HTTP head end",
                ));
            }
        }
    }

    fn read_exact_body(&mut self, len: usize, stop: &AtomicBool) -> io::Result<Vec<u8>> {
        while self.buf.len() < len {
            if self.fill_more(stop)? == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "EOF inside content-length HTTP body",
                ));
            }
        }
        Ok(self.buf.drain(..len).collect())
    }

    fn read_until_eof(&mut self, stop: &AtomicBool) -> io::Result<Vec<u8>> {
        while self.fill_more(stop)? > 0 {
            if self.buf.len() > MAX_HTTP_BODY_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "HTTP response body exceeds MAX_HTTP_BODY_BYTES",
                ));
            }
        }
        Ok(std::mem::take(&mut self.buf))
    }

    fn read_chunked_body(&mut self, stop: &AtomicBool) -> io::Result<Vec<u8>> {
        let mut out = Vec::new();
        loop {
            let line_end = loop {
                if let Some(pos) = find_crlf(&self.buf) {
                    break pos;
                }
                if self.buf.len() > MAX_CHUNK_LINE_BYTES {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "HTTP chunk-size line exceeds limit",
                    ));
                }
                if self.fill_more(stop)? == 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "EOF reading chunk size",
                    ));
                }
            };
            let line = std::str::from_utf8(&self.buf[..line_end])
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "non-utf8 chunk size"))?;
            let hex_part = match line.split_once(';') {
                Some((head, _)) => head.trim(),
                None => line.trim(),
            };
            let chunk_len = usize::from_str_radix(hex_part, 16).map_err(|_| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("bad chunk size {hex_part:?}"),
                )
            })?;
            self.buf.drain(..line_end + 2);
            if chunk_len == 0 {
                loop {
                    let trailer_end = loop {
                        if let Some(pos) = find_crlf(&self.buf) {
                            break pos;
                        }
                        if self.buf.len() > MAX_CHUNK_LINE_BYTES {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                "HTTP chunk trailer line exceeds limit",
                            ));
                        }
                        if self.fill_more(stop)? == 0 {
                            return Err(io::Error::new(
                                io::ErrorKind::UnexpectedEof,
                                "EOF before chunked trailer terminator",
                            ));
                        }
                    };
                    self.buf.drain(..trailer_end + 2);
                    if trailer_end == 0 {
                        return Ok(out);
                    }
                }
            }
            let new_total = out.len().checked_add(chunk_len).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "chunked body size overflow")
            })?;
            if new_total > MAX_HTTP_BODY_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "chunked HTTP body exceeds MAX_HTTP_BODY_BYTES",
                ));
            }
            let need = chunk_len.checked_add(2).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "chunk length overflow")
            })?;
            while self.buf.len() < need {
                if self.fill_more(stop)? == 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "EOF reading chunk payload",
                    ));
                }
            }
            if &self.buf[chunk_len..need] != b"\r\n" {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "missing CRLF after HTTP chunk payload",
                ));
            }
            out.extend_from_slice(&self.buf[..chunk_len]);
            self.buf.drain(..need);
        }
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
    fn find_delimiters_and_crlf_checks_work() {
        assert_eq!(find_crlf(b"1a\r\nabc"), Some(2));
        assert_eq!(find_crlf_crlf(b"HTTP/1.1 200 OK\r\n\r\n{}"), Some(15));
        assert!(check_no_crlf("target", "/v1/orders").is_ok());
        assert!(check_no_crlf("target", "/v1/orders\r\nX-Inject: 1").is_err());
    }
}
