//! Stop-interruptible HTTPS/1.1 client (RFC 9112) over `rustls`.

use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use rustls::{ClientConnection, StreamOwned};

use crate::sign::Header;
use crate::tls::{connect_tls, ShutdownHandle, TrustStore};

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

/// Persistent or single-shot HTTPS/1.1 connection with immediate stop interruption.
pub struct HttpConnection {
    tls: StreamOwned<ClientConnection, TcpStream>,
    host: String,
    buf: Vec<u8>,
}

impl HttpConnection {
    pub fn connect(
        host: &str,
        port: u16,
        trust: &TrustStore,
        connect_timeout: Duration,
        read_timeout: Option<Duration>,
    ) -> io::Result<Self> {
        let addr = format!("{host}:{port}");
        let tls = connect_tls(&addr, host, trust, connect_timeout, read_timeout)?;
        Ok(Self {
            tls,
            host: host.to_owned(),
            buf: Vec::with_capacity(16 * 1024),
        })
    }

    pub fn shutdown_handle(&self) -> io::Result<ShutdownHandle> {
        ShutdownHandle::of(&self.tls.sock)
    }

    /// Execute one HTTP/1.1 request and read the full response, checking `stop` on every read so
    /// an active streaming response aborts cleanly in milliseconds.
    pub fn request(
        &mut self,
        method: &str,
        target: &str,
        headers: &[Header],
        body: Option<&[u8]>,
        stop: &AtomicBool,
    ) -> io::Result<Response> {
        if stop.load(Ordering::Relaxed) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        let mut req = Vec::with_capacity(512);
        write!(req, "{method} {target} HTTP/1.1\r\n")?;
        write!(req, "Host: {}\r\n", self.host)?;
        write!(req, "Accept: application/json\r\n")?;
        write!(req, "Connection: keep-alive\r\n")?;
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
        self.tls.write_all(&req)?;
        self.tls.flush()?;

        // Read response head (skipping 1xx interim responses).
        let (status, resp_headers) = loop {
            let head_end = self.read_until_head_end(stop)?;
            let mut parsed_headers = [httparse::EMPTY_HEADER; 96];
            let mut parsed = httparse::Response::new(&mut parsed_headers);
            let status_code = match parsed.parse(&self.buf[..head_end]) {
                Ok(httparse::Status::Complete(_)) => parsed
                    .code
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing HTTP status"))?,
                Ok(httparse::Status::Partial) => {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "partial HTTP head"))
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
            break (status_code, hdrs);
        };

        let is_chunked = resp_headers.iter().any(|(k, v)| {
            k.eq_ignore_ascii_case("transfer-encoding")
                && v.split(',')
                    .any(|tok| tok.trim().eq_ignore_ascii_case("chunked"))
        });
        let content_length: Option<usize> = match resp_headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case("content-length"))
        {
            Some((_, v)) => Some(v.trim().parse::<usize>().map_err(|_| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("invalid Content-Length {v:?}"),
                )
            })?),
            None => None,
        };

        let resp_body = if method.eq_ignore_ascii_case("HEAD")
            || status == 204
            || status == 304
        {
            Vec::new()
        } else if is_chunked {
            self.read_chunked_body(stop)?
        } else if let Some(len) = content_length {
            self.read_exact_body(len, stop)?
        } else {
            self.read_until_eof(stop)?
        };

        Ok(Response {
            status,
            headers: resp_headers,
            body: resp_body,
        })
    }

    fn fill_more(&mut self, stop: &AtomicBool) -> io::Result<usize> {
        if stop.load(Ordering::Relaxed) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        let mut tmp = [0u8; 16 * 1024];
        let n = self.tls.read(&mut tmp)?;
        if stop.load(Ordering::Relaxed) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        self.buf.extend_from_slice(&tmp[..n]);
        Ok(n)
    }

    fn read_until_head_end(&mut self, stop: &AtomicBool) -> io::Result<usize> {
        loop {
            if let Some(pos) = find_crlf_crlf(&self.buf) {
                return Ok(pos + 4);
            }
            if self.buf.len() > 256 * 1024 {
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
        while self.fill_more(stop)? > 0 {}
        Ok(std::mem::take(&mut self.buf))
    }

    fn read_chunked_body(&mut self, stop: &AtomicBool) -> io::Result<Vec<u8>> {
        let mut out = Vec::new();
        loop {
            let line_end = loop {
                if let Some(pos) = find_crlf(&self.buf) {
                    break pos;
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
                io::Error::new(io::ErrorKind::InvalidData, format!("bad chunk size {hex_part:?}"))
            })?;
            self.buf.drain(..line_end + 2);
            if chunk_len == 0 {
                // Drain trailers until blank CRLF line.
                loop {
                    let trailer_end = loop {
                        if let Some(pos) = find_crlf(&self.buf) {
                            break pos;
                        }
                        if self.fill_more(stop)? == 0 {
                            return Ok(out);
                        }
                    };
                    self.buf.drain(..trailer_end + 2);
                    if trailer_end == 0 {
                        return Ok(out);
                    }
                }
            }
            let need = chunk_len + 2;
            while self.buf.len() < need {
                if self.fill_more(stop)? == 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "EOF reading chunk payload",
                    ));
                }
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
    fn find_delimiters_work_on_http_buffers() {
        assert_eq!(find_crlf(b"1a\r\nabc"), Some(2));
        assert_eq!(find_crlf_crlf(b"HTTP/1.1 200 OK\r\n\r\n{}"), Some(15));
    }
}
