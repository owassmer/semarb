//! Stop-interruptible, stateful RFC 6455 WebSocket client over `rustls`.
//!
//! Preserves partial-frame and fragmented-message reassembly across timeouts and wakeups,
//! enforces total monotonic deadlines (never reset by internal `Ping`/`Pong`), validates RFC 6455
//! upgrade headers (`Sec-WebSocket-Accept`), caps message sizes, and wakes in microseconds via
//! [`WakeablePoll`] when subscription state changes.

use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::os::fd::{AsFd, BorrowedFd};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use base64::Engine as _;
use rustls::{ClientConnection, StreamOwned};

use crate::tcp::Stamped;

use crate::poll::WakeablePoll;
use crate::sign::Header;
use crate::tls::{connect_tls_interruptible, ShutdownHandle, TrustStore};

// classified(measured_machine): bounded WebSocket message cap preventing untrusted OOM
/// Maximum single WebSocket frame or reassembled message size (16 MiB).
pub const MAX_WS_MESSAGE_BYTES: usize = 16 * 1024 * 1024;
/// RFC 6455 §1.3 WebSocket handshake GUID.
const WS_ACCEPT_GUID: &[u8] = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11";

/// One received WebSocket message (after reassembling fragmented frames).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WsMessage {
    Text(Vec<u8>),
    Binary(Vec<u8>),
    Close(Vec<u8>),
}

/// RFC 6455 WebSocket connection over TLS with stateful reassembly and microsecond wakeups.
/// Typed error payload stored inside `io::Error::other(...)` when a WebSocket HTTP upgrade
/// handshake returns a non-101 status code (preserving exact status and `Retry-After` seconds for
/// `RateGovernor` feedback without string parsing).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WsUpgradeRejected {
    pub status: Option<u16>,
    pub retry_after_secs: Option<u64>,
}

impl std::fmt::Display for WsUpgradeRejected {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "WS upgrade refused with HTTP {:?}", self.status)
    }
}

impl std::error::Error for WsUpgradeRejected {}

fn parse_retry_after_header(headers: &[httparse::Header<'_>]) -> Option<u64> {
    for h in headers {
        if h.name.eq_ignore_ascii_case("retry-after") {
            let raw = match std::str::from_utf8(h.value) {
                Ok(s) => s.trim(),
                Err(_) => return None,
            };
            if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            let mut acc: u64 = 0;
            for b in raw.bytes() {
                acc = acc.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
            }
            return Some(acc);
        }
    }
    None
}

pub struct WsConnection {
    tls: StreamOwned<ClientConnection, Stamped>,
    buf: Vec<u8>,
    msg_opcode: Option<u8>,
    assembled: Vec<u8>,
    pending_read_err: Option<io::Error>,
    read_again: bool,
    saw_peer_frame: bool,
}

fn check_no_crlf(label: &str, value: &str) -> io::Result<()> {
    if value.as_bytes().iter().any(|&b| b == b'\r' || b == b'\n') {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("CRLF forbidden in WS {label}"),
        ));
    }
    Ok(())
}

/// Minimal pure-Rust RFC 3174 SHA-1 used exclusively for RFC 6455 `Sec-WebSocket-Accept`.
fn sha1_rfc3174(data: &[u8]) -> [u8; 20] {
    let mut h0: u32 = 0x6745_2301;
    let mut h1: u32 = 0xEFCD_AB89;
    let mut h2: u32 = 0x98BA_DCFE;
    let mut h3: u32 = 0x1032_5476;
    let mut h4: u32 = 0xC3D2_E1F0;

    let bit_len = u64::try_from(data.len()).expect("ws key fits u64") * 8;
    let mut msg = Vec::with_capacity(data.len() + 72);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 80];
        for (slot, word) in w.iter_mut().take(16).zip(chunk.as_chunks::<4>().0) {
            *slot = u32::from_be_bytes(*word);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let (mut a, mut b, mut c, mut d, mut e) = (h0, h1, h2, h3, h4);
        for (i, &wi) in w.iter().enumerate() {
            let (f, k) = match i {
                0..=19 => ((b & c) | ((!b) & d), 0x5A82_7999u32),
                20..=39 => (b ^ c ^ d, 0x6ED9_EBA1u32),
                40..=59 => ((b & c) | (b & d) | (c & d), 0x8F1B_BCDC),
                _ => (b ^ c ^ d, 0xCA62_C1D6u32),
            };
            let temp = a
                .rotate_left(5)
                .wrapping_add(f)
                .wrapping_add(e)
                .wrapping_add(k)
                .wrapping_add(wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = temp;
        }
        h0 = h0.wrapping_add(a);
        h1 = h1.wrapping_add(b);
        h2 = h2.wrapping_add(c);
        h3 = h3.wrapping_add(d);
        h4 = h4.wrapping_add(e);
    }

    let mut out = [0u8; 20];
    out[0..4].copy_from_slice(&h0.to_be_bytes());
    out[4..8].copy_from_slice(&h1.to_be_bytes());
    out[8..12].copy_from_slice(&h2.to_be_bytes());
    out[12..16].copy_from_slice(&h3.to_be_bytes());
    out[16..20].copy_from_slice(&h4.to_be_bytes());
    out
}

fn expected_ws_accept(ws_key: &str) -> String {
    let mut input = Vec::with_capacity(ws_key.len() + WS_ACCEPT_GUID.len());
    input.extend_from_slice(ws_key.as_bytes());
    input.extend_from_slice(WS_ACCEPT_GUID);
    base64::engine::general_purpose::STANDARD.encode(sha1_rfc3174(&input))
}

impl WsConnection {
    /// Connect and perform RFC 6455 upgrade, invoking `on_socket` before TLS handshake and
    /// upgrade I/O so stop interruption covers connection setup.
    #[allow(clippy::too_many_arguments)]
    pub fn connect_interruptible<F>(
        host: &str,
        port: u16,
        path: &str,
        headers: &[Header],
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
        check_no_crlf("path", path)?;
        for h in headers {
            check_no_crlf("header name", &h.name)?;
            check_no_crlf("header value", &h.value)?;
        }

        let addr = format!("{host}:{port}");
        let mut tls = connect_tls_interruptible(
            &addr,
            host,
            trust,
            connect_timeout,
            Some(connect_timeout),
            stop,
            on_socket,
        )?;

        let mut nonce = [0u8; 16];
        getrandom::fill(&mut nonce).map_err(|err| io::Error::other(format!("ws nonce: {err}")))?;
        let ws_key = base64::engine::general_purpose::STANDARD.encode(nonce);
        let expected_accept = expected_ws_accept(&ws_key);

        let mut req = Vec::with_capacity(512);
        write!(req, "GET {path} HTTP/1.1\r\n")?;
        write!(req, "Host: {host}\r\n")?;
        write!(req, "Upgrade: websocket\r\n")?;
        write!(req, "Connection: Upgrade\r\n")?;
        write!(req, "Sec-WebSocket-Key: {ws_key}\r\n")?;
        write!(req, "Sec-WebSocket-Version: 13\r\n")?;
        for h in headers {
            write!(req, "{}: {}\r\n", h.name, h.value)?;
        }
        req.extend_from_slice(b"\r\n");
        tls.write_all(&req)?;
        tls.flush()?;

        let mut buf = Vec::with_capacity(16 * 1024);
        let head_end = loop {
            if stop.load(Ordering::Acquire) {
                return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
            }
            if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                break pos + 4;
            }
            let mut tmp = [0u8; 4096];
            let n = tls.read(&mut tmp)?;
            if n == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "EOF during WS upgrade",
                ));
            }
            buf.extend_from_slice(&tmp[..n]);
            if buf.len() > 64 * 1024 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "WS upgrade response exceeds 64 KiB",
                ));
            }
        };

        let mut parsed_headers = [httparse::EMPTY_HEADER; 64];
        let mut parsed = httparse::Response::new(&mut parsed_headers);
        match parsed.parse(&buf[..head_end]) {
            Ok(httparse::Status::Complete(_)) if parsed.code == Some(101) => {}
            Ok(httparse::Status::Complete(_)) => {
                let retry_after_secs = parse_retry_after_header(parsed.headers);
                return Err(io::Error::other(WsUpgradeRejected {
                    status: parsed.code,
                    retry_after_secs,
                }));
            }
            _ => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "malformed WS upgrade response",
                ))
            }
        }
        let requested_subprotocol = headers
            .iter()
            .find(|h| h.name.eq_ignore_ascii_case("sec-websocket-protocol"))
            .map(|h| h.value.trim());
        let mut has_upgrade = false;
        let mut has_connection = false;
        let mut accept_ok = false;
        let mut echoed_subprotocol: Option<String> = None;
        for h in parsed.headers.iter() {
            let Ok(raw_val) = std::str::from_utf8(h.value) else {
                continue;
            };
            let val = raw_val.trim();
            if h.name.eq_ignore_ascii_case("upgrade") && val.eq_ignore_ascii_case("websocket") {
                has_upgrade = true;
            } else if h.name.eq_ignore_ascii_case("connection")
                && val
                    .split(',')
                    .any(|tok| tok.trim().eq_ignore_ascii_case("upgrade"))
            {
                has_connection = true;
            } else if h.name.eq_ignore_ascii_case("sec-websocket-accept") && val == expected_accept
            {
                accept_ok = true;
            } else if h.name.eq_ignore_ascii_case("sec-websocket-protocol") {
                echoed_subprotocol = Some(val.to_owned());
            }
        }
        if !has_upgrade || !has_connection || !accept_ok {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "WS 101 response failed RFC 6455 Upgrade/Connection/Sec-WebSocket-Accept check",
            ));
        }
        if let Some(req_proto) = requested_subprotocol {
            if echoed_subprotocol.as_deref() != Some(req_proto) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "WS 101 failed to negotiate Sec-WebSocket-Protocol {req_proto:?} (got {:?})",
                        echoed_subprotocol
                    ),
                ));
            }
        }

        tls.sock.socket().set_read_timeout(read_timeout)?;
        buf.drain(..head_end);
        Ok(Self {
            tls,
            buf,
            msg_opcode: None,
            assembled: Vec::new(),
            pending_read_err: None,
            // Upgrade may already have read WS bytes, including plaintext
            // buffered inside rustls that will not wake the kernel poller.
            read_again: true,
            saw_peer_frame: false,
        })
    }

    pub fn connect(
        host: &str,
        port: u16,
        path: &str,
        headers: &[Header],
        trust: &TrustStore,
        connect_timeout: Duration,
        read_timeout: Option<Duration>,
    ) -> io::Result<Self> {
        let never = AtomicBool::new(false);
        Self::connect_interruptible(
            host,
            port,
            path,
            headers,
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

    /// The kernel's wall-clock time for the last byte this connection has read from its
    /// socket: when what the latest message was made of reached this host, however long it
    /// then waited to be read ([`Stamped::arrived_wall_ns`]).
    pub fn arrived_wall_ns(&self) -> Option<u64> {
        self.tls.sock.arrived_wall_ns()
    }

    pub fn send_text(&mut self, text: &str) -> io::Result<()> {
        self.write_masked_frame(0x1, text.as_bytes())
    }

    pub fn send_binary(&mut self, data: &[u8]) -> io::Result<()> {
        self.write_masked_frame(0x2, data)
    }

    pub fn send_ping(&mut self, payload: &[u8]) -> io::Result<()> {
        // classified(wire_fact): RFC 6455 §5.5 control frame payload max 125 bytes
        if payload.len() > 125 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "WS ping payload exceeds 125 bytes",
            ));
        }
        self.write_masked_frame(0x9, payload)
    }

    pub fn send_pong(&mut self, payload: &[u8]) -> io::Result<()> {
        // classified(wire_fact): RFC 6455 §5.5 control frame payload max 125 bytes
        if payload.len() > 125 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "WS pong payload exceeds 125 bytes",
            ));
        }
        self.write_masked_frame(0xA, payload)
    }

    pub fn send_close(&mut self) -> io::Result<()> {
        self.write_masked_frame(0x8, &1000u16.to_be_bytes())
    }

    fn write_masked_frame(&mut self, opcode: u8, payload: &[u8]) -> io::Result<()> {
        let mut mask = [0u8; 4];
        getrandom::fill(&mut mask).map_err(|err| io::Error::other(format!("ws mask: {err}")))?;
        let mut frame = Vec::with_capacity(14 + payload.len());
        frame.push(0x80 | (opcode & 0x0F));
        let len = payload.len();
        // classified(wire_fact): RFC 6455 §5.2 7-bit payload length < 126 encodes inline
        if len < 126 {
            frame.push(0x80 | u8::try_from(len).expect("<126 fits u8"));
        } else if len <= usize::from(u16::MAX) {
            frame.push(0x80 | 126);
            frame.extend_from_slice(&u16::try_from(len).expect("fits u16").to_be_bytes());
        } else {
            frame.push(0x80 | 127);
            frame.extend_from_slice(&u64::try_from(len).expect("fits u64").to_be_bytes());
        }
        frame.extend_from_slice(&mask);
        for (i, &b) in payload.iter().enumerate() {
            frame.push(b ^ mask[i & 3]);
        }
        self.tls.sock.socket().set_nonblocking(false)?;
        self.tls.write_all(&frame)?;
        self.tls.flush()
    }

    /// Fill `self.buf` until it holds at least `need` bytes, stopping on `stop`, returning
    /// `Ok(false)` if `deadline` elapses or `wake` fires. Never loses partial bytes or buffered
    /// rustls plaintext.
    fn ensure_bytes_until(
        &mut self,
        need: usize,
        stop: &AtomicBool,
        deadline: Instant,
        wake: Option<&WakeablePoll>,
    ) -> io::Result<bool> {
        while self.buf.len() < need {
            if stop.load(Ordering::Acquire) {
                return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
            }
            if let Some(wp) = wake {
                if wp.take_wake() {
                    return Ok(false);
                }
            }
            let now = Instant::now();
            let Some(rem) = deadline.checked_duration_since(now) else {
                return Ok(false);
            };
            if rem.is_zero() {
                return Ok(false);
            }

            if let Some(wp) = wake {
                // Drain any already-buffered TLS plaintext or immediately readable socket bytes
                // in non-blocking mode before sleeping in poll(2).
                self.tls.sock.socket().set_nonblocking(true)?;
                let mut tmp = [0u8; 16 * 1024];
                let read_res = self.tls.read(&mut tmp);
                self.tls.sock.socket().set_nonblocking(false)?;
                match read_res {
                    Ok(0) => {
                        return Err(io::Error::new(
                            io::ErrorKind::UnexpectedEof,
                            "WS socket closed",
                        ));
                    }
                    Ok(n) => {
                        self.buf.extend_from_slice(&tmp[..n]);
                        continue;
                    }
                    Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                        let ready = wp.wait(&self.tls.sock, Some(rem))?;
                        if stop.load(Ordering::Acquire) {
                            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
                        }
                        if ready.woken {
                            return Ok(false);
                        }
                        if !ready.socket_readable && !ready.socket_hangup_or_err {
                            if Instant::now() >= deadline {
                                return Ok(false);
                            }
                            if ready.wake_closed {
                                return Ok(false);
                            }
                        }
                    }
                    Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                    Err(err) => return Err(err),
                }
            } else {
                self.tls.sock.socket().set_read_timeout(Some(rem))?;
                let mut tmp = [0u8; 16 * 1024];
                match self.tls.read(&mut tmp) {
                    Ok(0) => {
                        return Err(io::Error::new(
                            io::ErrorKind::UnexpectedEof,
                            "WS socket closed",
                        ));
                    }
                    Ok(n) => self.buf.extend_from_slice(&tmp[..n]),
                    Err(err)
                        if err.kind() == io::ErrorKind::WouldBlock
                            || err.kind() == io::ErrorKind::TimedOut =>
                    {
                        if Instant::now() >= deadline {
                            return Ok(false);
                        }
                    }
                    Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                    Err(err) => return Err(err),
                }
            }
        }
        Ok(true)
    }

    /// Borrow the underlying TCP socket file descriptor for multiplexed `poll(2)` reactors.
    pub fn socket_fd(&self) -> BorrowedFd<'_> {
        self.tls.sock.as_fd()
    }

    /// Toggle non-blocking mode on the underlying TCP socket for multiplexed reactors.
    pub fn set_nonblocking(&self, nonblocking: bool) -> io::Result<()> {
        self.tls.sock.socket().set_nonblocking(nonblocking)
    }

    /// Write a WebSocket text message cleanly even when the socket is configured non-blocking
    /// (temporarily uses blocking write with write timeout so partial TLS records never fail with
    /// `WouldBlock`, then restores non-blocking mode).
    pub fn send_text_nonblocking_safe(&mut self, text: &str) -> io::Result<()> {
        self.tls.sock.socket().set_nonblocking(false)?;
        let res = self.send_text(text);
        let restore = self.tls.sock.socket().set_nonblocking(true);
        res?;
        restore
    }

    /// Write a WebSocket ping cleanly when the socket is configured non-blocking.
    pub fn send_ping_nonblocking_safe(&mut self, payload: &[u8]) -> io::Result<()> {
        self.tls.sock.socket().set_nonblocking(false)?;
        let res = self.send_ping(payload);
        let restore = self.tls.sock.socket().set_nonblocking(true);
        res?;
        restore
    }

    /// Poll other sockets with zero timeout while this connection has
    /// deferred work. A partial WS frame alone is NOT a reason to busy-spin.
    pub fn wants_read_turn(&self) -> bool {
        self.read_again || self.pending_read_err.is_some()
    }

    /// Whether the most recent [`Self::read_turn`] parsed at least one valid RFC 6455 frame
    /// from the peer, including control frames (`Ping` / `Pong`) that do not emit a data message.
    pub fn received_peer_frame(&self) -> bool {
        self.saw_peer_frame
    }

    /// One nonblocking TLS plaintext read per reactor turn. Stamp at the
    /// return from Read, before copying, parsing, replying or enqueueing.
    /// A fragmented message belongs to the turn that completes it. This is
    /// a userspace observation, not a kernel or exchange timestamp.
    pub fn read_turn<T>(
        &mut self,
        out: &mut Vec<WsMessage>,
        clock: impl FnOnce() -> T,
    ) -> io::Result<T> {
        if let Some(err) = self.pending_read_err.take() {
            return Err(err);
        }
        let mut tmp = [0u8; 32 * 1024];
        let result = self.tls.read(&mut tmp);
        let stamp = clock();
        self.read_again = false;
        self.saw_peer_frame = false;
        let error = match result {
            Ok(0) => Some(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "WS socket closed",
            )),
            Ok(n) => {
                self.read_again = true;
                self.buf.extend_from_slice(&tmp[..n]);
                None
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => None,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {
                self.read_again = true;
                None
            }
            Err(e) => Some(e),
        };
        self.pop_all_buffered(out, error)?;
        Ok(stamp)
    }

    fn pop_all_buffered(
        &mut self,
        out: &mut Vec<WsMessage>,
        read_err: Option<io::Error>,
    ) -> io::Result<()> {
        let before = out.len();
        let mut offset: usize = 0;
        let pop_res = loop {
            match self.try_pop_buffered_message(&mut offset) {
                Ok(Some(msg)) => out.push(msg),
                Ok(None) => break Ok(()),
                Err(err) => break Err(err),
            }
        };
        if offset == self.buf.len() {
            self.buf.clear();
        } else if offset > 0 {
            self.buf.drain(..offset);
        }
        // A bad trailing frame must not erase earlier complete messages.
        let terminal = match pop_res {
            Ok(()) => read_err,
            Err(e) => Some(e),
        };
        if let Some(err) = terminal {
            if out.len() > before {
                self.pending_read_err = Some(err);
                return Ok(());
            }
            return Err(err);
        }
        Ok(())
    }

    fn try_pop_buffered_message(&mut self, offset: &mut usize) -> io::Result<Option<WsMessage>> {
        loop {
            let slice = &self.buf[*offset..];
            // classified(wire_fact): RFC 6455 §5.2 minimum WebSocket frame header is 2 bytes
            if slice.len() < 2 {
                return Ok(None);
            }
            let b0 = slice[0];
            let b1 = slice[1];
            let fin = (b0 & 0x80) != 0;
            let opcode = b0 & 0x0F;
            let masked = (b1 & 0x80) != 0;
            let len7 = b1 & 0x7F;

            // classified(wire_fact): RFC 6455 §5.5 control frame opcodes >= 0x8
            let is_control = opcode >= 0x8;
            // classified(wire_fact): RFC 6455 §5.5 control frames must have FIN=1 and len <= 125
            if is_control && (!fin || len7 > 125) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid WS control frame (fragmented or >125 bytes)",
                ));
            }

            let mut header_len: usize = 2;
            // classified(wire_fact): RFC 6455 §5.2 inline 7-bit payload length < 126
            let payload_len: usize = if len7 < 126 {
                usize::from(len7)
            } else if len7 == 126 {
                header_len += 2;
                if slice.len() < header_len {
                    return Ok(None);
                }
                usize::from(u16::from_be_bytes([slice[2], slice[3]]))
            } else {
                header_len += 8;
                if slice.len() < header_len {
                    return Ok(None);
                }
                let mut arr = [0u8; 8];
                arr.copy_from_slice(&slice[2..10]);
                usize::try_from(u64::from_be_bytes(arr)).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "WS frame exceeds usize")
                })?
            };
            if payload_len > MAX_WS_MESSAGE_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "WS frame exceeds MAX_WS_MESSAGE_BYTES",
                ));
            }
            let mask_offset = header_len;
            if masked {
                header_len += 4;
            }
            let total = header_len
                .checked_add(payload_len)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "WS length overflow"))?;
            if slice.len() < total {
                return Ok(None);
            }

            let mut payload = slice[header_len..total].to_vec();
            if masked {
                let mask = [
                    slice[mask_offset],
                    slice[mask_offset + 1],
                    slice[mask_offset + 2],
                    slice[mask_offset + 3],
                ];
                for (i, b) in payload.iter_mut().enumerate() {
                    *b ^= mask[i & 3];
                }
            }
            *offset += total;
            self.saw_peer_frame = true;

            match opcode {
                0x9 => {
                    self.tls.sock.socket().set_nonblocking(false)?;
                    let res = self.send_pong(&payload);
                    let restore = self.tls.sock.socket().set_nonblocking(true);
                    res?;
                    restore?;
                }
                0xA => {}
                0x8 => return Ok(Some(WsMessage::Close(payload))),
                0x1 | 0x2 => {
                    if self.msg_opcode.is_some() {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "new WS data frame received before fragmented message finished",
                        ));
                    }
                    if fin {
                        return Ok(Some(if opcode == 0x1 {
                            WsMessage::Text(payload)
                        } else {
                            WsMessage::Binary(payload)
                        }));
                    }
                    self.msg_opcode = Some(opcode);
                    self.assembled.clear();
                    self.assembled.extend_from_slice(&payload);
                }
                0x0 => {
                    if self.msg_opcode.is_none() {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "continuation frame without start",
                        ));
                    }
                    let new_len =
                        self.assembled
                            .len()
                            .checked_add(payload.len())
                            .ok_or_else(|| {
                                io::Error::new(
                                    io::ErrorKind::InvalidData,
                                    "WS message size overflow",
                                )
                            })?;
                    if new_len > MAX_WS_MESSAGE_BYTES {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "reassembled WS message exceeds MAX_WS_MESSAGE_BYTES",
                        ));
                    }
                    self.assembled.extend_from_slice(&payload);
                    if fin {
                        let op = self.msg_opcode.take().expect("checked is_some");
                        let msg = std::mem::take(&mut self.assembled);
                        return Ok(Some(if op == 0x1 {
                            WsMessage::Text(msg)
                        } else {
                            WsMessage::Binary(msg)
                        }));
                    }
                }
                other => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("unsupported WS opcode 0x{other:x}"),
                    ));
                }
            }
        }
    }

    /// Read the next complete WebSocket message before `deadline` (or until `wake` signals),
    /// returning `Ok(None)` on deadline or wakeup while preserving any partial frame/fragments.
    ///
    /// Auto-answers `Ping` frames without resetting `deadline`, so idle pings can never starve
    /// subscription readiness or liveness checks.
    pub fn read_message_until(
        &mut self,
        stop: &AtomicBool,
        deadline: Instant,
        wake: Option<&WakeablePoll>,
    ) -> io::Result<Option<WsMessage>> {
        loop {
            if !self.ensure_bytes_until(2, stop, deadline, wake)? {
                return Ok(None);
            }
            let b0 = self.buf[0];
            let b1 = self.buf[1];
            let fin = (b0 & 0x80) != 0;
            let opcode = b0 & 0x0F;
            let masked = (b1 & 0x80) != 0;
            let len7 = b1 & 0x7F;

            // classified(wire_fact): RFC 6455 §5.5 control frame opcodes >= 0x8
            let is_control = opcode >= 0x8;
            // classified(wire_fact): RFC 6455 §5.5 control frames must have FIN=1 and len <= 125
            if is_control && (!fin || len7 > 125) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid WS control frame (fragmented or >125 bytes)",
                ));
            }

            let mut header_len: usize = 2;
            // classified(wire_fact): RFC 6455 §5.2 inline 7-bit payload length < 126
            let payload_len: usize = if len7 < 126 {
                usize::from(len7)
            } else if len7 == 126 {
                header_len += 2;
                if !self.ensure_bytes_until(header_len, stop, deadline, wake)? {
                    return Ok(None);
                }
                usize::from(u16::from_be_bytes([self.buf[2], self.buf[3]]))
            } else {
                header_len += 8;
                if !self.ensure_bytes_until(header_len, stop, deadline, wake)? {
                    return Ok(None);
                }
                let mut arr = [0u8; 8];
                arr.copy_from_slice(&self.buf[2..10]);
                usize::try_from(u64::from_be_bytes(arr)).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "WS frame exceeds usize")
                })?
            };
            if payload_len > MAX_WS_MESSAGE_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "WS frame exceeds MAX_WS_MESSAGE_BYTES",
                ));
            }
            let mask_offset = header_len;
            if masked {
                header_len += 4;
            }
            let total = header_len
                .checked_add(payload_len)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "WS length overflow"))?;
            if !self.ensure_bytes_until(total, stop, deadline, wake)? {
                return Ok(None);
            }

            let mut payload = self.buf[header_len..total].to_vec();
            if masked {
                let mask = [
                    self.buf[mask_offset],
                    self.buf[mask_offset + 1],
                    self.buf[mask_offset + 2],
                    self.buf[mask_offset + 3],
                ];
                for (i, b) in payload.iter_mut().enumerate() {
                    *b ^= mask[i & 3];
                }
            }
            self.buf.drain(..total);

            match opcode {
                0x9 => {
                    self.send_pong(&payload)?;
                    // Check deadline/wake immediately after answering Ping so rapid pings can
                    // never starve the caller.
                    if let Some(wp) = wake {
                        if wp.take_wake() {
                            return Ok(None);
                        }
                    }
                    if Instant::now() >= deadline {
                        return Ok(None);
                    }
                }
                0xA => {
                    if Instant::now() >= deadline {
                        return Ok(None);
                    }
                }
                0x8 => return Ok(Some(WsMessage::Close(payload))),
                0x1 | 0x2 => {
                    if self.msg_opcode.is_some() {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "new WS data frame received before fragmented message finished",
                        ));
                    }
                    if fin {
                        return Ok(Some(if opcode == 0x1 {
                            WsMessage::Text(payload)
                        } else {
                            WsMessage::Binary(payload)
                        }));
                    }
                    self.msg_opcode = Some(opcode);
                    self.assembled.clear();
                    self.assembled.extend_from_slice(&payload);
                }
                0x0 => {
                    if self.msg_opcode.is_none() {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "continuation frame without start",
                        ));
                    }
                    let new_len =
                        self.assembled
                            .len()
                            .checked_add(payload.len())
                            .ok_or_else(|| {
                                io::Error::new(
                                    io::ErrorKind::InvalidData,
                                    "WS message size overflow",
                                )
                            })?;
                    if new_len > MAX_WS_MESSAGE_BYTES {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "reassembled WS message exceeds MAX_WS_MESSAGE_BYTES",
                        ));
                    }
                    self.assembled.extend_from_slice(&payload);
                    if fin {
                        let kind = self.msg_opcode.take().expect("checked is_some");
                        let msg = std::mem::take(&mut self.assembled);
                        return Ok(Some(if kind == 0x1 {
                            WsMessage::Text(msg)
                        } else {
                            WsMessage::Binary(msg)
                        }));
                    }
                }
                other => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("unknown WS opcode {other}"),
                    ))
                }
            }
        }
    }

    /// Read the next complete WebSocket message with a default 15-second deadline.
    pub fn read_message(&mut self, stop: &AtomicBool) -> io::Result<WsMessage> {
        // classified(measured_machine): default WS read timeout for idle liveness detection
        let deadline = Instant::now() + Duration::from_secs(15);
        match self.read_message_until(stop, deadline, None)? {
            Some(msg) => Ok(msg),
            None => Err(io::Error::new(io::ErrorKind::TimedOut, "WS read timed out")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// RFC 6455 §1.3 official test vector for `Sec-WebSocket-Accept`.
    #[test]
    fn sec_websocket_accept_matches_rfc6455_vector() {
        assert_eq!(
            expected_ws_accept("dGhlIHNhbXBsZSBub25jZQ=="),
            "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
        );
    }

    fn ws_server_frame(opcode: u8, payload: &[u8]) -> Vec<u8> {
        let mut f = Vec::with_capacity(2 + payload.len());
        f.push(0x80 | (opcode & 0x0f));
        assert!(payload.len() < 126);
        f.push(u8::try_from(payload.len()).expect("len < 126"));
        f.extend_from_slice(payload);
        f
    }

    // Real TCP + TLS, including HTTP upgrade spill, a fragmented frame
    // across reads, a coalesced burst larger than one turn, and EOF.
    #[test]
    fn bounded_turns_preserve_wire_order_and_defer_trailing_errors() {
        use rustls::{pki_types::PrivateKeyDer, ServerConfig, ServerConnection};
        use std::net::TcpListener;
        let cert = rcgen::generate_simple_self_signed(vec!["127.0.0.1".into()]).unwrap();
        let trust = TrustStore::from_der_roots(&[cert.cert.der().to_vec()]).unwrap();
        let cfg = ServerConfig::builder()
            .with_no_client_auth()
            .with_single_cert(
                vec![cert.cert.der().clone()],
                PrivateKeyDer::Pkcs8(cert.signing_key.serialize_der().into()),
            )
            .unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let server = std::thread::spawn(move || {
            let (sock, _) = listener.accept().unwrap();
            let mut tls = StreamOwned::new(ServerConnection::new(cfg.into()).unwrap(), sock);
            let mut request = Vec::new();
            while request.windows(4).next_back() != Some(&b"\r\n\r\n"[..]) {
                let mut byte = [0];
                tls.read_exact(&mut byte).unwrap();
                request.push(byte[0]);
            }
            let text = String::from_utf8(request).unwrap();
            let key = text
                .lines()
                .filter_map(|s| s.split_once(':'))
                .find_map(|(name, value)| {
                    name.eq_ignore_ascii_case("Sec-WebSocket-Key")
                        .then(|| value.trim())
                })
                .unwrap();
            let accept = expected_ws_accept(key);
            let mut bytes = format!("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {accept}\r\n\r\n").into_bytes();
            bytes.extend_from_slice(&[0x01, 2, b'a', b'b']);
            tls.write_all(&bytes).unwrap();
            tls.flush().unwrap();
            let mut burst = ws_server_frame(0, b"cd");
            for i in 0..20_000u32 {
                burst.extend_from_slice(&ws_server_frame(2, &i.to_be_bytes()));
            }
            tls.write_all(&burst).unwrap();
            tls.conn.send_close_notify();
            tls.flush().unwrap();
        });
        let limit = Duration::from_secs(10);
        let mut ws =
            WsConnection::connect("127.0.0.1", port, "/", &[], &trust, limit, Some(limit)).unwrap();
        ws.set_nonblocking(true).unwrap();
        assert!(ws.wants_read_turn());
        let mut all = Vec::new();
        let mut stamps = 0;
        let deadline = Instant::now() + limit;
        loop {
            assert!(Instant::now() < deadline);
            let before = all.len();
            match ws.read_turn(&mut all, || {
                stamps += 1;
                stamps
            }) {
                Ok(n) => {
                    assert_eq!(n, stamps);
                    assert!(all.len() - before <= 1 + 32 * 1024 / 6);
                    if all.len() > before {
                        assert!(ws.wants_read_turn());
                    }
                    if !ws.wants_read_turn() {
                        std::thread::yield_now();
                    }
                }
                Err(e) => {
                    assert_eq!(e.kind(), io::ErrorKind::UnexpectedEof);
                    break;
                }
            }
        }
        server.join().unwrap();
        assert_eq!(all.len(), 20_001);
        assert_eq!(all[0], WsMessage::Text(b"abcd".to_vec()));
        for (i, item) in (0..20_000u32).zip(&all[1..]) {
            assert_eq!(item, &WsMessage::Binary(i.to_be_bytes().to_vec()));
        }
        for kind in [io::ErrorKind::ConnectionReset, io::ErrorKind::InvalidData] {
            ws.buf = ws_server_frame(1, b"last");
            let error = if kind == io::ErrorKind::InvalidData {
                ws.buf.extend_from_slice(&[0x83, 0]);
                None
            } else {
                Some(io::Error::from(kind))
            };
            ws.pop_all_buffered(&mut all, error).unwrap();
            assert_eq!(all.pop(), Some(WsMessage::Text(b"last".to_vec())));
            assert!(ws.wants_read_turn());
            assert_eq!(ws.read_turn(&mut all, || ()).unwrap_err().kind(), kind);
        }
        // RFC 6455 Pong control frame (opcode 0xA) yields no data message in `all`, yet MUST
        // mark `received_peer_frame() == true` so quiet sockets are not killed as idle.
        ws.saw_peer_frame = false;
        ws.buf = ws_server_frame(0xA, b"alive");
        all.clear();
        ws.pop_all_buffered(&mut all, None).unwrap();
        assert!(all.is_empty());
        assert!(ws.received_peer_frame());
    }
}
