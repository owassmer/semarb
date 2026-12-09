//! Stop-interruptible RFC 6455 WebSocket client over `rustls`.

use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use base64::Engine as _;
use rustls::{ClientConnection, StreamOwned};

use crate::sign::Header;
use crate::tls::{connect_tls, ShutdownHandle, TrustStore};

/// One received WebSocket message (after reassembling fragmented frames).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WsMessage {
    Text(Vec<u8>),
    Binary(Vec<u8>),
    Close(Vec<u8>),
}

/// RFC 6455 WebSocket connection over TLS with immediate stop interruption.
pub struct WsConnection {
    tls: StreamOwned<ClientConnection, TcpStream>,
    buf: Vec<u8>,
}

impl WsConnection {
    pub fn connect(
        host: &str,
        port: u16,
        path: &str,
        headers: &[Header],
        trust: &TrustStore,
        connect_timeout: Duration,
        read_timeout: Option<Duration>,
    ) -> io::Result<Self> {
        let addr = format!("{host}:{port}");
        let mut tls = connect_tls(&addr, host, trust, connect_timeout, read_timeout)?;

        let mut nonce = [0u8; 16];
        getrandom::fill(&mut nonce).map_err(|err| io::Error::other(format!("ws nonce: {err}")))?;
        let ws_key = base64::engine::general_purpose::STANDARD.encode(nonce);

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
                return Err(io::Error::other(format!(
                    "WS upgrade refused with HTTP {:?}",
                    parsed.code
                )))
            }
            _ => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "malformed WS upgrade response",
                ))
            }
        }
        buf.drain(..head_end);
        Ok(Self { tls, buf })
    }

    pub fn shutdown_handle(&self) -> io::Result<ShutdownHandle> {
        ShutdownHandle::of(&self.tls.sock)
    }

    pub fn send_text(&mut self, text: &str) -> io::Result<()> {
        self.write_masked_frame(0x1, text.as_bytes())
    }

    pub fn send_binary(&mut self, data: &[u8]) -> io::Result<()> {
        self.write_masked_frame(0x2, data)
    }

    pub fn send_pong(&mut self, payload: &[u8]) -> io::Result<()> {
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
        self.tls.write_all(&frame)?;
        self.tls.flush()
    }

    fn ensure_bytes(&mut self, need: usize, stop: &AtomicBool) -> io::Result<()> {
        while self.buf.len() < need {
            if stop.load(Ordering::Relaxed) {
                return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
            }
            let mut tmp = [0u8; 16 * 1024];
            let n = self.tls.read(&mut tmp)?;
            if n == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "WS socket closed",
                ));
            }
            self.buf.extend_from_slice(&tmp[..n]);
        }
        Ok(())
    }

    /// Read the next complete WebSocket message (auto-answering Pings and skipping Pongs).
    pub fn read_message(&mut self, stop: &AtomicBool) -> io::Result<WsMessage> {
        let mut msg_opcode: Option<u8> = None;
        let mut assembled = Vec::new();
        loop {
            self.ensure_bytes(2, stop)?;
            let b0 = self.buf[0];
            let b1 = self.buf[1];
            let fin = (b0 & 0x80) != 0;
            let opcode = b0 & 0x0F;
            let masked = (b1 & 0x80) != 0;
            let len7 = b1 & 0x7F;
            let mut header_len: usize = 2;
            let payload_len: usize = if len7 < 126 {
                usize::from(len7)
            } else if len7 == 126 {
                header_len += 2;
                self.ensure_bytes(header_len, stop)?;
                usize::from(u16::from_be_bytes([self.buf[2], self.buf[3]]))
            } else {
                header_len += 8;
                self.ensure_bytes(header_len, stop)?;
                let mut arr = [0u8; 8];
                arr.copy_from_slice(&self.buf[2..10]);
                usize::try_from(u64::from_be_bytes(arr)).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "WS frame exceeds usize")
                })?
            };
            let mask_offset = header_len;
            if masked {
                header_len += 4;
            }
            let total = header_len
                .checked_add(payload_len)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "WS length overflow"))?;
            self.ensure_bytes(total, stop)?;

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
                    let _ = self.send_pong(&payload);
                }
                0xA => {}
                0x8 => return Ok(WsMessage::Close(payload)),
                0x1 | 0x2 => {
                    if fin {
                        return Ok(if opcode == 0x1 {
                            WsMessage::Text(payload)
                        } else {
                            WsMessage::Binary(payload)
                        });
                    }
                    msg_opcode = Some(opcode);
                    assembled.extend_from_slice(&payload);
                }
                0x0 => {
                    assembled.extend_from_slice(&payload);
                    if fin {
                        let kind = msg_opcode.ok_or_else(|| {
                            io::Error::new(
                                io::ErrorKind::InvalidData,
                                "continuation frame without start",
                            )
                        })?;
                        return Ok(if kind == 0x1 {
                            WsMessage::Text(assembled)
                        } else {
                            WsMessage::Binary(assembled)
                        });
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
}
