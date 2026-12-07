//! FTP (RFC 959) passive binary file transfer (used for CME Group product reference files).
//!
//! # Capture boundary and frame kinds
//!
//! Transport name: [`TRANSPORT`] (`"FTP (RFC 959)"`).
//! One control connection opens one stream, and each passive (`PASV`) data connection opens its
//! own stream on the same transport so both connections record their exact addresses, bytes, and
//! completion status.
//!
//! Frame kinds (`kind: u8`):
//! - `0` ([`KIND_ADDRESSES`], `Received`): [`crate::encoding::Endpoints`] local & peer addrs.
//! - `1` ([`KIND_CONTROL_LINE`], `Sent` / `Received`): one raw FTP control line (including CRLF);
//!   if a non-anonymous `PASS` credential is sent via [`crate::auth::RedactedCredential`], the
//!   tape records `PASS <redacted ...>\r\n` while the socket receives the real password.
//! - `2` ([`KIND_DATA_CHUNK`], `Received`): raw file bytes read from the data connection.
//! - `3` ([`KIND_DATA_END`], `Received`): [`TransferEnd`] recording how the transfer ended
//!   (`CompletedWith226(bytes)`, `EofWithoutPositiveCompletion { bytes, reply_code }`, or
//!   `Interrupted { bytes, reason }`).
//! - `4` ([`KIND_PARTIAL_OR_MALFORMED`], `Received`): [`crate::encoding::PartialUnit`] on
//!   truncated/malformed control replies or PASV responses.

use std::fmt;
use std::io::{self, Read as _, Write as _};
use std::net::{IpAddr, Ipv4Addr, SocketAddr, TcpStream};
use std::time::Duration;

use tape::encoding::{put_string, put_varint, Fault, In};
use tape::receipt::{Clock, Receipt, Shut, Stream};
use tape::record::{Frame, Seq, StreamId, Why};

use crate::auth::RedactedCredential;
use crate::encoding::{Endpoints, PartialUnit};
use crate::tls::connect_tcp_with_timeout;

pub const TRANSPORT: &str = "FTP (RFC 959)";

pub const KIND_ADDRESSES: u8 = 0;
pub const KIND_CONTROL_LINE: u8 = 1;
pub const KIND_DATA_CHUNK: u8 = 2;
pub const KIND_DATA_END: u8 = 3;
pub const KIND_PARTIAL_OR_MALFORMED: u8 = 4;

pub const DEFAULT_MAX_CONTROL_LINE_BYTES: usize = 8 * 1024;
const DATA_CHUNK_BYTES: usize = 64 * 1024;

/// How an FTP data transfer ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransferEnd {
    /// Data connection reached clean EOF AND control connection returned `226`/`250`.
    CompletedWith226 { total_bytes: u64, reply_code: u16 },
    /// Data connection reached EOF, but control reply was not `226`/`250`.
    EofWithoutPositiveCompletion { total_bytes: u64, reply_code: u16 },
    /// Data connection failed or exceeded byte cap before clean completion.
    Interrupted { total_bytes: u64, reason: String },
}

impl TransferEnd {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            TransferEnd::CompletedWith226 {
                total_bytes,
                reply_code,
            } => {
                out.push(0);
                put_varint(&mut out, *total_bytes);
                put_varint(&mut out, u64::from(*reply_code));
            }
            TransferEnd::EofWithoutPositiveCompletion {
                total_bytes,
                reply_code,
            } => {
                out.push(1);
                put_varint(&mut out, *total_bytes);
                put_varint(&mut out, u64::from(*reply_code));
            }
            TransferEnd::Interrupted {
                total_bytes,
                reason,
            } => {
                out.push(2);
                put_varint(&mut out, *total_bytes);
                put_string(&mut out, reason);
            }
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let val = match input.byte()? {
            0 => {
                let total_bytes = input.varint()?;
                let code = u16::try_from(input.varint()?).map_err(|_| Fault::Length)?;
                TransferEnd::CompletedWith226 {
                    total_bytes,
                    reply_code: code,
                }
            }
            1 => {
                let total_bytes = input.varint()?;
                let code = u16::try_from(input.varint()?).map_err(|_| Fault::Length)?;
                TransferEnd::EofWithoutPositiveCompletion {
                    total_bytes,
                    reply_code: code,
                }
            }
            2 => {
                let total_bytes = input.varint()?;
                let reason = input.string()?;
                TransferEnd::Interrupted {
                    total_bytes,
                    reason,
                }
            }
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(val)
    }
}

/// Password parameter for FTP `PASS`: either anonymous literal or a redacted credential.
#[derive(Debug, Clone)]
pub enum FtpPassword {
    Anonymous(String),
    Secret(RedactedCredential),
}

/// Result of retrieving one file via passive binary `RETR`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetrievedFile {
    pub control_stream_id: StreamId,
    pub data_stream_id: StreamId,
    pub retr_sent_seq: Seq,
    pub transfer_end_seq: Seq,
    pub bytes: Vec<u8>,
    pub end: TransferEnd,
}

/// Result of listing one remote directory via passive `NLST`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirectoryListing {
    pub control_stream_id: StreamId,
    pub data_stream_id: StreamId,
    pub list_sent_seq: Seq,
    pub transfer_end_seq: Seq,
    pub entries: Vec<String>,
    pub raw_bytes: Vec<u8>,
    pub end: TransferEnd,
}

#[derive(Debug)]
pub enum Error {
    Tape(Shut),
    Connect(String),
    Io(io::Error),
    Protocol(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Tape(shut) => write!(f, "tape shut: {shut}"),
            Error::Connect(msg) => write!(f, "ftp connect failed: {msg}"),
            Error::Io(err) => write!(f, "ftp io error: {err}"),
            Error::Protocol(msg) => write!(f, "ftp protocol fault: {msg}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<Shut> for Error {
    fn from(value: Shut) -> Self {
        Error::Tape(value)
    }
}

/// An open FTP (RFC 959) control session bound to its [`tape::receipt::Stream`].
pub struct Session {
    receipt: Receipt,
    origin: String,
    channel: String,
    sock: TcpStream,
    stream: Option<Stream>,
    clock: Clock,
    buf: Vec<u8>,
    pos: usize,
    peer_ip: IpAddr,
    io_timeout: Option<Duration>,
    max_control_line_bytes: usize,
    last_sent_seq: Option<Seq>,
}

impl Session {
    /// Connect to an FTP server, read the initial `220` greeting, log in (`USER` / `PASS`), and
    /// switch to binary image mode (`TYPE I`).
    #[allow(clippy::too_many_arguments)]
    pub fn connect_and_login(
        receipt: &Receipt,
        origin: &str,
        channel: &str,
        endpoint_label: &str,
        connect_addr: &str,
        username: &str,
        password: &FtpPassword,
        connect_timeout: Duration,
        io_timeout: Option<Duration>,
        clock: Clock,
    ) -> Result<Self, Error> {
        let stream = receipt.open(origin, channel, TRANSPORT, endpoint_label, clock())?;
        let sock = match connect_tcp_with_timeout(connect_addr, connect_timeout) {
            Ok(sock) => sock,
            Err(err) => {
                let msg = format!("ftp tcp connect {connect_addr}: {err}");
                let _ = stream.end(Why::Failed(msg.clone()), clock());
                return Err(Error::Connect(msg));
            }
        };
        if let Some(dur) = io_timeout {
            let _ = sock.set_read_timeout(Some(dur));
            let _ = sock.set_write_timeout(Some(dur));
        }
        let (endpoints, peer_ip) = match (sock.local_addr(), sock.peer_addr()) {
            (Ok(local), Ok(peer)) => (Endpoints::from_addrs(local, peer), peer.ip()),
            (Err(err), _) | (_, Err(err)) => {
                let msg = format!("ftp sock addr: {err}");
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

        let mut sess = Self {
            receipt: receipt.clone(),
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            sock,
            stream: Some(stream),
            clock,
            buf: Vec::with_capacity(4096),
            pos: 0,
            peer_ip,
            io_timeout,
            max_control_line_bytes: DEFAULT_MAX_CONTROL_LINE_BYTES,
            last_sent_seq: None,
        };

        let greeting = sess.read_reply()?;
        if greeting.code != 220 {
            let msg = format!("unexpected ftp greeting code {}", greeting.code);
            sess.finish_stream(Why::Failed(msg.clone()))?;
            return Err(Error::Protocol(msg));
        }

        let user_reply = sess.command_plain(&format!("USER {username}"))?;
        if user_reply.code == 331 {
            let (wire_line, tape_line) = match password {
                FtpPassword::Anonymous(pw) => {
                    let line = format!("PASS {pw}\r\n");
                    (line.clone(), line)
                }
                FtpPassword::Secret(cred) => (
                    format!("PASS {}\r\n", cred.wire_value()),
                    format!("PASS {}\r\n", cred.authorized_marker()),
                ),
            };
            let pass_reply = sess.command_raw(&wire_line, &tape_line)?;
            if pass_reply.code != 230 {
                let msg = format!("ftp PASS rejected with code {}", pass_reply.code);
                sess.finish_stream(Why::Failed(msg.clone()))?;
                return Err(Error::Protocol(msg));
            }
        } else if user_reply.code != 230 {
            let msg = format!("ftp USER rejected with code {}", user_reply.code);
            sess.finish_stream(Why::Failed(msg.clone()))?;
            return Err(Error::Protocol(msg));
        }

        let type_reply = sess.command_plain("TYPE I")?;
        if type_reply.code != 200 {
            let msg = format!("ftp TYPE I rejected with code {}", type_reply.code);
            sess.finish_stream(Why::Failed(msg.clone()))?;
            return Err(Error::Protocol(msg));
        }

        Ok(sess)
    }

    /// Override the maximum FTP control reply line length on this session.
    pub fn set_max_control_line_bytes(&mut self, max_bytes: usize) {
        self.max_control_line_bytes = max_bytes;
    }

    /// Retrieve one binary file via `PASV` + `RETR <path>`.
    ///
    /// Opens a dedicated data stream on `receipt` for the passive TCP connection, records its
    /// endpoints, every received chunk, and the explicit [`TransferEnd`], before returning.
    pub fn retrieve_binary(
        &mut self,
        remote_path: &str,
        data_connect_timeout: Duration,
        max_file_bytes: usize,
    ) -> Result<RetrievedFile, Error> {
        self.passive_transfer(
            &format!("RETR {remote_path}"),
            remote_path,
            data_connect_timeout,
            max_file_bytes,
        )
    }

    /// List entries in `remote_dir` via `PASV` + `NLST <remote_dir>` (or bare `NLST` when empty),
    /// recording both control and passive data streams onto `receipt` under the same framing and
    /// completion rules as [`Session::retrieve_binary`].
    pub fn list_directory(
        &mut self,
        remote_dir: &str,
        data_connect_timeout: Duration,
        max_listing_bytes: usize,
    ) -> Result<DirectoryListing, Error> {
        let cmd = if remote_dir.trim().is_empty() {
            "NLST".to_owned()
        } else {
            format!("NLST {}", remote_dir.trim())
        };
        let label = if remote_dir.trim().is_empty() {
            "/"
        } else {
            remote_dir.trim()
        };
        let transfer =
            self.passive_transfer(&cmd, label, data_connect_timeout, max_listing_bytes)?;
        let text = std::str::from_utf8(&transfer.bytes)
            .map_err(|_| Error::Protocol("ftp NLST listing is not valid UTF-8".to_owned()))?;
        let entries = text
            .lines()
            .map(|line| {
                let trimmed = match line.strip_suffix('\r') {
                    Some(s) => s,
                    None => line,
                };
                trimmed.trim()
            })
            .filter(|line| !line.is_empty())
            .map(str::to_owned)
            .collect();
        Ok(DirectoryListing {
            control_stream_id: transfer.control_stream_id,
            data_stream_id: transfer.data_stream_id,
            list_sent_seq: transfer.retr_sent_seq,
            transfer_end_seq: transfer.transfer_end_seq,
            entries,
            raw_bytes: transfer.bytes,
            end: transfer.end,
        })
    }

    /// Execute any passive data-channel FTP command (`RETR`, `NLST`, `LIST`, `MLSD`, or
    /// origin-specific passive transfers), recording both control and passive data streams on
    /// `receipt`.
    pub fn passive_transfer(
        &mut self,
        command: &str,
        endpoint_target: &str,
        data_connect_timeout: Duration,
        max_file_bytes: usize,
    ) -> Result<RetrievedFile, Error> {
        let pasv = self.command_plain("PASV")?;
        if pasv.code != 227 {
            let msg = format!("ftp PASV failed with code {}", pasv.code);
            return Err(Error::Protocol(msg));
        }
        let data_addr = match parse_pasv_addr(&pasv.last_line, self.peer_ip) {
            Ok(addr) => addr,
            Err(reason) => {
                self.record_partial(&reason, pasv.last_line.into_bytes())?;
                return Err(Error::Protocol(reason));
            }
        };

        let data_endpoint = format!("ftp-data://{data_addr}/{endpoint_target}");
        let data_stream = self.receipt.open(
            &self.origin,
            &self.channel,
            TRANSPORT,
            &data_endpoint,
            (self.clock)(),
        )?;
        let mut data_sock = match TcpStream::connect_timeout(&data_addr, data_connect_timeout) {
            Ok(s) => s,
            Err(err) => {
                let msg = format!("ftp data connect {data_addr}: {err}");
                let _ = data_stream.end(Why::Failed(msg.clone()), (self.clock)());
                return Err(Error::Connect(msg));
            }
        };
        if let Some(dur) = self.io_timeout {
            let _ = data_sock.set_read_timeout(Some(dur));
        }
        let data_endpoints = match (data_sock.local_addr(), data_sock.peer_addr()) {
            (Ok(local), Ok(peer)) => Endpoints::from_addrs(local, peer),
            (Err(err), _) | (_, Err(err)) => {
                let msg = format!("ftp data addr: {err}");
                let _ = data_stream.end(Why::Failed(msg.clone()), (self.clock)());
                return Err(Error::Connect(msg));
            }
        };
        data_stream.received(
            Frame {
                kind: KIND_ADDRESSES,
                bytes: data_endpoints.encode(),
            },
            (self.clock)(),
        )?;

        let retr_reply = self.command_plain(command)?;
        let retr_sent_seq = match self.last_sent_seq {
            Some(s) => s,
            None => data_stream.name().0,
        };
        if retr_reply.code != 150 && retr_reply.code != 125 {
            let msg = format!("ftp {command} rejected with code {}", retr_reply.code);
            let end = TransferEnd::Interrupted {
                total_bytes: 0,
                reason: msg.clone(),
            };
            let _ = data_stream.received(
                Frame {
                    kind: KIND_DATA_END,
                    bytes: end.encode(),
                },
                (self.clock)(),
            );
            let _ = data_stream.end(Why::Failed(msg.clone()), (self.clock)());
            return Err(Error::Protocol(msg));
        }

        let mut file_bytes = Vec::new();
        let mut tmp = [0u8; DATA_CHUNK_BYTES];
        let mut read_fault: Option<String> = None;
        loop {
            match data_sock.read(&mut tmp) {
                Ok(0) => break,
                Ok(n) => {
                    if file_bytes
                        .len()
                        .checked_add(n)
                        .is_none_or(|tot| tot > max_file_bytes)
                    {
                        read_fault =
                            Some(format!("ftp file exceeded max_file_bytes {max_file_bytes}"));
                        break;
                    }
                    let chunk = tmp[..n].to_vec();
                    let at = (self.clock)();
                    data_stream.received(
                        Frame {
                            kind: KIND_DATA_CHUNK,
                            bytes: chunk.clone(),
                        },
                        at,
                    )?;
                    file_bytes.extend_from_slice(&chunk);
                }
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Err(err) => {
                    read_fault = Some(format!("ftp data read: {err}"));
                    break;
                }
            }
        }
        drop(data_sock);

        let total_bytes = u64::try_from(file_bytes.len()).expect("usize fits u64");
        if let Some(reason) = read_fault {
            let end = TransferEnd::Interrupted {
                total_bytes,
                reason: reason.clone(),
            };
            data_stream.received(
                Frame {
                    kind: KIND_DATA_END,
                    bytes: end.encode(),
                },
                (self.clock)(),
            )?;
            data_stream.end(Why::Failed(reason.clone()), (self.clock)())?;
            return Err(Error::Protocol(reason));
        }

        // Wait for the control connection's completion reply (226 / 250).
        let final_reply = self.read_reply()?;
        let end = if final_reply.code == 226 || final_reply.code == 250 {
            TransferEnd::CompletedWith226 {
                total_bytes,
                reply_code: final_reply.code,
            }
        } else {
            TransferEnd::EofWithoutPositiveCompletion {
                total_bytes,
                reply_code: final_reply.code,
            }
        };
        let control_stream_id = match self.stream.as_ref() {
            Some(s) => s.name(),
            None => data_stream.name(),
        };
        let data_stream_id = data_stream.name();
        let transfer_end_seq = data_stream.received(
            Frame {
                kind: KIND_DATA_END,
                bytes: end.encode(),
            },
            (self.clock)(),
        )?;
        data_stream.end(Why::Origin, (self.clock)())?;

        Ok(RetrievedFile {
            control_stream_id,
            data_stream_id,
            retr_sent_seq,
            transfer_end_seq,
            bytes: file_bytes,
            end,
        })
    }

    /// Send `QUIT` and close the control stream by desk rule.
    pub fn quit(mut self) -> Result<(), Shut> {
        let _ = self.command_plain("QUIT");
        self.finish_stream(Why::Desk)
    }

    fn command_plain(&mut self, cmd: &str) -> Result<FtpReply, Error> {
        let line = format!("{cmd}\r\n");
        self.command_raw(&line, &line)
    }

    fn command_raw(&mut self, wire_line: &str, tape_line: &str) -> Result<FtpReply, Error> {
        if let Err(err) = self
            .sock
            .write_all(wire_line.as_bytes())
            .and_then(|()| self.sock.flush())
        {
            let msg = format!("ftp control write: {err}");
            self.finish_stream(Why::Failed(msg))?;
            return Err(Error::Io(err));
        }
        self.record_sent(
            KIND_CONTROL_LINE,
            tape_line.as_bytes().to_vec(),
            (self.clock)(),
        )?;
        self.read_reply()
    }

    fn read_reply(&mut self) -> Result<FtpReply, Error> {
        let first = self.read_control_line()?;
        let Some((code, sep)) = parse_reply_prefix(&first) else {
            let reason = format!(
                "malformed ftp reply line: {:?}",
                String::from_utf8_lossy(&first)
            );
            self.record_partial(&reason, first)?;
            return Err(Error::Protocol(reason));
        };
        if sep == b' ' {
            return Ok(FtpReply {
                code,
                last_line: String::from_utf8_lossy(&first).into_owned(),
            });
        }
        // Multiline reply (`NNN-...`): read until `NNN ...` with matching code.
        loop {
            let line = self.read_control_line()?;
            if let Some((c2, s2)) = parse_reply_prefix(&line) {
                if c2 == code && s2 == b' ' {
                    return Ok(FtpReply {
                        code,
                        last_line: String::from_utf8_lossy(&line).into_owned(),
                    });
                }
            }
        }
    }

    fn read_control_line(&mut self) -> Result<Vec<u8>, Error> {
        loop {
            let avail = &self.buf[self.pos..];
            if let Some(lf) = avail.iter().position(|b| *b == b'\n') {
                let raw_line = avail[..=lf].to_vec();
                self.consume(lf + 1);
                self.record_received(KIND_CONTROL_LINE, raw_line.clone(), (self.clock)())?;
                return Ok(raw_line);
            }
            if avail.len() > self.max_control_line_bytes {
                let obs = avail.to_vec();
                self.consume(obs.len());
                let reason = format!(
                    "ftp control line exceeded {} bytes",
                    self.max_control_line_bytes
                );
                self.record_partial(&reason, obs)?;
                return Err(Error::Protocol(reason));
            }
            let mut tmp = [0u8; 4096];
            match self.sock.read(&mut tmp) {
                Ok(0) => {
                    let obs = self.buf[self.pos..].to_vec();
                    self.consume(obs.len());
                    let reason = "ftp control eof before line end".to_owned();
                    self.record_partial(&reason, obs)?;
                    self.finish_stream(Why::Failed(reason.clone()))?;
                    return Err(Error::Protocol(reason));
                }
                Ok(n) => self.buf.extend_from_slice(&tmp[..n]),
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Err(err) => {
                    let obs = self.buf[self.pos..].to_vec();
                    self.consume(obs.len());
                    let reason = format!("ftp control read io: {err}");
                    if !obs.is_empty() {
                        self.record_partial(&reason, obs)?;
                    }
                    self.finish_stream(Why::Failed(reason))?;
                    return Err(Error::Io(err));
                }
            }
        }
    }

    fn consume(&mut self, n: usize) {
        self.pos += n;
        if self.pos == self.buf.len() {
            self.buf.clear();
            self.pos = 0;
        }
    }

    fn record_sent(
        &mut self,
        kind: u8,
        bytes: Vec<u8>,
        at: tape::record::Stamp,
    ) -> Result<(), Shut> {
        if let Some(stream) = &self.stream {
            let seq = stream.sent(Frame { kind, bytes }, at)?;
            self.last_sent_seq = Some(seq);
        }
        Ok(())
    }

    fn record_received(
        &self,
        kind: u8,
        bytes: Vec<u8>,
        at: tape::record::Stamp,
    ) -> Result<(), Shut> {
        if let Some(stream) = &self.stream {
            stream.received(Frame { kind, bytes }, at)?;
        }
        Ok(())
    }

    fn record_partial(&self, reason: &str, observed: Vec<u8>) -> Result<(), Shut> {
        let partial = PartialUnit {
            reason: reason.to_owned(),
            observed,
        };
        self.record_received(KIND_PARTIAL_OR_MALFORMED, partial.encode(), (self.clock)())
    }

    fn finish_stream(&mut self, why: Why) -> Result<(), Shut> {
        if let Some(stream) = self.stream.take() {
            stream.end(why, (self.clock)())?;
        }
        Ok(())
    }
}

struct FtpReply {
    code: u16,
    last_line: String,
}

fn parse_reply_prefix(line: &[u8]) -> Option<(u16, u8)> {
    if line.len() < 4 {
        return None;
    }
    if !(line[0].is_ascii_digit() && line[1].is_ascii_digit() && line[2].is_ascii_digit()) {
        return None;
    }
    if line[3] != b' ' && line[3] != b'-' {
        return None;
    }
    let d0 = u16::from(line[0] - b'0');
    let d1 = u16::from(line[1] - b'0');
    let d2 = u16::from(line[2] - b'0');
    Some((d0 * 100 + d1 * 10 + d2, line[3]))
}

/// Parse RFC 959 `227 Entering Passive Mode (h1,h2,h3,h4,p1,p2)`.
/// If the advertised IP is `0.0.0.0`, fall back to the control socket's peer IP.
fn parse_pasv_addr(line: &str, peer_ip: IpAddr) -> Result<SocketAddr, String> {
    let Some(open) = line.find('(') else {
        return Err(format!("missing '(' in PASV reply: {line:?}"));
    };
    let Some(close_rel) = line[open + 1..].find(')') else {
        return Err(format!("missing ')' in PASV reply: {line:?}"));
    };
    let tuple = &line[open + 1..open + 1 + close_rel];
    let nums: Result<Vec<u8>, _> = tuple.split(',').map(|s| s.trim().parse::<u8>()).collect();
    let nums = nums.map_err(|_| format!("invalid PASV tuple: {tuple:?}"))?;
    if nums.len() != 6 {
        return Err(format!("expected 6 PASV octets, got {}", nums.len()));
    }
    let port = (u16::from(nums[4]) << 8) | u16::from(nums[5]);
    let ip = if nums[0] == 0 && nums[1] == 0 && nums[2] == 0 && nums[3] == 0 {
        peer_ip
    } else {
        IpAddr::V4(Ipv4Addr::new(nums[0], nums[1], nums[2], nums[3]))
    };
    Ok(SocketAddr::new(ip, port))
}
