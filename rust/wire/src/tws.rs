//! IBKR TWS API length-prefixed TCP client (`v228..228 +PACEAPI`, protobuf/text framing).
//!
//! Keeps an internal receive buffer (`rx_buf`) on `TwsConnection` so `TimedOut`/`WouldBlock`
//! never discards partial TCP reads or desynchronizes framing.

use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use crate::tls::{connect_tcp_interruptible, ShutdownHandle};
use crate::write::WriteProbe;

const MAX_TWS_FRAME_BYTES: usize = 16 * 1024 * 1024;

/// Handshake result returned by IBKR Gateway / TWS.
#[derive(Debug, Clone)]
pub struct TwsHandshake {
    pub server_version: u32,
    pub server_time: String,
}

/// Active IBKR TWS TCP session with stateful framing and immediate stop interruption.
pub struct TwsConnection {
    tcp: TcpStream,
    rx_buf: Vec<u8>,
    pub handshake: TwsHandshake,
}

impl std::os::fd::AsFd for TwsConnection {
    fn as_fd(&self) -> std::os::fd::BorrowedFd<'_> {
        self.tcp.as_fd()
    }
}
impl TwsConnection {
    /// After StartApi, the custody reactor owns every read and write.
    pub fn nonblocking(&self) -> io::Result<()> {
        self.tcp.set_nonblocking(true)
    }

    /// Connect to IBKR Gateway, register the socket via `on_socket` before handshake I/O,
    /// perform the `API\0` version handshake, and send `StartApi` (msg 271).
    #[allow(clippy::too_many_arguments)]
    pub fn connect_interruptible<F>(
        addr: &str,
        versions: &str,
        min_server_version: u32,
        client_id: u32,
        connect_timeout: Duration,
        read_timeout: Option<Duration>,
        stop: &AtomicBool,
        on_socket: F,
    ) -> io::Result<Self>
    where
        F: FnOnce(&TcpStream) -> io::Result<()>,
    {
        let mut tcp = connect_tcp_interruptible(addr, connect_timeout, stop)?;
        on_socket(&tcp)?;
        if stop.load(Ordering::Acquire) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        tcp.set_read_timeout(Some(connect_timeout))?;
        tcp.set_write_timeout(Some(connect_timeout))?;

        // Client opening: "API\0" + 4-byte BE length + versions string
        let vbytes = versions.as_bytes();
        let vlen = u32::try_from(vbytes.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "versions too long"))?;
        let mut open = Vec::with_capacity(8 + vbytes.len());
        open.extend_from_slice(b"API\0");
        open.extend_from_slice(&vlen.to_be_bytes());
        open.extend_from_slice(vbytes);
        tcp.write_all(&open)?;
        tcp.flush()?;

        let mut rx_buf = Vec::with_capacity(16 * 1024);
        let reply = read_framed_buffered(&mut tcp, &mut rx_buf, stop)?;
        let mut fields = reply.split(|&b| b == 0);
        let ver_bytes = fields
            .next()
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "empty TWS handshake"))?;
        let time_bytes = match fields.next() {
            Some(b) => b,
            None => b"",
        };
        let ver_str = std::str::from_utf8(ver_bytes)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "non-utf8 TWS version"))?;
        let server_version: u32 = ver_str.parse().map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("bad TWS server version {ver_str:?}"),
            )
        })?;
        if server_version < min_server_version {
            return Err(io::Error::other(format!(
                "TWS server version {server_version} below required {min_server_version}"
            )));
        }
        let server_time = String::from_utf8(time_bytes.to_vec())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "non-utf8 TWS server time"))?;

        // Send StartApi: in v201+ protobuf framing, msg_id = 71 + 200 = 271 (0x0000010f) + protobuf
        // StartApiRequest { client_id = 1: varint }.
        let mut start_api = Vec::with_capacity(16);
        start_api.extend_from_slice(&271u32.to_be_bytes());
        start_api.push(0x08); // field 1, varint
        encode_varint(u64::from(client_id), &mut start_api);
        write_framed(&mut tcp, &start_api, None)?;

        tcp.set_read_timeout(read_timeout)?;
        Ok(Self {
            tcp,
            rx_buf,
            handshake: TwsHandshake {
                server_version,
                server_time,
            },
        })
    }

    pub fn connect(
        addr: &str,
        versions: &str,
        min_server_version: u32,
        client_id: u32,
        connect_timeout: Duration,
        read_timeout: Option<Duration>,
    ) -> io::Result<Self> {
        let never = AtomicBool::new(false);
        Self::connect_interruptible(
            addr,
            versions,
            min_server_version,
            client_id,
            connect_timeout,
            read_timeout,
            &never,
            |_| Ok(()),
        )
    }

    pub fn shutdown_handle(&self) -> io::Result<ShutdownHandle> {
        ShutdownHandle::of(&self.tcp)
    }

    pub fn send_frame(&mut self, payload: &[u8]) -> io::Result<()> {
        write_framed(&mut self.tcp, payload, None)
    }

    /// Length-prefix encoding precedes both the deadline check and the write clock.
    pub fn send_frame_tracked(
        &mut self,
        payload: &[u8],
        stop: &AtomicBool,
        probe: &mut WriteProbe,
    ) -> io::Result<()> {
        write_framed(&mut self.tcp, payload, Some((probe, stop)))
    }

    /// Read one complete length-prefixed TWS frame, preserving partial bytes in `self.rx_buf`
    /// across `TimedOut`/`WouldBlock` so framing can never desynchronize.
    pub fn read_frame(&mut self, stop: &AtomicBool) -> io::Result<Vec<u8>> {
        read_framed_buffered(&mut self.tcp, &mut self.rx_buf, stop)
    }
}

fn write_framed(
    tcp: &mut TcpStream,
    payload: &[u8],
    timed: Option<(&mut WriteProbe, &AtomicBool)>,
) -> io::Result<()> {
    let len = u32::try_from(payload.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "TWS frame exceeds u32"))?;
    let mut out = Vec::with_capacity(4 + payload.len());
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(payload);
    if let Some((probe, stop)) = timed {
        return probe.send(tcp, &out, stop);
    }
    tcp.write_all(&out)?;
    tcp.flush()
}

fn fill_to(
    tcp: &mut TcpStream,
    buf: &mut Vec<u8>,
    need: usize,
    stop: &AtomicBool,
) -> io::Result<()> {
    while buf.len() < need {
        if stop.load(Ordering::Acquire) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        let mut tmp = [0u8; 16 * 1024];
        match tcp.read(&mut tmp) {
            Ok(0) => {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "TWS socket closed",
                ));
            }
            Ok(n) => buf.extend_from_slice(&tmp[..n]),
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(err),
        }
    }
    Ok(())
}

fn read_framed_buffered(
    tcp: &mut TcpStream,
    buf: &mut Vec<u8>,
    stop: &AtomicBool,
) -> io::Result<Vec<u8>> {
    fill_to(tcp, buf, 4, stop)?;
    let len = usize::try_from(u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]))
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "TWS frame length overflow"))?;
    if len > MAX_TWS_FRAME_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "TWS frame exceeds 16 MiB",
        ));
    }
    let total = 4usize
        .checked_add(len)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "TWS frame length overflow"))?;
    fill_to(tcp, buf, total, stop)?;
    let payload = buf[4..total].to_vec();
    buf.drain(..total);
    Ok(payload)
}

fn encode_varint(mut val: u64, out: &mut Vec<u8>) {
    loop {
        let low = u8::try_from(val & 0x7F).expect("masked 7 bits fit u8");
        val >>= 7;
        if val == 0 {
            out.push(low);
            break;
        }
        out.push(low | 0x80);
    }
}
