//! IBKR TWS API length-prefixed TCP client (`v228..228 +PACEAPI`, protobuf/text framing).
//!
//! Keeps an internal receive buffer (`rx_buf`) on `TwsConnection` so `TimedOut`/`WouldBlock`
//! never discards partial TCP reads or desynchronizes framing.

use std::io::{self, Read, Write};
use std::os::fd::{AsFd, BorrowedFd};
use std::os::unix::net::UnixStream;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use crate::tcp::Stamped;
use crate::tls::{connect_tcp_interruptible, ShutdownHandle};
use crate::write::WriteProbe;

// classified(measured_machine): bounded TWS protobuf frame cap preventing untrusted OOM
const MAX_TWS_FRAME_BYTES: usize = 16 * 1024 * 1024;

/// Handshake result returned by IBKR Gateway / TWS.
#[derive(Debug, Clone)]
pub struct TwsHandshake {
    pub server_version: u32,
    pub server_time: String,
}

// A remote Gateway terminates its encrypted link in a private Unix socket.
// Plain TCP is for a Gateway on the same host. Both use the same framing,
// deadline, write probe, and interruptible shutdown.
enum Channel {
    Local(Stamped),
    Forwarded(UnixStream),
}
impl AsFd for Channel {
    fn as_fd(&self) -> BorrowedFd<'_> {
        match self {
            Self::Local(s) => s.as_fd(),
            Self::Forwarded(s) => s.as_fd(),
        }
    }
}
impl Channel {
    fn set_nonblocking(&self, yes: bool) -> io::Result<()> {
        match self {
            Self::Local(s) => s.socket().set_nonblocking(yes),
            Self::Forwarded(s) => s.set_nonblocking(yes),
        }
    }
    fn set_read_timeout(&self, t: Option<Duration>) -> io::Result<()> {
        match self {
            Self::Local(s) => s.socket().set_read_timeout(t),
            Self::Forwarded(s) => s.set_read_timeout(t),
        }
    }
    fn set_write_timeout(&self, t: Option<Duration>) -> io::Result<()> {
        match self {
            Self::Local(s) => s.socket().set_write_timeout(t),
            Self::Forwarded(s) => s.set_write_timeout(t),
        }
    }
}
impl Read for Channel {
    fn read(&mut self, b: &mut [u8]) -> io::Result<usize> {
        match self {
            Self::Local(s) => s.read(b),
            Self::Forwarded(s) => s.read(b),
        }
    }
}
impl Write for Channel {
    fn write(&mut self, b: &[u8]) -> io::Result<usize> {
        match self {
            Self::Local(s) => s.write(b),
            Self::Forwarded(s) => s.write(b),
        }
    }
    fn flush(&mut self) -> io::Result<()> {
        match self {
            Self::Local(s) => s.flush(),
            Self::Forwarded(s) => s.flush(),
        }
    }
}

/// Active IBKR TWS session with stateful framing and immediate stop interruption.
pub struct TwsConnection {
    tcp: Channel,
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
        F: FnOnce(&BorrowedFd<'_>) -> io::Result<()>,
    {
        let mut tcp = match addr.split_once(':') {
            Some(("unix", path)) => {
                use std::os::unix::fs::{FileTypeExt, PermissionsExt};
                let path = std::path::Path::new(path);
                let parent = path
                    .parent()
                    .ok_or_else(|| {
                        io::Error::new(io::ErrorKind::InvalidInput, "missing socket parent")
                    })?
                    .symlink_metadata()?;
                if !path.is_absolute()
                    || !parent.is_dir()
                    || parent.permissions().mode() & 0o077 != 0
                    || !path.symlink_metadata()?.file_type().is_socket()
                {
                    return Err(io::Error::new(
                        io::ErrorKind::PermissionDenied,
                        "Gateway requires a private socket directory",
                    ));
                }
                Channel::Forwarded(UnixStream::connect(path)?)
            }
            Some(_) | None => {
                Channel::Local(Stamped::new(connect_tcp_interruptible(
                    addr,
                    connect_timeout,
                    stop,
                )?)?)
            }
        };
        on_socket(&tcp.as_fd())?;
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
        let time_bytes = fields.next().ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "TWS handshake missing server time")
        })?;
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

    /// Apply low-latency order-socket tuning (`TCP_NODELAY`, `TCP_QUICKACK`, `SO_BUSY_POLL`) when
    /// connected over a direct TCP socket (no-op over Unix domain sockets).
    pub fn tune_order_socket(
        &mut self,
        busy_poll_us: u32,
    ) -> io::Result<Option<crate::tcp::OrderSocketTuning>> {
        match &mut self.tcp {
            Channel::Local(stream) => {
                stream.track_orders();
                crate::tcp::tune_order_socket(stream, busy_poll_us).map(Some)
            }
            Channel::Forwarded(_) => Ok(None),
        }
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
        if let Channel::Local(stream) = &self.tcp {
            crate::tcp::arm_quickack(stream);
        }
        write_framed(&mut self.tcp, payload, Some((probe, stop)))
    }

    /// Read one complete length-prefixed TWS frame, preserving partial bytes in `self.rx_buf`
    /// across `TimedOut`/`WouldBlock` so framing can never desynchronize.
    pub fn read_frame(&mut self, stop: &AtomicBool) -> io::Result<Vec<u8>> {
        read_framed_buffered(&mut self.tcp, &mut self.rx_buf, stop)
    }

    /// The kernel's wall-clock time for the last byte read from the Gateway, where this
    /// connection is one the kernel stamps ([`Stamped::arrived_wall_ns`]). A connection
    /// forwarded over a local socket has none: what reached this host was the forwarder's copy.
    pub fn arrived_wall_ns(&self) -> Option<u64> {
        match &self.tcp {
            Channel::Local(stream) => stream.arrived_wall_ns(),
            Channel::Forwarded(_) => None,
        }
    }

    /// Whether receipts read from this connection carry the kernel's receive time.
    pub fn kernel_stamps(&self) -> bool {
        match &self.tcp {
            Channel::Local(_) => crate::tcp::KERNEL_STAMPS,
            Channel::Forwarded(_) => false,
        }
    }
}

fn write_framed(
    tcp: &mut Channel,
    payload: &[u8],
    timed: Option<(&mut WriteProbe, &AtomicBool)>,
) -> io::Result<()> {
    let len = u32::try_from(payload.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "TWS frame exceeds u32"))?;
    let mut out = Vec::with_capacity(4 + payload.len());
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(payload);
    if let Some((probe, stop)) = timed {
        return match tcp {
            Channel::Local(stream) => {
                let first = stream.sent();
                let result = probe.send(stream, &out, stop);
                stream.track_write(first, probe);
                result
            }
            Channel::Forwarded(stream) => probe.send(stream, &out, stop),
        };
    }
    tcp.write_all(&out)?;
    tcp.flush()
}

fn fill_to(tcp: &mut Channel, buf: &mut Vec<u8>, need: usize, stop: &AtomicBool) -> io::Result<()> {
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
    tcp: &mut Channel,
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::{fs::PermissionsExt, net::UnixListener};

    #[test]
    fn forwarded_session_requires_private_directory_and_preserves_wire_protocol() {
        let root = std::env::temp_dir().join(format!("semarb-tws-{}", std::process::id()));
        std::fs::create_dir(&root).unwrap();
        let path = root.join("gw");
        let listener = UnixListener::bind(&path).unwrap();
        let address = format!("unix:{}", path.display());
        let stop = AtomicBool::new(false);
        let connect = || {
            TwsConnection::connect(
                &address,
                "v228..228 +PACEAPI",
                228,
                17,
                Duration::from_secs(2),
                Some(Duration::from_secs(2)),
            )
        };
        std::fs::set_permissions(&root, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert!(matches!(connect(), Err(e) if e.kind()==io::ErrorKind::PermissionDenied));
        std::fs::set_permissions(&root, std::fs::Permissions::from_mode(0o700)).unwrap();
        let peer = std::thread::spawn(move || {
            let (mut socket, _) = listener.accept().unwrap();
            socket
                .set_read_timeout(Some(Duration::from_secs(2)))
                .unwrap();
            let mut opening = [0; 26];
            socket.read_exact(&mut opening).unwrap();
            assert_eq!(&opening, b"API\0\0\0\0\x12v228..228 +PACEAPI");
            socket.write_all(b"\0\0\0\x06\x32\x32\x38\0T\0").unwrap();
            let mut start = [0; 10];
            socket.read_exact(&mut start).unwrap();
            assert_eq!(&start, b"\0\0\0\x06\0\0\x01\x0f\x08\x11");
            socket.write_all(b"\0\0\0\x02ok").unwrap();
            assert_eq!(socket.read(&mut start).unwrap(), 0);
        });
        let mut client = connect().unwrap();
        assert_eq!(client.handshake.server_version, 228);
        assert_eq!(client.read_frame(&stop).unwrap(), b"ok");
        client.shutdown_handle().unwrap().shut().unwrap();
        peer.join().unwrap();
        std::fs::remove_file(path).unwrap();
        std::fs::remove_dir(root).unwrap();
    }
}
