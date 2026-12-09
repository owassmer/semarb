//! IBKR TWS API length-prefixed TCP client (`v228..228 +PACEAPI`, protobuf/text framing).

use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use crate::tls::{connect_tcp_with_timeout, ShutdownHandle};

/// Handshake result returned by IBKR Gateway / TWS.
#[derive(Debug, Clone)]
pub struct TwsHandshake {
    pub server_version: u32,
    pub server_time: String,
}

/// Active IBKR TWS TCP session with immediate stop interruption.
pub struct TwsConnection {
    tcp: TcpStream,
    pub handshake: TwsHandshake,
}

impl TwsConnection {
    /// Connect to IBKR Gateway, perform the `API\0` version handshake, and send `StartApi` (msg 71).
    pub fn connect(
        addr: &str,
        versions: &str,
        min_server_version: u32,
        client_id: u32,
        connect_timeout: Duration,
        read_timeout: Option<Duration>,
    ) -> io::Result<Self> {
        let mut tcp = connect_tcp_with_timeout(addr, connect_timeout)?;
        tcp.set_read_timeout(read_timeout)?;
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

        // Read server handshake frame (4-byte BE len + "<ver>\0<time>\0")
        let reply = read_framed(&mut tcp)?;
        let mut fields = reply.split(|&b| b == 0);
        let ver_bytes = fields
            .next()
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "empty TWS handshake"))?;
        let time_bytes = fields.next().unwrap_or_slice(b"");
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
        let server_time = String::from_utf8_lossy(time_bytes).into_owned();

        // Send StartApi: in v201+ protobuf framing, msg_id = 71 + 200 = 271 (0x0000010f) + protobuf
        // StartApiRequest { client_id = 1: varint }.
        let mut start_api = Vec::with_capacity(16);
        start_api.extend_from_slice(&271u32.to_be_bytes());
        start_api.push(0x08); // field 1, varint
        encode_varint(u64::from(client_id), &mut start_api);
        write_framed(&mut tcp, &start_api)?;

        Ok(Self {
            tcp,
            handshake: TwsHandshake {
                server_version,
                server_time,
            },
        })
    }

    pub fn shutdown_handle(&self) -> io::Result<ShutdownHandle> {
        ShutdownHandle::of(&self.tcp)
    }

    pub fn send_frame(&mut self, payload: &[u8]) -> io::Result<()> {
        write_framed(&mut self.tcp, payload)
    }

    pub fn read_frame(&mut self, stop: &AtomicBool) -> io::Result<Vec<u8>> {
        if stop.load(Ordering::Relaxed) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        let frame = read_framed(&mut self.tcp)?;
        if stop.load(Ordering::Relaxed) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        Ok(frame)
    }
}

trait OptSlice<'a> {
    fn unwrap_or_slice(self, empty: &'a [u8]) -> &'a [u8];
}

impl<'a> OptSlice<'a> for Option<&'a [u8]> {
    fn unwrap_or_slice(self, empty: &'a [u8]) -> &'a [u8] {
        match self {
            Some(s) => s,
            None => empty,
        }
    }
}

fn write_framed(tcp: &mut TcpStream, payload: &[u8]) -> io::Result<()> {
    let len = u32::try_from(payload.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "TWS frame exceeds u32"))?;
    let mut out = Vec::with_capacity(4 + payload.len());
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(payload);
    tcp.write_all(&out)?;
    tcp.flush()
}

fn read_framed(tcp: &mut TcpStream) -> io::Result<Vec<u8>> {
    let mut len_buf = [0u8; 4];
    tcp.read_exact(&mut len_buf)?;
    let len = usize::try_from(u32::from_be_bytes(len_buf))
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "TWS frame length overflow"))?;
    if len > 16 * 1024 * 1024 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "TWS frame exceeds 16 MiB",
        ));
    }
    let mut payload = vec![0u8; len];
    tcp.read_exact(&mut payload)?;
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
