//! RFC 5905 NTPv4 client over UDP.

use std::io;
use std::net::UdpSocket;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// Seconds between NTP epoch (1900-01-01) and Unix epoch (1970-01-01).
const NTP_UNIX_OFFSET_SECS: u64 = 2_208_988_800;

/// Raw 48-byte NTPv4 server reply plus decoded Unix nanosecond transmit timestamp.
#[derive(Debug, Clone)]
pub struct NtpReading {
    pub raw_reply: [u8; 48],
    pub server_transmit_unix_ns: u64,
}

/// Perform one NTPv4 exchange against `addr` (e.g. `"time.cloudflare.com:123"`).
pub fn query(addr: &str, timeout: Duration) -> io::Result<NtpReading> {
    let sock = UdpSocket::bind("0.0.0.0:0")?;
    sock.set_read_timeout(Some(timeout))?;
    sock.set_write_timeout(Some(timeout))?;
    sock.connect(addr)?;

    let mut req = [0u8; 48];
    req[0] = 0x23; // LI=0, VN=4, Mode=3 (client)
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock after Unix epoch");
    let ntp_secs = u32::try_from(now.as_secs() + NTP_UNIX_OFFSET_SECS)
        .map_err(|_| io::Error::other("NTP seconds overflow"))?;
    let ntp_frac = u32::try_from((u128::from(now.subsec_nanos()) << 32) / 1_000_000_000)
        .expect("fraction fits u32");
    req[40..44].copy_from_slice(&ntp_secs.to_be_bytes());
    req[44..48].copy_from_slice(&ntp_frac.to_be_bytes());

    sock.send(&req)?;
    let mut reply = [0u8; 48];
    let n = sock.recv(&mut reply)?;
    if n < 48 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("short NTP reply ({n} bytes)"),
        ));
    }
    let tx_secs = u64::from(u32::from_be_bytes([
        reply[40], reply[41], reply[42], reply[43],
    ]));
    let tx_frac = u64::from(u32::from_be_bytes([
        reply[44], reply[45], reply[46], reply[47],
    ]));
    let unix_secs = tx_secs.checked_sub(NTP_UNIX_OFFSET_SECS).ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidData, "NTP timestamp precedes Unix epoch")
    })?;
    let nanos = (u128::from(tx_frac) * 1_000_000_000) >> 32;
    let total_ns = unix_secs * 1_000_000_000 + u64::try_from(nanos).expect("nanos fit u64");
    Ok(NtpReading {
        raw_reply: reply,
        server_transmit_unix_ns: total_ns,
    })
}
