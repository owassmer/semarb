//! RFC 5905 NTPv4 client over UDP with header/originate validation and exact synchronization
//! offset (`θ`) and uncertainty bound (`±δ_t = rtt/2 + root_delay/2 + root_dispersion`).

use std::io;
use std::net::{SocketAddr, ToSocketAddrs, UdpSocket};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

// classified(wire_fact): RFC 5905 §6 NTP epoch (1900-01-01) to Unix epoch (1970-01-01) offset in seconds
/// Seconds between NTP epoch (1900-01-01) and Unix epoch (1970-01-01).
const NTP_UNIX_OFFSET_SECS: u64 = 2_208_988_800;

/// Raw 48-byte NTPv4 server reply plus decoded Unix nanosecond transmit timestamp and exact
/// RFC 5905 offset and uncertainty bound (`±uncertainty_ns`).
#[derive(Debug, Clone)]
pub struct NtpReading {
    pub raw_reply: [u8; 48],
    pub server_transmit_unix_ns: u64,
    pub offset_ns: i64,
    pub uncertainty_ns: u64,
}

impl NtpReading {
    /// Encode the 64-byte canonical wire payload (`raw_reply[0..48] || offset_ns || uncertainty_ns`)
    /// decoded directly by `codec::sources` into `view::Event::ClockReading`.
    pub fn to_wire_payload(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(64);
        out.extend_from_slice(&self.raw_reply);
        out.extend_from_slice(&self.offset_ns.to_le_bytes());
        out.extend_from_slice(&self.uncertainty_ns.to_le_bytes());
        out
    }
}

fn decode_ntp_timestamp_unix_ns(bytes: &[u8]) -> io::Result<i128> {
    // classified(wire_fact): RFC 5905 §6 NTP 64-bit timestamp format is 8 bytes
    if bytes.len() < 8 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "short NTP timestamp",
        ));
    }
    let secs = u64::from(u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]));
    let frac = u64::from(u32::from_be_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]));
    let unix_secs = secs.checked_sub(NTP_UNIX_OFFSET_SECS).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "NTP timestamp precedes Unix epoch",
        )
    })?;
    let nanos = (u128::from(frac) * 1_000_000_000u128) >> 32;
    let total_ns = u128::from(unix_secs) * 1_000_000_000u128 + nanos;
    i128::try_from(total_ns)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "NTP timestamp overflow"))
}

fn decode_ntp_short_ns(bytes: &[u8]) -> u128 {
    let raw = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    let secs = u128::from(raw >> 16);
    let frac = u128::from(raw & 0xFFFF);
    secs * 1_000_000_000u128 + ((frac * 1_000_000_000u128) >> 16)
}

// classified(wire_fact): RFC 5905 §7.2 standard NTP UDP port 123
/// The UDP port NTP servers listen on (RFC 5905, section 7.2).
pub const PORT: u16 = 123;

/// Perform one validated NTPv4 exchange against `addr` (a host and [`PORT`]).
pub fn query(addr: &str, timeout: Duration) -> io::Result<NtpReading> {
    let target: SocketAddr = addr
        .to_socket_addrs()?
        .next()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "NTP addr unresolved"))?;
    let bind_addr = match target {
        SocketAddr::V4(_) => "0.0.0.0:0",
        SocketAddr::V6(_) => "[::]:0",
    };
    let sock = UdpSocket::bind(bind_addr)?;
    sock.set_read_timeout(Some(timeout))?;
    sock.set_write_timeout(Some(timeout))?;
    sock.connect(target)?;

    let mut req = [0u8; 48];
    req[0] = 0x23; // LI=0, VN=4, Mode=3 (client)
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|_| io::Error::other("system clock precedes Unix epoch"))?;
    let t1_mono = Instant::now();
    let t1_ns = i128::from(now.as_secs()) * 1_000_000_000i128 + i128::from(now.subsec_nanos());
    let ntp_secs = u32::try_from(now.as_secs() + NTP_UNIX_OFFSET_SECS)
        .map_err(|_| io::Error::other("NTP seconds overflow"))?;
    let ntp_frac = u32::try_from((u128::from(now.subsec_nanos()) << 32) / 1_000_000_000)
        .expect("fraction fits u32");
    req[40..44].copy_from_slice(&ntp_secs.to_be_bytes());
    req[44..48].copy_from_slice(&ntp_frac.to_be_bytes());

    sock.send(&req)?;
    let mut reply = [0u8; 48];
    let n = sock.recv(&mut reply)?;
    let elapsed_ns = i128::try_from(t1_mono.elapsed().as_nanos())
        .map_err(|_| io::Error::other("NTP elapsed overflow"))?;
    let t4_ns = t1_ns + elapsed_ns;
    // classified(wire_fact): RFC 5905 §7.3 minimum NTPv4 packet header is 48 bytes
    if n < 48 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("short NTP reply ({n} bytes)"),
        ));
    }

    let li = (reply[0] >> 6) & 0x03;
    let mode = reply[0] & 0x07;
    let stratum = reply[1];
    if mode != 4 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("unexpected NTP mode {mode} (expected 4)"),
        ));
    }
    if li == 3 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "NTP server clock unsynchronized (LI=3)",
        ));
    }
    // classified(wire_fact): RFC 5905 §7.3 valid NTP server stratum range is 1..=15
    if stratum == 0 || stratum > 15 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("invalid NTP stratum {stratum}"),
        ));
    }
    if reply[24..32] != req[40..48] {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "NTP originate timestamp mismatch",
        ));
    }

    let t2_ns = decode_ntp_timestamp_unix_ns(&reply[32..40])?;
    let t3_ns = decode_ntp_timestamp_unix_ns(&reply[40..48])?;
    let server_transmit_unix_ns = u64::try_from(t3_ns)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "NTP timestamp overflow"))?;

    // RFC 5905 offset `θ = ((t2 - t1) + (t3 - t4)) / 2` and synchronization distance
    // `Λ = rtt/2 + root_delay/2 + root_dispersion`.
    let raw_rtt = (t4_ns - t1_ns) - (t3_ns - t2_ns);
    let rtt_ns = if raw_rtt > 0 {
        u128::try_from(raw_rtt).expect("positive i128 fits u128")
    } else {
        0u128
    };
    let offset_i128 = ((t2_ns - t1_ns) + (t3_ns - t4_ns)) / 2;
    let offset_ns = i64::try_from(offset_i128)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "NTP offset exceeds i64"))?;
    let root_delay_ns = decode_ntp_short_ns(&reply[4..8]);
    let root_dispersion_ns = decode_ntp_short_ns(&reply[8..12]);
    let total_unc = (rtt_ns / 2)
        .checked_add(root_delay_ns / 2)
        .and_then(|v| v.checked_add(root_dispersion_ns))
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "NTP uncertainty overflow"))?;
    let uncertainty_ns = u64::try_from(total_unc)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "NTP uncertainty exceeds u64"))?;

    Ok(NtpReading {
        raw_reply: reply,
        server_transmit_unix_ns,
        offset_ns,
        uncertainty_ns,
    })
}
