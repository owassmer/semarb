//! Time-authority datagram exchange (NTPv4 / SNTP, RFC 5905) over UDP.
//!
//! # Capture boundary and frame kinds
//!
//! Transport name: [`TRANSPORT`] (`"NTPv4 datagram (RFC 5905), over UDP"`).
//! One stream is one UDP socket bound to one time-authority peer. Every transmitted and received
//! datagram is stamped on the host's two clocks and recorded on [`tape::receipt::Stream`] before
//! computing the host-clock offset and round-trip delay bound.
//!
//! Frame kinds (`kind: u8`):
//! - `0` ([`KIND_ADDRESSES`], `Received`): [`crate::encoding::Endpoints`] local & peer UDP addrs.
//! - `1` ([`KIND_CLIENT_DATAGRAM`], `Sent`): 48-byte NTPv4 client request datagram.
//! - `2` ([`KIND_SERVER_DATAGRAM`], `Received`): raw server reply datagram (`>= 48` bytes).
//! - `3` ([`KIND_PARTIAL_OR_MALFORMED`], `Received`): [`crate::encoding::PartialUnit`] on
//!   truncated (`< 48` B), Kiss-o'-Death (`stratum == 0`), mismatched `origin_timestamp`, or
//!   non-server-mode replies.
//!
//! # Clock offset & delay premises (RFC 5905 §8)
//!
//! Given local send wall time `t1`, server receive time `t2`, server transmit time `t3`, and
//! local receive wall time `t4` (with host monotonic duration `t4_mono - t1_mono`):
//! - Round-trip network delay: `delay = (t4 - t1) - (t3 - t2)` (non-negative under monotonic
//!   clocks; exact delay bound assumes zero negative path delay).
//! - Estimated offset (`server - host`): `offset = ((t2 - t1) + (t3 - t4)) / 2`.
//! - Under symmetric/bounded one-way path delay (`0 <= d_up, d_down <= delay`), the true offset
//!   lies within `[offset - delay/2, offset + delay/2]` relative to the authority's reported clock.

use std::fmt;
use std::io;
use std::net::{SocketAddr, ToSocketAddrs, UdpSocket};
use std::time::Duration;

use tape::receipt::{Clock, Receipt, Shut};
use tape::record::{Frame, Seq, Stamp, StreamId, Why};

use crate::encoding::{Endpoints, PartialUnit};

pub const TRANSPORT: &str = "NTPv4 datagram (RFC 5905), over UDP";

pub const KIND_ADDRESSES: u8 = 0;
pub const KIND_CLIENT_DATAGRAM: u8 = 1;
pub const KIND_SERVER_DATAGRAM: u8 = 2;
pub const KIND_PARTIAL_OR_MALFORMED: u8 = 3;

/// Seconds between NTP epoch (`1900-01-01T00:00:00Z`) and Unix epoch (`1970-01-01T00:00:00Z`).
const NTP_UNIX_EPOCH_DELTA_SECS: u64 = 2_208_988_800;
const NANOS_PER_SEC: u128 = 1_000_000_000;

/// Verified NTPv4 datagram reading and host-clock offset bound.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reading {
    pub stream_id: StreamId,
    pub sent_seq: Seq,
    pub reply_seq: Seq,
    pub sent_at: Stamp,
    pub received_at: Stamp,
    pub leap_indicator: u8,
    pub stratum: u8,
    pub root_delay_ns: i64,
    pub root_dispersion_ns: i64,
    /// Server receive timestamp (`T2`) in Unix nanoseconds.
    pub server_receive_wall_ns: i128,
    /// Server transmit timestamp (`T3`) in Unix nanoseconds.
    pub server_transmit_wall_ns: i128,
    /// RFC 5905 offset estimate `(server - host)` in nanoseconds: `((T2 - T1) + (T3 - T4)) / 2`.
    pub offset_ns: i128,
    /// Round-trip delay in nanoseconds: `(T4 - T1) - (T3 - T2)`.
    pub round_trip_delay_ns: i128,
    /// Host monotonic elapsed nanoseconds between send and receive (`T4_mono - T1_mono`).
    pub host_monotonic_rtt_ns: u64,
}

impl Reading {
    /// Conservative RFC 5905 clock-bridge offset interval `(min_offset_ns, max_offset_ns)`
    /// representing `server_utc - host_wall_utc`:
    /// `offset_ns +/- (ceil(max(0, round_trip_delay_ns)/2) + ceil(max(0, root_delay_ns)/2) + max(0, root_dispersion_ns))`.
    pub fn clock_bridge_bounds(&self) -> (i128, i128) {
        let rtt = self.round_trip_delay_ns.max(0);
        let half_rtt = (rtt + 1) / 2;
        let root_delay = i128::from(self.root_delay_ns.max(0));
        let half_root_delay = (root_delay + 1) / 2;
        let root_disp = i128::from(self.root_dispersion_ns.max(0));
        let half_width = half_rtt
            .checked_add(half_root_delay)
            .and_then(|v| v.checked_add(root_disp))
            .expect("ntp clock bridge half-width fits i128");
        (
            self.offset_ns
                .checked_sub(half_width)
                .expect("ntp min_offset_ns fits i128"),
            self.offset_ns
                .checked_add(half_width)
                .expect("ntp max_offset_ns fits i128"),
        )
    }
}

#[derive(Debug)]
pub enum Error {
    Tape(Shut),
    Io(io::Error),
    Protocol(String),
    /// A failure (`recv` timeout, I/O error, or malformed server reply) occurring strictly AFTER
    /// the client datagram was sent on the wire and recorded at `(stream_id, sent_seq)`.
    AfterSend {
        stream_id: StreamId,
        sent_seq: Seq,
        timed_out: bool,
        reason: String,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Tape(shut) => write!(f, "tape shut: {shut}"),
            Error::Io(err) => write!(f, "ntp udp io error: {err}"),
            Error::Protocol(msg) => write!(f, "ntp protocol fault: {msg}"),
            Error::AfterSend {
                stream_id,
                sent_seq,
                timed_out,
                reason,
            } => write!(
                f,
                "ntp after-send fault (stream {}, sent_seq {}, timed_out={timed_out}): {reason}",
                stream_id.0 .0, sent_seq.0
            ),
        }
    }
}

impl std::error::Error for Error {}

impl From<Shut> for Error {
    fn from(value: Shut) -> Self {
        Error::Tape(value)
    }
}

/// Perform one single-datagram NTPv4 exchange against `peer_addr`, recording every unit on
/// `receipt` before returning the verified [`Reading`].
#[allow(clippy::too_many_arguments)]
pub fn exchange(
    receipt: &Receipt,
    origin: &str,
    channel: &str,
    endpoint_label: &str,
    peer_addr: &str,
    timeout: Duration,
    clock: Clock,
) -> Result<Reading, Error> {
    let stream = receipt.open(origin, channel, TRANSPORT, endpoint_label, clock())?;
    let peer: SocketAddr =
        match peer_addr
            .to_socket_addrs()
            .map_err(Error::Io)
            .and_then(|mut iter| {
                iter.next().ok_or_else(|| {
                    Error::Io(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        format!("no udp address resolved for {peer_addr:?}"),
                    ))
                })
            }) {
            Ok(addr) => addr,
            Err(err) => {
                let _ = stream.end(Why::Failed(err.to_string()), clock());
                return Err(err);
            }
        };

    let bind_addr = if peer.is_ipv4() {
        "0.0.0.0:0"
    } else {
        "[::]:0"
    };
    let sock = match UdpSocket::bind(bind_addr) {
        Ok(s) => s,
        Err(err) => {
            let _ = stream.end(Why::Failed(format!("udp bind: {err}")), clock());
            return Err(Error::Io(err));
        }
    };
    if let Err(err) = sock
        .connect(peer)
        .and_then(|()| sock.set_read_timeout(Some(timeout)))
        .and_then(|()| sock.set_write_timeout(Some(timeout)))
    {
        let _ = stream.end(Why::Failed(format!("udp connect: {err}")), clock());
        return Err(Error::Io(err));
    }
    let local = match sock.local_addr() {
        Ok(addr) => addr,
        Err(err) => {
            let _ = stream.end(Why::Failed(format!("udp local_addr: {err}")), clock());
            return Err(Error::Io(err));
        }
    };
    let endpoints = Endpoints::from_addrs(local, peer);
    stream.received(
        Frame {
            kind: KIND_ADDRESSES,
            bytes: endpoints.encode(),
        },
        clock(),
    )?;

    // Build 48-byte NTPv4 client request: LI=0, VN=4, Mode=3 => byte 0 = 0x23.
    let mut req = [0u8; 48];
    req[0] = 0x23;
    // Stamp right before send and encode transmit timestamp into bytes 40..48 (acts as nonce & T1).
    let sent_at = clock();
    let tx_ntp = unix_ns_to_ntp_timestamp(sent_at.wall_ns);
    req[40..48].copy_from_slice(&tx_ntp.to_be_bytes());

    if let Err(err) = sock.send(&req) {
        let _ = stream.end(Why::Failed(format!("ntp send: {err}")), clock());
        return Err(Error::Io(err));
    }
    let stream_id = stream.name();
    let sent_seq = stream.sent(
        Frame {
            kind: KIND_CLIENT_DATAGRAM,
            bytes: req.to_vec(),
        },
        sent_at,
    )?;

    let mut recv_buf = [0u8; 512];
    let n = match sock.recv(&mut recv_buf) {
        Ok(n) => n,
        Err(err) => {
            let timed_out = matches!(
                err.kind(),
                io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut
            );
            let reason = format!("ntp recv: {err}");
            let _ = stream.end(Why::Failed(reason.clone()), clock());
            return Err(Error::AfterSend {
                stream_id,
                sent_seq,
                timed_out,
                reason,
            });
        }
    };
    let received_at = clock();
    let reply = recv_buf[..n].to_vec();

    if reply.len() < 48 {
        let reason = format!("ntp reply truncated: got {} of 48 bytes", reply.len());
        let partial = PartialUnit {
            reason: reason.clone(),
            observed: reply,
        };
        stream.received(
            Frame {
                kind: KIND_PARTIAL_OR_MALFORMED,
                bytes: partial.encode(),
            },
            received_at,
        )?;
        stream.end(Why::Failed(reason.clone()), clock())?;
        return Err(Error::AfterSend {
            stream_id,
            sent_seq,
            timed_out: false,
            reason,
        });
    }

    let reply_seq = stream.received(
        Frame {
            kind: KIND_SERVER_DATAGRAM,
            bytes: reply.clone(),
        },
        received_at,
    )?;

    let reading = match parse_server_reply(
        &reply,
        tx_ntp,
        stream_id,
        sent_seq,
        reply_seq,
        sent_at,
        received_at,
    ) {
        Ok(reading) => reading,
        Err(reason) => {
            let partial = PartialUnit {
                reason: reason.clone(),
                observed: reply,
            };
            stream.received(
                Frame {
                    kind: KIND_PARTIAL_OR_MALFORMED,
                    bytes: partial.encode(),
                },
                received_at,
            )?;
            stream.end(Why::Failed(reason.clone()), clock())?;
            return Err(Error::AfterSend {
                stream_id,
                sent_seq,
                timed_out: false,
                reason,
            });
        }
    };

    stream.end(Why::Desk, clock())?;
    Ok(reading)
}

fn parse_server_reply(
    reply: &[u8],
    expected_origin_ntp: u64,
    stream_id: StreamId,
    sent_seq: Seq,
    reply_seq: Seq,
    sent_at: Stamp,
    received_at: Stamp,
) -> Result<Reading, String> {
    let li = (reply[0] >> 6) & 0x03;
    let mode = reply[0] & 0x07;
    let stratum = reply[1];
    if mode != 4 {
        return Err(format!("expected NTP server mode 4, got mode {mode}"));
    }
    if stratum == 0 || stratum >= 16 {
        return Err(format!(
            "NTP server unsynchronized or Kiss-o'-Death (stratum={stratum})"
        ));
    }
    if li == 3 {
        return Err("NTP server reports unsynchronized alarm (LI=3)".to_owned());
    }

    let origin_ts = read_u64_be(reply, 24);
    if origin_ts != expected_origin_ntp {
        return Err(format!(
            "NTP origin timestamp mismatch: expected {expected_origin_ntp:#018x}, got {origin_ts:#018x}"
        ));
    }

    let root_delay_short = i32::from_be_bytes([reply[4], reply[5], reply[6], reply[7]]);
    let root_disp_short = u32::from_be_bytes([reply[8], reply[9], reply[10], reply[11]]);
    let root_delay_ns = ntp_short_signed_to_ns(root_delay_short);
    let root_dispersion_ns = ntp_short_unsigned_to_ns(root_disp_short);

    let t2_ntp = read_u64_be(reply, 32);
    let t3_ntp = read_u64_be(reply, 40);
    if t2_ntp == 0 || t3_ntp == 0 {
        return Err("NTP server returned zero receive or transmit timestamp".to_owned());
    }
    let t1 = i128::from(sent_at.wall_ns);
    let t4 = i128::from(received_at.wall_ns);
    let t2 = ntp_timestamp_to_unix_ns(t2_ntp);
    let t3 = ntp_timestamp_to_unix_ns(t3_ntp);

    let round_trip_delay_ns = (t4 - t1) - (t3 - t2);
    let offset_ns = ((t2 - t1) + (t3 - t4)) / 2;
    let host_monotonic_rtt_ns = match received_at.monotonic_ns.checked_sub(sent_at.monotonic_ns) {
        Some(diff) => diff,
        None => return Err("host monotonic clock moved backwards during NTP exchange".to_owned()),
    };

    Ok(Reading {
        stream_id,
        sent_seq,
        reply_seq,
        sent_at,
        received_at,
        leap_indicator: li,
        stratum,
        root_delay_ns,
        root_dispersion_ns,
        server_receive_wall_ns: t2,
        server_transmit_wall_ns: t3,
        offset_ns,
        round_trip_delay_ns,
        host_monotonic_rtt_ns,
    })
}

/// Convert Unix nanoseconds to 64-bit RFC 5905 NTP timestamp (`32.32` fixed-point seconds since 1900).
pub fn unix_ns_to_ntp_timestamp(unix_ns: u64) -> u64 {
    let unix_secs = unix_ns / 1_000_000_000;
    let rem_ns = u128::from(unix_ns % 1_000_000_000);
    let ntp_secs = unix_secs + NTP_UNIX_EPOCH_DELTA_SECS;
    let ntp_secs_u32 = u32::try_from(ntp_secs & 0xffff_ffff).expect("masked to 32 bits");
    let frac = ((rem_ns << 32) / NANOS_PER_SEC) & 0xffff_ffff;
    let frac_u32 = u32::try_from(frac).expect("masked to 32 bits");
    (u64::from(ntp_secs_u32) << 32) | u64::from(frac_u32)
}

/// Convert 64-bit RFC 5905 NTP timestamp (`32.32` fixed-point seconds since 1900) to Unix nanoseconds.
pub fn ntp_timestamp_to_unix_ns(ntp_ts: u64) -> i128 {
    let ntp_secs = i128::from(ntp_ts >> 32);
    let frac = u128::from(ntp_ts & 0xffff_ffff);
    let unix_secs = ntp_secs - i128::from(NTP_UNIX_EPOCH_DELTA_SECS);
    let sub_ns = i128::try_from((frac * NANOS_PER_SEC) >> 32).expect("subsecond ns fits i128");
    unix_secs * 1_000_000_000 + sub_ns
}

fn ntp_short_signed_to_ns(val: i32) -> i64 {
    let scaled = i128::from(val) * 1_000_000_000;
    i64::try_from(scaled >> 16).expect("ntp short delay fits i64 ns")
}

fn ntp_short_unsigned_to_ns(val: u32) -> i64 {
    let scaled = u128::from(val) * 1_000_000_000;
    i64::try_from(scaled >> 16).expect("ntp short dispersion fits i64 ns")
}

fn read_u64_be(buf: &[u8], off: usize) -> u64 {
    u64::from_be_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}
