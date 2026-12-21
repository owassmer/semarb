//! What the kernel knows about a TCP connection this process holds.
//!
//! Reading it is `getsockopt(TCP_INFO)`, which fills a struct the kernel defines and which no
//! safe wrapper in this workspace's dependencies exposes. Timestamping similarly uses
//! the socket control-message ABI.
#![allow(unsafe_code)]

/// The kernel's estimate of a connection's round trip, made from the acknowledgements of what
/// this side has sent. It is an estimate of a round trip and nothing finer: it does not say how
/// the time divides between the two directions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundTrip {
    /// The smoothed estimate.
    pub smoothed_ns: u64,
    /// Its mean deviation.
    pub variation_ns: u64,
    /// The least round trip the kernel has seen on this connection, where it keeps one.
    pub least_ns: Option<u64>,
}

/// The round trip of the connection `socket` is, as the kernel estimates it now.
#[cfg(target_os = "linux")]
pub fn round_trip(socket: &impl std::os::fd::AsFd) -> std::io::Result<RoundTrip> {
    use std::io;
    use std::mem::{offset_of, size_of, MaybeUninit};
    use std::os::fd::AsRawFd;

    // classified(wire_fact): `struct tcp_info` (linux/tcp.h) states tcpi_rtt, tcpi_rttvar and tcpi_min_rtt in microseconds
    const NS_PER_FIELD_UNIT: u64 = 1_000;

    let mut info = MaybeUninit::<libc::tcp_info>::zeroed();
    let mut len = libc::socklen_t::try_from(size_of::<libc::tcp_info>())
        .expect("the size of tcp_info fits socklen_t");
    // SAFETY: `info` is `len` writable bytes, `len` is a valid in-out length, and the kernel
    // writes at most `len` bytes and stores how many it wrote.
    let status = unsafe {
        libc::getsockopt(
            socket.as_fd().as_raw_fd(),
            libc::IPPROTO_TCP,
            libc::TCP_INFO,
            info.as_mut_ptr().cast(),
            &mut len,
        )
    };
    if status != 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `tcp_info` is integers only, so the zeroed value is one, and the kernel
    // overwrote its first `len` bytes with its own.
    let info = unsafe { info.assume_init() };
    // An older kernel's struct is shorter: a field past what it wrote was not stated.
    let written = usize::try_from(len).expect("a length fits usize");
    let stated = |offset: usize| written >= offset + size_of::<u32>();
    if !stated(offset_of!(libc::tcp_info, tcpi_rtt))
        || !stated(offset_of!(libc::tcp_info, tcpi_rttvar))
    {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "this kernel's tcp_info states no round trip",
        ));
    }
    // The kernel writes all ones where it has no least round trip yet.
    let least = (stated(offset_of!(libc::tcp_info, tcpi_min_rtt)) && info.tcpi_min_rtt != u32::MAX)
        .then(|| u64::from(info.tcpi_min_rtt) * NS_PER_FIELD_UNIT);
    Ok(RoundTrip {
        smoothed_ns: u64::from(info.tcpi_rtt) * NS_PER_FIELD_UNIT,
        variation_ns: u64::from(info.tcpi_rttvar) * NS_PER_FIELD_UNIT,
        least_ns: least,
    })
}

/// The round trip of the connection `socket` is, as the macOS XNU kernel estimates it via
/// `getsockopt(IPPROTO_TCP, TCP_CONNECTION_INFO)` (`<netinet/tcp.h>`).
#[cfg(target_os = "macos")]
pub fn round_trip(socket: &impl std::os::fd::AsFd) -> std::io::Result<RoundTrip> {
    use std::io;
    use std::mem::{offset_of, size_of, MaybeUninit};
    use std::os::fd::AsRawFd;

    // classified(wire_fact): macOS XNU <netinet/tcp.h> TCP_CONNECTION_INFO socket option constant
    const TCP_CONNECTION_INFO: libc::c_int = 0x106;
    // classified(wire_fact): macOS XNU <netinet/tcp_fsm.h> TCPS_ESTABLISHED connection state
    const TCPS_ESTABLISHED: u8 = 4;
    // classified(wire_fact): macOS XNU tcp_connection_info states tcpi_rttcur/tcpi_srtt/tcpi_rttvar in milliseconds
    const NS_PER_MS: u64 = 1_000_000;

    #[repr(C)]
    struct TcpConnectionInfo {
        tcpi_state: u8,
        tcpi_snd_wscale: u8,
        tcpi_rcv_wscale: u8,
        pad1: u8,
        tcpi_options: u32,
        tcpi_flags: u32,
        tcpi_rto: u32,
        tcpi_maxseg: u32,
        tcpi_snd_ssthresh: u32,
        tcpi_snd_cwnd: u32,
        tcpi_snd_wnd: u32,
        tcpi_snd_sbbytes: u32,
        tcpi_rcv_wnd: u32,
        tcpi_rttcur: u32,
        tcpi_srtt: u32,
        tcpi_rttvar: u32,
        tcpi_tfo_bits: u32,
        tcpi_txpackets: u64,
        tcpi_txbytes: u64,
        tcpi_txretransmitbytes: u64,
        tcpi_rxpackets: u64,
        tcpi_rxbytes: u64,
        tcpi_rxoutoforderbytes: u64,
        tcpi_txretransmitpackets: u64,
    }

    let mut info = MaybeUninit::<TcpConnectionInfo>::zeroed();
    let mut len = libc::socklen_t::try_from(size_of::<TcpConnectionInfo>())
        .expect("the size of tcp_connection_info fits socklen_t");
    // SAFETY: `info` is `len` writable bytes, `len` is a valid in-out length, and the kernel
    // writes at most `len` bytes and stores how many it wrote.
    let status = unsafe {
        libc::getsockopt(
            socket.as_fd().as_raw_fd(),
            libc::IPPROTO_TCP,
            TCP_CONNECTION_INFO,
            info.as_mut_ptr().cast(),
            &mut len,
        )
    };
    if status != 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `TcpConnectionInfo` is integers only, so the zeroed value is valid, and the kernel
    // overwrote its first `len` bytes with its own.
    let info = unsafe { info.assume_init() };
    let written = usize::try_from(len).expect("a length fits usize");
    if written < offset_of!(TcpConnectionInfo, tcpi_rttvar) + size_of::<u32>() {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "this kernel's tcp_connection_info states no round trip",
        ));
    }
    if info.tcpi_state != TCPS_ESTABLISHED {
        return Err(io::Error::new(
            io::ErrorKind::NotConnected,
            "TCP connection is not established",
        ));
    }
    let has_packets = written >= offset_of!(TcpConnectionInfo, tcpi_rxpackets) + size_of::<u64>()
        && info.tcpi_txpackets > 0
        && info.tcpi_rxpackets > 0;
    let smoothed_ms = if info.tcpi_srtt > 0 {
        u64::from(info.tcpi_srtt)
    } else if info.tcpi_rttcur > 0 {
        u64::from(info.tcpi_rttcur)
    } else if has_packets {
        // XNU truncates sub-millisecond RTTs to integer 0 ms; conservatively bound at 1 ms so we
        // never understate latency or emit an invalid 0 ns RTT sample on local/LAN links.
        1
    } else {
        return Err(io::Error::new(
            io::ErrorKind::WouldBlock,
            "kernel has not yet sampled a TCP round trip",
        ));
    };
    Ok(RoundTrip {
        smoothed_ns: smoothed_ms * NS_PER_MS,
        variation_ns: u64::from(info.tcpi_rttvar) * NS_PER_MS,
        least_ns: None,
    })
}

/// Low-latency TCP tuning applied to an order socket ([`tune_order_socket`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrderSocketTuning {
    pub nodelay: bool,
    pub quickack: bool,
    /// `SO_BUSY_POLL` spin budget accepted by the kernel in microseconds, or `None` when the
    /// process lacks privilege / sysctl support (`EPERM` / `EACCES` / `ENOPROTOOPT`).
    pub busy_poll_us: Option<u32>,
}

/// Tune an order socket for minimum round-trip latency: enables `TCP_NODELAY`, enables
/// `TCP_QUICKACK` on Linux, and requests `SO_BUSY_POLL` (`busy_poll_us` microseconds) on Linux
/// (falling back cleanly to `busy_poll_us: None` only when unprivileged / unsupported while
/// failing closed on genuine socket errors).
#[cfg(target_os = "linux")]
pub fn tune_order_socket(
    socket: &impl std::os::fd::AsFd,
    busy_poll_us: u32,
) -> std::io::Result<OrderSocketTuning> {
    use std::io;
    use std::os::fd::AsRawFd;

    let fd = socket.as_fd().as_raw_fd();
    let int_len = libc::socklen_t::try_from(std::mem::size_of::<libc::c_int>())
        .expect("c_int fits socklen_t");
    let on: libc::c_int = 1;
    // SAFETY: `on` is a valid readable `c_int` of length `int_len`.
    if unsafe {
        libc::setsockopt(
            fd,
            libc::IPPROTO_TCP,
            libc::TCP_NODELAY,
            std::ptr::from_ref(&on).cast(),
            int_len,
        )
    } != 0
    {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `on` is a valid readable `c_int` of length `int_len`.
    if unsafe {
        libc::setsockopt(
            fd,
            libc::IPPROTO_TCP,
            libc::TCP_QUICKACK,
            std::ptr::from_ref(&on).cast(),
            int_len,
        )
    } != 0
    {
        return Err(io::Error::last_os_error());
    }
    let applied_busy_poll = if busy_poll_us > 0 {
        let val = libc::c_int::try_from(busy_poll_us).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidInput, "busy_poll_us exceeds c_int")
        })?;
        // SAFETY: `val` is a valid readable `c_int` of length `int_len`.
        let status = unsafe {
            libc::setsockopt(
                fd,
                libc::SOL_SOCKET,
                libc::SO_BUSY_POLL,
                std::ptr::from_ref(&val).cast(),
                int_len,
            )
        };
        if status == 0 {
            Some(busy_poll_us)
        } else {
            let err = io::Error::last_os_error();
            match err.raw_os_error() {
                Some(code)
                    if code == libc::EPERM
                        || code == libc::EACCES
                        || code == libc::ENOPROTOOPT =>
                {
                    None
                }
                _ => return Err(err),
            }
        }
    } else {
        None
    };
    Ok(OrderSocketTuning {
        nodelay: true,
        quickack: true,
        busy_poll_us: applied_busy_poll,
    })
}

/// Non-Linux platform tuning: enables `TCP_NODELAY` (`TCP_QUICKACK` and `SO_BUSY_POLL` are Linux-only).
#[cfg(not(target_os = "linux"))]
pub fn tune_order_socket(
    socket: &impl std::os::fd::AsFd,
    _busy_poll_us: u32,
) -> std::io::Result<OrderSocketTuning> {
    rustix::net::sockopt::set_tcp_nodelay(socket, true).map_err(std::io::Error::from)?;
    Ok(OrderSocketTuning {
        nodelay: true,
        quickack: false,
        busy_poll_us: None,
    })
}

/// Re-arm `TCP_QUICKACK` on Linux (the kernel resets quickack after TCP reads/writes, so calling
/// this around hot order writes and response reads prevents 40 ms delayed-ACK stalls).
#[cfg(target_os = "linux")]
pub fn arm_quickack(socket: &impl std::os::fd::AsFd) {
    use std::os::fd::AsRawFd;

    let on: libc::c_int = 1;
    let int_len = libc::socklen_t::try_from(std::mem::size_of::<libc::c_int>())
        .expect("c_int fits socklen_t");
    // SAFETY: `on` is a valid readable `c_int` of length `int_len`.
    let _ = unsafe {
        libc::setsockopt(
            socket.as_fd().as_raw_fd(),
            libc::IPPROTO_TCP,
            libc::TCP_QUICKACK,
            std::ptr::from_ref(&on).cast(),
            int_len,
        )
    };
}

/// No-op on non-Linux hosts where `TCP_QUICKACK` does not exist.
#[cfg(not(target_os = "linux"))]
pub fn arm_quickack(_socket: &impl std::os::fd::AsFd) {}

/// Read back the kernel's current `TCP_NODELAY`, `TCP_QUICKACK`, and `SO_BUSY_POLL` state.
#[cfg(target_os = "linux")]
pub fn read_order_socket_tuning(
    socket: &impl std::os::fd::AsFd,
) -> std::io::Result<OrderSocketTuning> {
    use std::io;
    use std::os::fd::AsRawFd;

    let fd = socket.as_fd().as_raw_fd();
    let get_opt = |level: libc::c_int, opt: libc::c_int| -> io::Result<libc::c_int> {
        let mut val: libc::c_int = 0;
        let mut len = libc::socklen_t::try_from(std::mem::size_of::<libc::c_int>())
            .expect("c_int fits socklen_t");
        // SAFETY: `val` is writable for `len` bytes.
        let status = unsafe {
            libc::getsockopt(fd, level, opt, std::ptr::from_mut(&mut val).cast(), &mut len)
        };
        if status != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(val)
    };
    let nodelay = get_opt(libc::IPPROTO_TCP, libc::TCP_NODELAY)? != 0;
    let quickack = get_opt(libc::IPPROTO_TCP, libc::TCP_QUICKACK)? != 0;
    let busy_poll_us = match get_opt(libc::SOL_SOCKET, libc::SO_BUSY_POLL) {
        Ok(v) if v > 0 => Some(v.unsigned_abs()),
        Ok(_) | Err(_) => None,
    };
    Ok(OrderSocketTuning {
        nodelay,
        quickack,
        busy_poll_us,
    })
}

#[cfg(target_os = "linux")]
mod transmit;

/// Whether a [`Stamped`] stream on this host carries the kernel's receive times.
pub const KERNEL_STAMPS: bool = cfg!(target_os = "linux");

/// A TCP stream whose reads say when the kernel received what they return.
///
/// A reader that stamps a message when it gets round to draining its socket stamps its own
/// backlog into the arrival time. The kernel stamps each segment as it comes off the wire, and
/// hands that time back with the bytes: [`Stamped::arrived_wall_ns`] is the kernel's wall-clock
/// time for the last byte the most recent read returned.
pub struct Stamped {
    #[cfg(target_os = "linux")]
    tx: Option<transmit::Cursor>,
    stream: std::net::TcpStream,
    arrived_wall_ns: Option<u64>,
}

impl Stamped {
    /// Take `stream`, asking the kernel to stamp what it receives on it from now on.
    pub fn new(stream: std::net::TcpStream) -> std::io::Result<Stamped> {
        #[cfg(target_os = "linux")]
        {
            use std::os::fd::AsRawFd;
            let on: libc::c_int = 1;
            // SAFETY: `on` is a readable `c_int` and the length given is its size.
            let status = unsafe {
                libc::setsockopt(
                    stream.as_raw_fd(),
                    libc::SOL_SOCKET,
                    libc::SO_TIMESTAMPNS,
                    std::ptr::from_ref(&on).cast(),
                    libc::socklen_t::try_from(std::mem::size_of::<libc::c_int>())
                        .expect("the size of an int fits socklen_t"),
                )
            };
            if status != 0 {
                return Err(std::io::Error::last_os_error());
            }
        }
        Ok(Stamped {
            #[cfg(target_os = "linux")]
            tx: None,
            stream,
            arrived_wall_ns: None,
        })
    }

    /// Order sockets opt in after handshaking. Market sockets never request
    /// TX notifications and keep their existing receive clock.
    pub(crate) fn track_orders(&mut self) {
        #[cfg(target_os = "linux")]
        if self.tx.is_none() {
            match transmit::Cursor::open(&self.stream) {
                Ok(cursor) => self.tx = Some(cursor),
                Err(error) => eprintln!("order TCP timestamp setup failed: {error}"),
            }
        }
    }

    pub(crate) fn sent(&self) -> Option<u64> {
        #[cfg(target_os = "linux")]
        return self.tx.as_ref().map(|cursor| cursor.sent);
        #[cfg(not(target_os = "linux"))]
        None
    }

    pub(crate) fn track_write(&mut self, first: Option<u64>, probe: &mut crate::write::WriteProbe) {
        #[cfg(target_os = "linux")]
        if let (Some(cursor), Some(first)) = (&mut self.tx, first) {
            cursor.bind(first, probe);
        }
        #[cfg(not(target_os = "linux"))]
        let _ = (first, probe);
    }

    /// The stream itself, for its options.
    pub fn socket(&self) -> &std::net::TcpStream {
        &self.stream
    }

    /// The kernel's wall-clock time, in nanoseconds since the epoch, for the last byte the most
    /// recent read returned. `None` before the first byte, and on a host whose kernel does not
    /// stamp.
    pub fn arrived_wall_ns(&self) -> Option<u64> {
        self.arrived_wall_ns
    }
}

impl std::os::fd::AsFd for Stamped {
    fn as_fd(&self) -> std::os::fd::BorrowedFd<'_> {
        self.stream.as_fd()
    }
}

impl std::io::Write for Stamped {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let n = self.stream.write(bytes)?;
        #[cfg(target_os = "linux")]
        if let Some(cursor) = &mut self.tx {
            cursor.sent = cursor.sent.checked_add(u64::try_from(n).expect("socket write count fits"))
                .expect("a single TCP session cannot transport 2^64 bytes");
        }
        Ok(n)
    }
    fn flush(&mut self) -> std::io::Result<()> {
        self.stream.flush()
    }
}

#[cfg(not(target_os = "linux"))]
impl std::io::Read for Stamped {
    fn read(&mut self, into: &mut [u8]) -> std::io::Result<usize> {
        self.stream.read(into)
    }
}

#[cfg(target_os = "linux")]
impl std::io::Read for Stamped {
    fn read(&mut self, into: &mut [u8]) -> std::io::Result<usize> {
        use std::io;
        use std::mem::{size_of_val, MaybeUninit};
        use std::os::fd::AsRawFd;

        let mut part = libc::iovec {
            iov_base: into.as_mut_ptr().cast(),
            iov_len: into.len(),
        };
        // Room for the one control message asked for (a `timespec` and its header), aligned
        // as the kernel's headers are.
        let mut control = [0u64; 8];
        // SAFETY: `msghdr` is pointers and integers; all zero is a valid empty one.
        let mut message = unsafe { MaybeUninit::<libc::msghdr>::zeroed().assume_init() };
        message.msg_iov = &mut part;
        message.msg_iovlen = 1;
        message.msg_control = control.as_mut_ptr().cast();
        message.msg_controllen = size_of_val(&control);
        // SAFETY: `message` names one writable buffer of `into.len()` bytes and one writable
        // control buffer of the length stated, both alive for the call.
        let got = unsafe { libc::recvmsg(self.stream.as_raw_fd(), &mut message, 0) };
        // Drain after recvmsg. A reply can race the initial read syscall,
        // but its causative transmission must precede the received bytes.
        // Missing timing evidence cannot revoke an actual response.
        let read_error = (got < 0).then(io::Error::last_os_error);
        if let Some(cursor) = &mut self.tx {
            if let Err(error) = cursor.collect(&self.stream) {
                eprintln!("order TCP timestamp unavailable: {error}");
            }
        }
        if let Some(error) = read_error {
            return Err(error);
        }
        let Ok(count) = usize::try_from(got) else {
            return Err(io::Error::last_os_error());
        };
        // SAFETY: the kernel filled `msg_controllen` bytes of `control` with whole control
        // messages; these two macros walk exactly those.
        let mut header = unsafe { libc::CMSG_FIRSTHDR(&message) };
        while !header.is_null() {
            // SAFETY: a non-null header returned by the walk is a whole header in `control`.
            let (level, kind) = unsafe { ((*header).cmsg_level, (*header).cmsg_type) };
            if level == libc::SOL_SOCKET && kind == libc::SCM_TIMESTAMPNS {
                // SAFETY: a message of this kind carries one `timespec`, at an address the
                // kernel does not promise is aligned for it.
                let at: libc::timespec =
                    unsafe { std::ptr::read_unaligned(libc::CMSG_DATA(header).cast()) };
                if let (Ok(seconds), Ok(nanos)) = (u64::try_from(at.tv_sec), u64::try_from(at.tv_nsec)) {
                    self.arrived_wall_ns = Some(seconds * 1_000_000_000 + nanos);
                }
            }
            // SAFETY: as above; the walk ends with null.
            header = unsafe { libc::CMSG_NXTHDR(&message, header) };
        }
        Ok(count)
    }
}

#[cfg(all(test, any(target_os = "linux", target_os = "macos")))]
mod rtt_tests {
    use super::*;
    use std::io::{Read, Write};
    use std::net::{TcpListener, TcpStream, UdpSocket};

    #[test]
    fn a_connection_that_has_exchanged_bytes_has_a_round_trip_and_a_non_connection_has_none() {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let mut client = TcpStream::connect(listener.local_addr().expect("addr")).expect("connect");
        let (mut server, _) = listener.accept().expect("accept");
        let mut byte = [0u8; 1];
        for _ in 0..8 {
            client.write_all(b"x").expect("send");
            server.read_exact(&mut byte).expect("receive");
            server.write_all(b"y").expect("reply");
            client.read_exact(&mut byte).expect("receive the reply");
        }
        let seen = round_trip(&client).expect("the kernel states a round trip");
        assert!(seen.smoothed_ns > 0);
        assert!(seen.least_ns.is_none_or(|least| least > 0 && least <= seen.smoothed_ns + seen.variation_ns * 4));
        // A socket that is not TCP has no such thing, and says so.
        let datagram = UdpSocket::bind("127.0.0.1:0").expect("bind");
        assert!(round_trip(&datagram).is_err());
        // An unestablished listening socket has no connection round trip on macOS.
        #[cfg(target_os = "macos")]
        assert_eq!(
            round_trip(&listener).expect_err("listening socket is not established").kind(),
            std::io::ErrorKind::NotConnected
        );
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::io::{Read, Write};
    use std::net::{TcpListener, TcpStream};

    fn wall_ns() -> u64 {
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("after the epoch");
        u64::try_from(now.as_nanos()).expect("fits")
    }

    #[test]
    fn order_byte_ids_survive_handshake_and_do_not_change_receive_time() {
        use crate::write::WriteProbe;
        use std::sync::atomic::AtomicBool;
        use std::time::Instant;
        let frame = include_bytes!("../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let mut client = Stamped::new(listener.accept().unwrap().0).unwrap();
        client.write_all(b"handshake").unwrap();
        let mut handshake = [0; 9];
        peer.read_exact(&mut handshake).unwrap();
        peer.write_all(frame).unwrap();
        let mut copied = vec![0; frame.len()];
        client.read_exact(&mut copied[..1]).unwrap();
        let before = client.arrived_wall_ns().unwrap();
        client.track_orders();
        client.read_exact(&mut copied[1..]).unwrap();
        assert_eq!(client.arrived_wall_ns(), Some(before));
        assert_eq!(copied, frame);
        let mut end = 0;
        let mut attempts = Vec::new();
        for payload in [frame.as_slice(), &frame[..1], &frame[1..]] {
            let mut probe = WriteProbe::new(wall_ns, u64::MAX, Instant::now() + std::time::Duration::from_secs(5));
            let first = client.sent();
            probe.send(&mut client, payload, &AtomicBool::new(false)).unwrap();
            client.track_write(first, &mut probe);
            let mut received = vec![0; payload.len()];
            peer.read_exact(&mut received).unwrap();
            assert_eq!(received, payload);
            peer.write_all(b"x").unwrap();
            client.read_exact(&mut copied[..1]).unwrap();
            let tx = probe.transmission().unwrap();
            assert_eq!(tx.first, end);
            end += u64::try_from(payload.len()).unwrap();
            assert_eq!(tx.last, end - 1);
            assert!(tx.software_wall_ns.unwrap() >= probe.attempt().unwrap().start_ns);
            assert!(tx.software_wall_ns <= client.arrived_wall_ns());
            assert!(tx.hardware_raw_ns.is_none());
            attempts.push((probe, tx.software_wall_ns));
        }
        for (probe, stamp) in attempts {
            assert_eq!(probe.transmission().unwrap().software_wall_ns, stamp);
        }
    }

    #[test]
    fn a_read_says_when_the_kernel_received_its_bytes_and_not_when_they_were_drained() {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let mut far = TcpStream::connect(listener.local_addr().expect("addr")).expect("connect");
        let (near, _) = listener.accept().expect("accept");
        let mut near = Stamped::new(near).expect("the kernel stamps");
        assert_eq!(near.arrived_wall_ns(), None);

        let before = wall_ns();
        far.write_all(b"first").expect("send");
        far.flush().expect("flush");
        // The bytes sit in the kernel while the reader is elsewhere. Wait until they are
        // there, note the time, then stay away a while longer before draining.
        near.socket().set_nonblocking(false).expect("blocking");
        let mut peeked = [0u8; 5];
        while near.socket().peek(&mut peeked).expect("peek") < peeked.len() {}
        let received_by = wall_ns();
        std::thread::sleep(std::time::Duration::from_millis(30));
        let drained_from = wall_ns();
        let mut bytes = [0u8; 5];
        near.read_exact(&mut bytes).expect("read");
        assert_eq!(&bytes, b"first");
        let arrived = near.arrived_wall_ns().expect("a stamp with the bytes");
        // The stamp is the kernel's receipt: after the send began, no later than when the bytes
        // were seen waiting, and so before the drain began 30 ms on.
        assert!(before <= arrived && arrived <= received_by, "{before} {arrived} {received_by}");
        assert!(arrived < drained_from);

        // A later read carries a later stamp.
        far.write_all(b"second").expect("send");
        let mut more = [0u8; 6];
        near.read_exact(&mut more).expect("read");
        assert!(near.arrived_wall_ns().is_some_and(|later| later > arrived));
    }

    #[test]
    fn order_socket_tuning_enables_nodelay_and_quickack_and_rejects_non_tcp() {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let client = TcpStream::connect(listener.local_addr().expect("addr")).expect("connect");
        let (_server, _) = listener.accept().expect("accept");

        let applied = tune_order_socket(&client, 50).expect("tune TCP order socket");
        assert!(applied.nodelay && applied.quickack);
        arm_quickack(&client);

        let kernel = read_order_socket_tuning(&client).expect("read back kernel tuning");
        assert!(kernel.nodelay, "TCP_NODELAY must be active in kernel");
        assert!(kernel.quickack, "TCP_QUICKACK must be active in kernel");
        if let Some(us) = applied.busy_poll_us {
            assert_eq!(kernel.busy_poll_us, Some(us));
        }

        // Adversarial: tuning a non-TCP UDP socket must fail closed.
        let udp = UdpSocket::bind("127.0.0.1:0").expect("bind udp");
        assert!(tune_order_socket(&udp, 50).is_err());
    }
}
