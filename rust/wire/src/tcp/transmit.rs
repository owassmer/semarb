//! Linux TCP timestamping numbers bytes from opt-in. Only a notification
//! for the last accepted byte of this write can witness this attempt.
use crate::write::{Times, Transmission, WriteProbe};
use std::{
    collections::BTreeMap,
    io,
    mem::{size_of, size_of_val, MaybeUninit},
    net::TcpStream,
    os::fd::AsRawFd,
    sync::{Arc, Weak},
};

pub(super) struct Cursor {
    cookie: u64,
    pub sent: u64,
    pending: BTreeMap<u32, Weak<Times>>,
}

impl Cursor {
    pub(super) fn open(stream: &TcpStream) -> io::Result<Self> {
        let mut cookie = 0u64;
        let mut len = libc::socklen_t::try_from(size_of_val(&cookie)).expect("socket cookie size");
        // SAFETY: the output and its in/out length are valid for this call.
        let rc = unsafe {
            libc::getsockopt(stream.as_raw_fd(), libc::SOL_SOCKET, libc::SO_COOKIE,
                std::ptr::from_mut(&mut cookie).cast(), &mut len)
        };
        if rc != 0 {
            return Err(io::Error::last_os_error());
        }
        let flags = libc::SOF_TIMESTAMPING_OPT_ID
            | libc::SOF_TIMESTAMPING_OPT_TSONLY | libc::SOF_TIMESTAMPING_OPT_TX_SWHW
            | libc::SOF_TIMESTAMPING_TX_SOFTWARE | libc::SOF_TIMESTAMPING_SOFTWARE
            | libc::SOF_TIMESTAMPING_TX_HARDWARE | libc::SOF_TIMESTAMPING_RAW_HARDWARE;
        // Legacy OPT_ID starts at snd_una. It identifies exactly the same
        // bytes as OPT_ID_TCP only if all preceding data is acknowledged.
        // This stream is exclusively borrowed throughout setup.
        let mut queued: libc::c_int = 0;
        // SAFETY: TIOCOUTQ writes one int to the supplied location.
        let rc = unsafe { libc::ioctl(stream.as_raw_fd(), libc::TIOCOUTQ, &mut queued) };
        let flags = if rc == 0 && queued == 0 {
            flags
        } else {
            flags | libc::SOF_TIMESTAMPING_OPT_ID_TCP
        };
        // SAFETY: flags has the kernel's unsigned int representation.
        let rc = unsafe {
            libc::setsockopt(stream.as_raw_fd(), libc::SOL_SOCKET, libc::SO_TIMESTAMPING,
                std::ptr::from_ref(&flags).cast(),
                libc::socklen_t::try_from(size_of_val(&flags)).expect("timestamp flags size"))
        };
        if rc != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(Self { cookie, sent: 0, pending: BTreeMap::new() })
    }

    pub(super) fn bind(&mut self, first: u64, probe: &mut WriteProbe) {
        if first >= self.sent {
            return;
        }
        let last = self.sent - 1;
        let tx = Transmission { connection: self.cookie, first, last,
            software_wall_ns: None, hardware_raw_ns: None };
        let times = Arc::new(Times::default());
        // Never alias an old kernel ID after rollover.
        if let Ok(id) = u32::try_from(last) {
            self.pending.insert(id, Arc::downgrade(&times));
        } else {
            self.pending.clear();
        }
        probe.tx = Some((tx, times));
    }

    pub(super) fn collect(&mut self, stream: &TcpStream) -> io::Result<()> {
        while let Some((id, stamps)) = notification(stream)? {
            if let Some(times) = self.pending.get(&id).and_then(Weak::upgrade) {
                if let Some(t) = nanos(stamps[0]) {
                    let _ = times.software.set(t);
                }
                if let Some(t) = nanos(stamps[2]) {
                    let _ = times.hardware.set(t);
                }
            }
        }
        self.pending.retain(|_, times| times.strong_count() != 0);
        Ok(())
    }
}

fn nanos(t: libc::timespec) -> Option<u64> {
    let (Ok(seconds), Ok(subsec)) = (u64::try_from(t.tv_sec), u64::try_from(t.tv_nsec)) else {
        return None;
    };
    let ns = seconds.checked_mul(1_000_000_000)?.checked_add(subsec)?;
    (ns != 0 && subsec < 1_000_000_000).then_some(ns)
}

type Stamps = [libc::timespec; 3];

fn notification(stream: &TcpStream) -> io::Result<Option<(u32, Stamps)>> {
    // classified(wire_fact): aligned space for timestamp, extended error and peer address.
    let mut control = [0u64; 64];
    // SAFETY: zero initializes unused pointers and lengths. TSONLY returns no packet body.
    let mut msg = unsafe { MaybeUninit::<libc::msghdr>::zeroed().assume_init() };
    msg.msg_control = control.as_mut_ptr().cast();
    msg.msg_controllen = size_of_val(&control);
    // SAFETY: the entire aligned control buffer remains writable until return.
    if unsafe { libc::recvmsg(stream.as_raw_fd(), &mut msg, libc::MSG_ERRQUEUE | libc::MSG_DONTWAIT) } < 0 {
        let err = io::Error::last_os_error();
        if err.kind() == io::ErrorKind::WouldBlock {
            return Ok(None);
        }
        return Err(err);
    }
    if msg.msg_flags & libc::MSG_CTRUNC != 0 {
        return Err(io::Error::other("truncated socket error control"));
    }
    let mut stamps = None;
    let mut byte = None;
    // SAFETY: the kernel returned the complete ancillary list in control.
    let mut header = unsafe { libc::CMSG_FIRSTHDR(&msg) };
    while !header.is_null() {
        // SAFETY: only kernel-produced headers from the bounded walk are read.
        let h = unsafe { &*header };
        let space = h.cmsg_len.checked_sub(size_of::<libc::cmsghdr>())
            .ok_or_else(|| io::Error::other("invalid socket control length"))?;
        match (h.cmsg_level, h.cmsg_type) {
            (libc::SOL_SOCKET, libc::SCM_TIMESTAMPING) if space >= size_of::<Stamps>() => {
                // SAFETY: size and type checked above, alignment is not assumed.
                stamps = Some(unsafe { libc::CMSG_DATA(header).cast::<Stamps>().read_unaligned() });
            }
            (libc::SOL_IP, libc::IP_RECVERR) | (libc::SOL_IPV6, libc::IPV6_RECVERR)
                if space >= size_of::<libc::sock_extended_err>() => {
                // SAFETY: the extended error precedes the optional peer address.
                let error = unsafe { libc::CMSG_DATA(header).cast::<libc::sock_extended_err>().read_unaligned() };
                let errno = i32::try_from(error.ee_errno).map_err(|_| io::Error::other("invalid socket errno"))?;
                if error.ee_origin != libc::SO_EE_ORIGIN_TIMESTAMPING || errno != libc::ENOMSG {
                    return Err(io::Error::from_raw_os_error(errno));
                }
                if error.ee_info == 0 {
                    byte = Some(error.ee_data);
                }
            }
            _ => {}
        }
        // SAFETY: the original header and length remain valid throughout the walk.
        header = unsafe { libc::CMSG_NXTHDR(&msg, header) };
    }
    byte.zip(stamps).map(Some).ok_or_else(|| io::Error::other("unidentified TCP error queue entry"))
}
