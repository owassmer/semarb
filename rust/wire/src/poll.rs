//! A wakeable `poll(2)` for a thread that holds a stream.
//!
//! The thread waits at once on its socket and on a wake pipe, so subscription readiness, an act
//! to send on its stream, or an orderly stop wakes it in microseconds with zero timeout polling.

use std::io;
use std::os::fd::{AsFd, BorrowedFd, OwnedFd};
use std::sync::Arc;
use std::time::{Duration, Instant};

use rustix::event::{poll, PollFd, PollFlags, Timespec};
use rustix::fs::{fcntl_getfl, fcntl_setfl, OFlags};
use rustix::io::{fcntl_setfd, read, write, FdFlags};
use rustix::pipe::pipe;

/// Events reported when [`WakeablePoll::wait`] returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ready {
    pub socket_readable: bool,
    pub socket_hangup_or_err: bool,
    pub woken: bool,
    pub wake_closed: bool,
}

/// A handle that wakes a thread blocked on its stream, from any thread.
#[derive(Clone, Debug)]
pub struct WakeHandle {
    write_end: Arc<OwnedFd>,
}

impl WakeHandle {
    /// Wake the stream thread. Non-blocking: if the wake pipe already holds pending bytes,
    /// `WouldBlock` is a no-op because the thread is already signalled.
    pub fn wake(&self) -> io::Result<()> {
        match write(&*self.write_end, &[1u8]) {
            Ok(_) => Ok(()),
            Err(err) if err == rustix::io::Errno::AGAIN => Ok(()),
            Err(err) => Err(io::Error::from(err)),
        }
    }
}

/// Stream-thread side of a wakeable poll pair.
#[derive(Debug)]
pub struct WakeablePoll {
    read_end: OwnedFd,
}

impl WakeablePoll {
    /// Create a non-blocking, close-on-exec wake pipe pair `(stream_poll, wake_handle)`.
    pub fn new() -> io::Result<(Self, WakeHandle)> {
        let (read_end, write_end) = pipe().map_err(io::Error::from)?;
        set_cloexec(&read_end)?;
        set_cloexec(&write_end)?;
        set_nonblocking(&read_end)?;
        set_nonblocking(&write_end)?;
        Ok((
            Self { read_end },
            WakeHandle {
                write_end: Arc::new(write_end),
            },
        ))
    }

    /// Block until `socket` is readable/errored, the wake pipe signals, or `timeout` elapses.
    /// Preserves total deadline across `EINTR` and drains pending wake bytes when woken.
    pub fn wait<Fd: AsFd>(&self, socket: Fd, timeout: Option<Duration>) -> io::Result<Ready> {
        let deadline = timeout.map(|d| Instant::now() + d);
        loop {
            let ts = match deadline {
                None => None,
                Some(end) => {
                    let rem = match end.checked_duration_since(Instant::now()) {
                        Some(d) => d,
                        None => Duration::ZERO,
                    };
                    Some(Timespec {
                        tv_sec: i64::try_from(rem.as_secs()).expect("timeout seconds fit i64"),
                        tv_nsec: i64::from(rem.subsec_nanos()),
                    })
                }
            };
            let mut fds = [
                PollFd::new(&socket, PollFlags::IN),
                PollFd::new(&self.read_end, PollFlags::IN),
            ];
            match poll(&mut fds, ts.as_ref()) {
                Ok(_) => {
                    let s_revents = fds[0].revents();
                    let w_revents = fds[1].revents();
                    let woken = w_revents.contains(PollFlags::IN);
                    let wake_closed = w_revents.contains(PollFlags::HUP) && !woken;
                    if woken {
                        self.drain_wake();
                    }
                    return Ok(Ready {
                        socket_readable: s_revents.contains(PollFlags::IN),
                        socket_hangup_or_err: s_revents.contains(PollFlags::HUP)
                            || s_revents.contains(PollFlags::ERR)
                            || s_revents.contains(PollFlags::NVAL),
                        woken,
                        wake_closed,
                    });
                }
                Err(err) if err == rustix::io::Errno::INTR => continue,
                Err(err) => return Err(io::Error::from(err)),
            }
        }
    }

    /// Multiplexed `poll(2)` waiting simultaneously on an arbitrary slice of socket file
    /// descriptors plus this single shared wake pipe (`N` sockets + `1` wake pipe on `1` thread).
    ///
    /// Returns `(ready_indices, woken)` where `ready_indices` lists every index in `sockets` that
    /// reported `IN`, `HUP`, `ERR`, or `NVAL`.
    pub fn wait_many(
        &self,
        sockets: &[BorrowedFd<'_>],
        timeout: Duration,
    ) -> io::Result<(Vec<usize>, bool)> {
        self.wait_io(sockets, timeout, |_| false)
    }

    /// Read readiness plus output readiness for streams with pending TLS output.
    pub fn wait_io(
        &self,
        sockets: &[BorrowedFd<'_>],
        timeout: Duration,
        writable: impl Fn(usize) -> bool,
    ) -> io::Result<(Vec<usize>, bool)> {
        let deadline = Instant::now() + timeout;
        loop {
            let rem = match deadline.checked_duration_since(Instant::now()) {
                Some(d) => d,
                None => Duration::ZERO,
            };
            let ts = Timespec {
                tv_sec: i64::try_from(rem.as_secs()).expect("timeout seconds fit i64"),
                tv_nsec: i64::from(rem.subsec_nanos()),
            };
            let mut fds: Vec<PollFd<'_>> = Vec::with_capacity(sockets.len() + 1);
            for (index, fd) in sockets.iter().enumerate() {
                let mut flags = PollFlags::IN;
                if writable(index) {
                    flags |= PollFlags::OUT;
                }
                fds.push(PollFd::new(fd, flags));
            }
            fds.push(PollFd::new(&self.read_end, PollFlags::IN));
            match poll(&mut fds, Some(&ts)) {
                Ok(_) => {
                    let wake_rev = fds[sockets.len()].revents();
                    let woken =
                        wake_rev.contains(PollFlags::IN) || wake_rev.contains(PollFlags::HUP);
                    if wake_rev.contains(PollFlags::IN) {
                        self.drain_wake();
                    }
                    let mut ready = Vec::new();
                    for (idx, pfd) in fds[..sockets.len()].iter().enumerate() {
                        let rev = pfd.revents();
                        if rev.intersects(PollFlags::IN | PollFlags::OUT)
                            || rev.contains(PollFlags::HUP)
                            || rev.contains(PollFlags::ERR)
                            || rev.contains(PollFlags::NVAL)
                        {
                            ready.push(idx);
                        }
                    }
                    return Ok((ready, woken));
                }
                Err(err) if err == rustix::io::Errno::INTR => continue,
                Err(err) => return Err(io::Error::from(err)),
            }
        }
    }

    /// Wait only on the wake pipe (used before a socket is open, e.g. waiting for initial slugs).
    pub fn wait_wake_only(&self, timeout: Duration) -> io::Result<bool> {
        let deadline = Instant::now() + timeout;
        loop {
            let rem = match deadline.checked_duration_since(Instant::now()) {
                Some(d) => d,
                None => Duration::ZERO,
            };
            let ts = Timespec {
                tv_sec: i64::try_from(rem.as_secs()).expect("timeout seconds fit i64"),
                tv_nsec: i64::from(rem.subsec_nanos()),
            };
            let mut fds = [PollFd::new(&self.read_end, PollFlags::IN)];
            match poll(&mut fds, Some(&ts)) {
                Ok(_) => {
                    let revents = fds[0].revents();
                    if revents.contains(PollFlags::IN) {
                        self.drain_wake();
                        return Ok(true);
                    }
                    return Ok(revents.contains(PollFlags::HUP));
                }
                Err(err) if err == rustix::io::Errno::INTR => continue,
                Err(err) => return Err(io::Error::from(err)),
            }
        }
    }

    /// Non-blocking drain of any queued wake bytes; returns `true` if woken.
    pub fn take_wake(&self) -> bool {
        let mut buf = [0u8; 64];
        let mut woke = false;
        loop {
            match read(&self.read_end, &mut buf) {
                Ok(0) => break,
                Ok(_) => woke = true,
                Err(err) if err == rustix::io::Errno::AGAIN => break,
                Err(_) => break,
            }
        }
        woke
    }

    fn drain_wake(&self) {
        let _ = self.take_wake();
    }
}

fn set_cloexec(fd: &OwnedFd) -> io::Result<()> {
    fcntl_setfd(fd, FdFlags::CLOEXEC).map_err(io::Error::from)
}

fn set_nonblocking(fd: &OwnedFd) -> io::Result<()> {
    let flags = fcntl_getfl(fd).map_err(io::Error::from)?;
    fcntl_setfl(fd, flags | OFlags::NONBLOCK).map_err(io::Error::from)?;
    Ok(())
}
