//! Safe, zero-`unsafe` wakeable `poll(2)` for blocking OS stream threads (capture layout §3.6).
//!
//! Each stream thread waits simultaneously on its live socket and a supervisor wake pipe, so
//! subscription changes, rotations, or orderly stops wake the thread in microseconds without
//! timeout polling or async runtimes.

use std::io;
use std::os::fd::{AsFd, OwnedFd};
use std::sync::Arc;
use std::time::Duration;

use rustix::event::{poll, PollFd, PollFlags, Timespec};
use rustix::fs::{fcntl_getfl, fcntl_setfl, OFlags};
use rustix::io::{read, write};
use rustix::pipe::pipe;

/// Events reported when [`WakeablePoll::wait`] returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ready {
    pub socket_readable: bool,
    pub socket_hangup_or_err: bool,
    pub woken: bool,
}

/// Thread-safe handle held by the supervisor to wake a blocked stream thread immediately.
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
    /// Create a non-blocking wake pipe pair `(stream_poll, supervisor_wake_handle)`.
    pub fn new() -> io::Result<(Self, WakeHandle)> {
        let (read_end, write_end) = pipe().map_err(io::Error::from)?;
        set_nonblocking(&read_end)?;
        set_nonblocking(&write_end)?;
        Ok((
            Self { read_end },
            WakeHandle {
                write_end: Arc::new(write_end),
            },
        ))
    }

    /// Block until `socket` is readable/errored, the supervisor wakes us, or `timeout` elapses.
    /// Drains any pending wake bytes when woken.
    pub fn wait<Fd: AsFd>(&self, socket: Fd, timeout: Option<Duration>) -> io::Result<Ready> {
        let ts = timeout.map(|dur| Timespec {
            tv_sec: i64::try_from(dur.as_secs()).expect("timeout seconds fit i64"),
            tv_nsec: i64::from(dur.subsec_nanos()),
        });
        loop {
            let mut fds = [
                PollFd::new(&socket, PollFlags::IN),
                PollFd::new(&self.read_end, PollFlags::IN),
            ];
            match poll(&mut fds, ts.as_ref()) {
                Ok(_) => {
                    let s_revents = fds[0].revents();
                    let w_revents = fds[1].revents();
                    let woken = w_revents.contains(PollFlags::IN);
                    if woken {
                        self.drain_wake();
                    }
                    return Ok(Ready {
                        socket_readable: s_revents.contains(PollFlags::IN),
                        socket_hangup_or_err: s_revents.contains(PollFlags::HUP)
                            || s_revents.contains(PollFlags::ERR)
                            || s_revents.contains(PollFlags::NVAL),
                        woken,
                    });
                }
                Err(err) if err == rustix::io::Errno::INTR => continue,
                Err(err) => return Err(io::Error::from(err)),
            }
        }
    }

    fn drain_wake(&self) {
        let mut buf = [0u8; 64];
        loop {
            match read(&self.read_end, &mut buf) {
                Ok(0) => break,
                Ok(_) => continue,
                Err(err) if err == rustix::io::Errno::AGAIN => break,
                Err(_) => break,
            }
        }
    }
}

fn set_nonblocking(fd: &OwnedFd) -> io::Result<()> {
    let flags = fcntl_getfl(fd).map_err(io::Error::from)?;
    fcntl_setfl(fd, flags | OFlags::NONBLOCK).map_err(io::Error::from)?;
    Ok(())
}
