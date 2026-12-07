//! Observed backlog tracking on a transport stream (capture layout §§3.2, 3.7).
//!
//! After a unit completes, checking unread bytes in our userspace buffer plus kernel socket
//! receive-queue bytes (`FIONREAD`) establishes whether reads found bytes already pending.
//! Consecutive pending reads coalesce into one [`BacklogInterval`] emitted on
//! [`BACKLOG_CHANNEL`] as soon as the queue drains or the stream ends.

use std::os::fd::AsFd;

use tape::receipt::{Receipt, Shut};
use tape::record::{Stamp, StreamId};

use crate::encoding::{BacklogInterval, BACKLOG_CHANNEL};

/// Query unread bytes currently queued in the OS receive buffer for a socket fd.
pub fn socket_pending_bytes<Fd: AsFd>(fd: Fd) -> std::io::Result<u64> {
    rustix::io::ioctl_fionread(fd).map_err(std::io::Error::from)
}

/// Tracks contiguous intervals where reads on a stream found bytes pending.
#[derive(Debug)]
pub struct BacklogTracker {
    stream: StreamId,
    active: Option<BacklogInterval>,
}

impl BacklogTracker {
    pub fn new(stream: StreamId) -> Self {
        Self {
            stream,
            active: None,
        }
    }

    /// Observe pending byte count right after a unit completed at `at`.
    /// When a pending interval ends (`pending_bytes == 0`), emits the interval to `receipt`.
    pub fn observe(
        &mut self,
        pending_bytes: u64,
        at: Stamp,
        receipt: &Receipt,
    ) -> Result<(), Shut> {
        if pending_bytes > 0 {
            match &mut self.active {
                Some(interval) => {
                    interval.to = at;
                    interval.reads_with_pending += 1;
                    if pending_bytes > interval.max_pending_bytes {
                        interval.max_pending_bytes = pending_bytes;
                    }
                }
                None => {
                    self.active = Some(BacklogInterval {
                        stream: self.stream,
                        from: at,
                        to: at,
                        reads_with_pending: 1,
                        max_pending_bytes: pending_bytes,
                    });
                }
            }
            Ok(())
        } else {
            self.flush(at, receipt)
        }
    }

    /// Close and emit any open backlog interval (e.g., when a queue drains or a stream ends).
    pub fn flush(&mut self, at: Stamp, receipt: &Receipt) -> Result<(), Shut> {
        if let Some(mut interval) = self.active.take() {
            interval.to = at;
            receipt.state(BACKLOG_CHANNEL, interval.encode(), at)?;
        }
        Ok(())
    }
}
