//! The backlog of a stream's reads.
//!
//! After a unit completes, the bytes still unread in the transport's buffer and in the socket's
//! receive queue (`FIONREAD`) say whether reads are finding bytes already waiting, so that the
//! receipt stamps of the units read then are later than their bytes' arrival. Consecutive reads
//! that find some make one [`BacklogInterval`], recorded on the stream as a frame of the
//! transport's backlog kind once the queue drains or the stream ends.

use std::io;
use std::os::fd::AsFd;

use codec::transport::{BacklogInterval, Instant};
use tape::receipt::Shut;
use tape::record::Stamp;

use crate::recording::Recording;

/// The bytes queued in a socket's receive buffer.
pub(crate) fn socket_pending_bytes<Fd: AsFd>(fd: Fd) -> io::Result<u64> {
    rustix::io::ioctl_fionread(fd).map_err(io::Error::from)
}

fn instant(at: Stamp) -> Instant {
    Instant {
        wall_ns: at.wall_ns,
        monotonic_ns: at.monotonic_ns,
    }
}

/// The interval, if one is open, during which a stream's reads found bytes waiting.
pub(crate) struct Backlog {
    /// The transport's frame kind for a backlog interval.
    kind: u8,
    open: Option<BacklogInterval>,
}

impl Backlog {
    pub(crate) fn new(kind: u8) -> Self {
        Self { kind, open: None }
    }

    /// Right after a unit completed at `at`, `buffered` bytes waited in the transport's buffer,
    /// and the socket's queue held what `queued` says, where it is known.
    pub(crate) fn observe(
        &mut self,
        buffered: u64,
        queued: io::Result<u64>,
        at: Stamp,
        recording: &Recording,
    ) -> Result<(), Shut> {
        let waiting = match queued {
            Ok(queued) => buffered + queued,
            // The socket's queue is not known: the bytes in the buffer are waiting all the same,
            // and where there are none nothing is known of this read.
            Err(_) if buffered > 0 => buffered,
            Err(_) => return Ok(()),
        };
        if waiting == 0 {
            return self.close(at, recording);
        }
        match &mut self.open {
            Some(interval) => {
                interval.to = instant(at);
                interval.reads_with_pending += 1;
                interval.max_pending_bytes = interval.max_pending_bytes.max(waiting);
            }
            None => {
                self.open = Some(BacklogInterval {
                    from: instant(at),
                    to: instant(at),
                    reads_with_pending: 1,
                    max_pending_bytes: waiting,
                });
            }
        }
        Ok(())
    }

    /// Record the open interval, if there is one: the queue drained, or the stream ends.
    pub(crate) fn close(&mut self, at: Stamp, recording: &Recording) -> Result<(), Shut> {
        if let Some(mut interval) = self.open.take() {
            interval.to = instant(at);
            recording.received(self.kind, interval.encode(), at)?;
        }
        Ok(())
    }
}
