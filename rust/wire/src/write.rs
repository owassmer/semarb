//! Clock the application write (including flush), not the preceding handshake or the
//! subsequent response. This measures neither NIC egress nor venue arrival.
use std::io::{self, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

#[derive(Clone, Copy, Debug)]
pub struct WriteAttempt {
    pub start_ns: u64,
    pub end_ns: u64,
    pub flushed: bool,
}

/// The exact prefix accepted by TCP for an attempted transport write.
/// Kernel software TX and raw device clocks are different time domains.
#[derive(Clone, Copy, Debug)]
pub struct Transmission {
    pub connection: u64,
    pub first: u64,
    pub last: u64,
    pub software_wall_ns: Option<u64>,
    pub hardware_raw_ns: Option<u64>,
}

#[derive(Default)]
pub(crate) struct Times {
    pub software: std::sync::OnceLock<u64>,
    pub hardware: std::sync::OnceLock<u64>,
}

/// Per request. Capture supplies the same continuous clock and absolute deadline as
/// the durable intent. Instant alone may exclude a host suspend.
pub struct WriteProbe {
    clock: fn() -> u64,
    deadline_ns: u64,
    pub(crate) deadline: Instant,
    attempt: Option<WriteAttempt>,
    pub(crate) tx: Option<(Transmission, std::sync::Arc<Times>)>,
    preflight: Option<Box<dyn Fn() -> io::Result<()> + Send>>,
}

impl WriteProbe {
    pub fn new(clock: fn() -> u64, deadline_ns: u64, deadline: Instant) -> Self {
        Self {
            clock,
            deadline_ns,
            deadline,
            attempt: None,
            tx: None,
            preflight: None,
        }
    }

    /// Install a final check after signing and connection setup. A refusal
    /// here proves the request never entered the transport.
    pub fn before_write(&mut self, check: impl Fn() -> io::Result<()> + Send + 'static) {
        self.preflight = Some(Box::new(check));
    }

    /// None means no call to write_all. A failed call can still be a partial write.
    pub fn attempt(&self) -> Option<WriteAttempt> {
        self.attempt
    }

    /// Read once on the completion lane. Missing timestamps stay missing.
    pub fn transmission(&self) -> Option<Transmission> {
        self.tx.as_ref().map(|(tx, times)| Transmission {
            software_wall_ns: times.software.get().copied(),
            hardware_raw_ns: times.hardware.get().copied(),
            ..*tx
        })
    }

    pub(crate) fn send(
        &mut self,
        stream: &mut impl Write,
        bytes: &[u8],
        stop: &AtomicBool,
    ) -> io::Result<()> {
        if self.attempt.is_some() {
            return Err(io::Error::other("reused write probe"));
        }
        if let Some(check) = self.preflight.as_ref() {
            check()?;
        }
        if stop.load(Ordering::Acquire) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        let start_ns = (self.clock)();
        if start_ns >= self.deadline_ns || Instant::now() >= self.deadline {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                "deadline expired immediately before socket write",
            ));
        }
        let result = stream.write_all(bytes).and_then(|()| stream.flush());
        let end_ns = (self.clock)();
        self.attempt = Some(WriteAttempt {
            start_ns,
            end_ns,
            flushed: result.is_ok(),
        });
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn pre_write_refusal_is_distinct_from_partial_write() {
        let deadline = Instant::now() + Duration::from_secs(2);
        let stop = AtomicBool::new(false);
        let mut refused = WriteProbe::new(|| 10, 200, deadline);
        refused.before_write(|| Err(io::Error::other("dependency changed")));
        let mut untouched = Vec::new();
        for _ in 0..2 {
            assert!(refused.send(&mut untouched, b"order", &stop).is_err());
            assert!(refused.attempt().is_none() && untouched.is_empty());
        }
        let mut probe = WriteProbe::new(|| 200, 200, deadline);
        let mut bytes = [0u8; 2];
        assert_eq!(
            probe
                .send(&mut bytes.as_mut_slice(), b"abc", &stop)
                .expect_err("expired")
                .kind(),
            io::ErrorKind::TimedOut
        );
        assert!(probe.attempt().is_none());
        let mut probe = WriteProbe::new(|| 200, 201, deadline);
        stop.store(true, Ordering::Release);
        assert_eq!(
            probe
                .send(&mut bytes.as_mut_slice(), b"abc", &stop)
                .expect_err("stopped")
                .kind(),
            io::ErrorKind::Interrupted
        );
        assert!(probe.attempt().is_none());
        assert_eq!(bytes, [0, 0]);
        stop.store(false, Ordering::Release);
        probe
            .send(&mut bytes.as_mut_slice(), b"abc", &stop)
            .expect_err("short destination");
        assert_eq!(&bytes, b"ab");
        assert!(!probe.attempt().expect("bytes attempted").flushed);
    }
}
