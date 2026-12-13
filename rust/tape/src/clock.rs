//! Host continuous clock (`CLOCK_MONOTONIC_RAW` on macOS, `CLOCK_BOOTTIME` on Linux) and UTC wall
//! clock readings.

use std::time::{SystemTime, UNIX_EPOCH};

/// The monotonic clock name reported by this host.
#[cfg(target_os = "macos")]
pub const MONOTONIC_CLOCK: &str = "CLOCK_MONOTONIC_RAW";

/// The monotonic clock name reported by this host.
#[cfg(target_os = "linux")]
pub const MONOTONIC_CLOCK: &str = "CLOCK_BOOTTIME";

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
compile_error!("continuous host clock is supported on macOS and Linux");

/// A reading of the host's wall clock and continuous monotonic clock.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Stamp {
    pub wall_ns: u64,
    pub monotonic_ns: u64,
}

fn to_nanos(seconds: i64, nanos: i64) -> u64 {
    let sec = u64::try_from(seconds).expect("monotonic clock seconds are nonnegative");
    let ns = u64::try_from(nanos).expect("nanoseconds part is nonnegative");
    sec * 1_000_000_000 + ns
}

#[cfg(target_os = "macos")]
#[allow(unsafe_code, reason = "rustix does not expose CLOCK_MONOTONIC_RAW on macOS")]
fn continuous_ns() -> u64 {
    let mut ts = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `clock_gettime` initializes `ts` in place and reads nothing else.
    let rc = unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC_RAW, &mut ts) };
    assert_eq!(rc, 0, "CLOCK_MONOTONIC_RAW must succeed on macOS");
    to_nanos(ts.tv_sec, ts.tv_nsec)
}

#[cfg(target_os = "linux")]
fn continuous_ns() -> u64 {
    let ts = rustix::time::clock_gettime(rustix::time::ClockId::Boottime);
    to_nanos(ts.tv_sec, ts.tv_nsec)
}

/// Current reading of the host's wall and continuous monotonic clocks.
pub fn now() -> Stamp {
    let wall = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("wall clock is after Unix epoch");
    Stamp {
        wall_ns: u64::try_from(wall.as_nanos()).expect("wall nanoseconds fit u64"),
        monotonic_ns: continuous_ns(),
    }
}

/// Nanoseconds of CPU the calling thread has run, from its own CPU clock: what a piece of work
/// cost, and not how long the host left the thread waiting.
pub fn thread_cpu_ns() -> u64 {
    let ts = rustix::time::clock_gettime(rustix::time::ClockId::ThreadCPUTime);
    to_nanos(ts.tv_sec, ts.tv_nsec)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn monotonic_clock_never_steps_backward() {
        let samples: Vec<u64> = (0..1_000).map(|_| now().monotonic_ns).collect();
        assert!(samples.windows(2).all(|pair| pair[0] <= pair[1]));
    }
}
