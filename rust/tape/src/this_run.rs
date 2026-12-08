//! What this process is, as a writer of the tape: its host, the boot it runs in, its binary,
//! and its two clocks.
//!
//! - **The host** is the machine: the identifier its platform gives its hardware, the same
//!   across boots and across updates of its operating system, and no other machine's. On macOS
//!   that is `IOPlatformUUID`, a property of the `IOPlatformExpertDevice` in the I/O registry.
//!   (`kern.uuid` names the kernel's build, and is every machine's that runs that build.) On
//!   Linux it is `/etc/machine-id`, which names the installed system.
//! - **The boot** is the identifier the kernel gives each boot: `kern.bootsessionuuid` on
//!   macOS, `/proc/sys/kernel/random/boot_id` on Linux.
//! - **The binary** is the SHA-256 of this process's executable.
//! - **The monotonic clock** is the host's continuous clock: one that is never set and goes on
//!   counting while the host sleeps, so a deadline read on it is a deadline of the world and two
//!   of its readings in one boot are compared exactly. On macOS that is `CLOCK_MONOTONIC_RAW`,
//!   `mach_continuous_time` in Apple's Libc. Its `CLOCK_MONOTONIC` is the wall clock less the
//!   boot's instant (`gettimeofday` minus `mach_boottime_usec`), read to the microsecond, and
//!   holds still across a setting of the time only by the kernel's bookkeeping of the boot's
//!   instant. On Linux it is `CLOCK_BOOTTIME`: `CLOCK_MONOTONIC_RAW` stops while the host is
//!   suspended. Each is named by the name `clock_gettime` gives it.

use std::env;
use std::fs;
use std::io;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::record::{Digest, Run, Stamp};

/// The monotonic clock this process stamps with, by the name `clock_gettime` gives it.
#[cfg(target_os = "macos")]
pub const MONOTONIC_CLOCK: &str = "CLOCK_MONOTONIC_RAW";

/// The monotonic clock this process stamps with, by the name `clock_gettime` gives it.
#[cfg(target_os = "linux")]
pub const MONOTONIC_CLOCK: &str = "CLOCK_BOOTTIME";

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
compile_error!("the host's continuous clock is read on macOS and on Linux");

/// A reading of a clock in whole seconds and the nanoseconds past them, as nanoseconds.
fn nanoseconds(seconds: i64, part: i64) -> u64 {
    let seconds = u64::try_from(seconds).expect("a monotonic clock counts up from 0");
    let part = u64::try_from(part).expect("a part of a second is not negative");
    seconds * 1_000_000_000 + part
}

/// Nanoseconds on the host's continuous clock.
#[cfg(target_os = "macos")]
#[allow(unsafe_code, reason = "rustix names no CLOCK_MONOTONIC_RAW on macOS")]
fn continuous_ns() -> u64 {
    let mut read = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `clock_gettime` writes one `timespec` through the pointer it is given, which is
    // to `read`, a `timespec` this function holds, and it reads nothing of this process.
    let failed = unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC_RAW, &mut read) };
    assert_eq!(
        failed, 0,
        "macOS has read CLOCK_MONOTONIC_RAW since 10.12, and this host did not"
    );
    nanoseconds(read.tv_sec, read.tv_nsec)
}

/// Nanoseconds on the host's continuous clock.
#[cfg(target_os = "linux")]
fn continuous_ns() -> u64 {
    let read = rustix::time::clock_gettime(rustix::time::ClockId::Boottime);
    nanoseconds(read.tv_sec, read.tv_nsec)
}

/// This moment on the host's two clocks.
pub fn now() -> Stamp {
    let wall = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("the wall clock is after 1970");
    Stamp {
        wall_ns: u64::try_from(wall.as_nanos()).expect("a year before 2554"),
        monotonic_ns: continuous_ns(),
    }
}

/// This process as a writer: its number, its clock, and what it states of where it runs and
/// what it is.
pub fn run() -> io::Result<Run> {
    let (host, boot) = host_and_boot()?;
    let binary = Digest::of(&fs::read(env::current_exe()?)?);
    Ok(Run {
        process: u64::from(std::process::id()),
        monotonic_clock: MONOTONIC_CLOCK.to_owned(),
        host,
        boot,
        binary,
    })
}

#[cfg(target_os = "macos")]
fn host_and_boot() -> io::Result<(String, String)> {
    Ok((platform_uuid()?, sysctl("kern.bootsessionuuid")?))
}

/// What a program printed, as one line of text, if it ended well and printed something.
#[cfg(target_os = "macos")]
fn printed(program: &str, output: std::process::Output) -> io::Result<String> {
    let text = String::from_utf8(output.stdout)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
    let text = text.trim();
    if !output.status.success() || text.is_empty() {
        return Err(io::Error::other(format!("{program} gave no value")));
    }
    Ok(text.to_owned())
}

#[cfg(target_os = "macos")]
fn sysctl(name: &str) -> io::Result<String> {
    let output = std::process::Command::new("/usr/sbin/sysctl")
        .args(["-n", name])
        .output()?;
    printed("sysctl", output)
}

/// The machine's `IOPlatformUUID`: the I/O registry's entry for the platform expert device, as
/// a property list, and that key of it, read by the system's own reader of property lists.
#[cfg(target_os = "macos")]
fn platform_uuid() -> io::Result<String> {
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    let registry = Command::new("/usr/sbin/ioreg")
        .args(["-a", "-d", "2", "-c", "IOPlatformExpertDevice"])
        .output()?;
    if !registry.status.success() {
        return Err(io::Error::other("ioreg gave no registry entry"));
    }
    let mut reader = Command::new("/usr/bin/plutil")
        .args([
            "-extract",
            "IORegistryEntryChildren.0.IOPlatformUUID",
            "raw",
            "-o",
            "-",
            "-",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()?;
    let Some(mut input) = reader.stdin.take() else {
        return Err(io::Error::other("plutil took no input"));
    };
    input.write_all(&registry.stdout)?;
    drop(input);
    printed("plutil", reader.wait_with_output()?)
}

#[cfg(target_os = "linux")]
fn host_and_boot() -> io::Result<(String, String)> {
    let read =
        |path: &str| -> io::Result<String> { Ok(fs::read_to_string(path)?.trim().to_owned()) };
    Ok((
        read("/etc/machine-id")?,
        read("/proc/sys/kernel/random/boot_id")?,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The writer this process states is this process: its number, the digest of the executable
    /// it runs, and one host and one boot, which are two identifiers and the same each time.
    #[test]
    fn this_process_states_its_number_its_binary_its_host_and_its_boot() {
        let stated = run().unwrap();
        assert_eq!(stated.process, u64::from(std::process::id()));
        let executable = fs::read(env::current_exe().unwrap()).unwrap();
        assert_eq!(stated.binary, Digest::of(&executable));
        assert_eq!(stated.monotonic_clock, MONOTONIC_CLOCK);
        assert!(!stated.host.is_empty() && !stated.boot.is_empty());
        assert_ne!(stated.host, stated.boot);
        assert_eq!(run().unwrap(), stated);
    }

    /// The monotonic clock is read to the nanosecond, never back, and is not macOS's
    /// `CLOCK_MONOTONIC`, whose every reading is a whole microsecond: among a thousand readings
    /// one is not.
    #[test]
    fn the_monotonic_clock_is_read_to_the_nanosecond_and_never_back() {
        let readings: Vec<u64> = (0..1_000).map(|_| now().monotonic_ns).collect();
        assert!(readings.windows(2).all(|pair| pair[0] <= pair[1]));
        assert!(
            readings.iter().any(|reading| reading % 1_000 != 0),
            "every reading is a whole microsecond"
        );
    }
}
