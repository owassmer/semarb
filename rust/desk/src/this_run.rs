//! What this process is, as a writer of the tape: its host, the boot it runs in, its binary,
//! and its two clocks.

use std::env;
use std::fs;
use std::io;
use std::time::{SystemTime, UNIX_EPOCH};

use tape::record::{Digest, Identity, Run, Stamp};

/// The monotonic clock this process stamps with, in its own words.
pub const MONOTONIC_CLOCK: &str = "CLOCK_MONOTONIC, nanoseconds";

/// This moment on the host's two clocks.
pub fn now() -> Stamp {
    let wall = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("the wall clock is after 1970");
    let monotonic = rustix::time::clock_gettime(rustix::time::ClockId::Monotonic);
    let seconds = u64::try_from(monotonic.tv_sec).expect("a monotonic clock counts up from 0");
    let nanoseconds = u64::try_from(monotonic.tv_nsec).expect("a part of a second is not negative");
    Stamp {
        wall_ns: u64::try_from(wall.as_nanos()).expect("a year before 2554"),
        monotonic_ns: seconds * 1_000_000_000 + nanoseconds,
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
        identity: Identity::AtReceipt { host, boot, binary },
    })
}

/// The host's own name for itself, and for the boot it is in.
#[cfg(target_os = "macos")]
fn host_and_boot() -> io::Result<(String, String)> {
    Ok((sysctl("kern.uuid")?, sysctl("kern.bootsessionuuid")?))
}

#[cfg(target_os = "macos")]
fn sysctl(name: &str) -> io::Result<String> {
    let output = std::process::Command::new("/usr/sbin/sysctl")
        .args(["-n", name])
        .output()?;
    let value = String::from_utf8(output.stdout)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
    let value = value.trim();
    if !output.status.success() || value.is_empty() {
        return Err(io::Error::other(format!("sysctl gives no {name}")));
    }
    Ok(value.to_owned())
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
