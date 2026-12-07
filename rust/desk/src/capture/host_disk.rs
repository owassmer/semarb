//! Zero-`unsafe` host filesystem free-space checks (`statvfs`) for the disk floor guard
//! (`2026-12-07-capture.md` §§3.7, 3.9).

use std::io;
use std::path::Path;

use crate::capture::plan::DiskGuard;
use crate::capture::statements::{HostDiskDecision, HostReadingStatement};

/// Read available free bytes for unprivileged writers on the volume containing `path`.
pub fn available_bytes(path: &Path) -> io::Result<u64> {
    let stat = rustix::fs::statvfs(path).map_err(io::Error::from)?;
    let avail_blocks = stat.f_bavail;
    let frag_size = stat.f_frsize;
    avail_blocks
        .checked_mul(frag_size)
        .ok_or_else(|| io::Error::other("statvfs free bytes overflowed u64"))
}

/// Evaluate `guard` against the live volume free space at `path`, returning the exact
/// [`HostReadingStatement`] to record on `capture/host`.
pub fn check_disk_guard(path: &Path, guard: &DiskGuard) -> io::Result<HostReadingStatement> {
    let free_bytes = available_bytes(path)?;
    let threshold = guard
        .free_floor_bytes
        .checked_add(guard.margin_bytes)
        .ok_or_else(|| io::Error::other("disk guard floor + margin overflowed u64"))?;
    let decision = if free_bytes <= threshold {
        HostDiskDecision::StopNearFloor
    } else {
        HostDiskDecision::Continue
    };
    Ok(HostReadingStatement {
        volume_path: path.display().to_string(),
        free_bytes,
        floor_bytes: guard.free_floor_bytes,
        margin_bytes: guard.margin_bytes,
        decision,
    })
}
