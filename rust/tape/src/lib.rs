//! The tape: fast append-only zstd-compressed store of what arrived and what was sent.
//!
//! Real physics kept at full rigor:
//! - Monotonic continuous host clock (`CLOCK_MONOTONIC_RAW` on macOS, `CLOCK_BOOTTIME` on Linux).
//! - Zstd frame compression with built-in `xxHash64` content checksums and clean crash-tail recovery.
//! - Atomic `F_FULLFSYNC` (`flush_drive`) write-ahead commit before any money-moving order leaves the
//!   wire, plus bounded segment rotation so long-running capture never exhausts disk.
//! - Live in-process feed and mode-0600 Unix-socket submission boundary between `desk` and `capture`.

pub mod clock;
pub mod record;
pub mod segment;
pub mod store;
pub mod submission;
