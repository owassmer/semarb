//! The tape: fast append-only zstd-compressed store of what arrived and what was sent.
//!
//! Real physics kept at full rigor:
//! - Monotonic continuous host clock (`CLOCK_MONOTONIC_RAW` on macOS, `CLOCK_BOOTTIME` on Linux).
//! - Zstd frame compression with built-in `xxHash64` content checksums and atomic torn-tail recovery.
//! - Dual permanent (`ledger_XXXXXXXX.zst`) + rolling (`seg_XXXXXXXX.zst`) physical stores unified
//!   under one strict `Seq` timeline with durable dependency pinning, pre-prune promotion, SHA-256
//!   archival receipts (`retention.zst`), and zero unaccounted sequence gaps.
//! - Atomic `F_FULLFSYNC` (`flush_drive`) write-ahead commit before any money-moving order leaves the
//!   wire, plus bounded rolling segment rotation so long-running capture never exhausts disk without
//!   ever losing account inception history, custody WAL, or pinned evidence.
//! - Live in-process feed and mode-0600 Unix-socket submission boundary between `desk` and `capture`.

pub mod blob;
pub mod clock;
pub mod live;
pub mod columnar;
mod custody;
pub mod record;
pub mod retention;
pub mod segment;
pub mod sha256;
pub mod shm;
pub mod store;
pub mod submission;
