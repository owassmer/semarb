#![forbid(unsafe_code)]

/// Deliberate failing gate control (`2026-12-07-lcf-kernel-spec.md` §6.1):
/// calls `std::time::SystemTime::now()`, which MUST fail to build for `--target aarch64-unknown-none`,
/// proving the gate's no-OS check catches any `std` / OS clock leak into `exact`.
pub fn os_clock_leak() -> u64 {
    match std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) {
        Ok(d) => d.as_secs(),
        Err(_) => 0,
    }
}
