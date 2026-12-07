#![no_std]
#![forbid(unsafe_code)]

/// Deliberate failing gate control (Finding 2b): raw signed remainder `a % b`.
/// On `(i8::MIN, -1)` under release `overflow-checks = true`, Rust panics with remainder overflow,
/// whereas pinned Aeneas (`nightly-2026.12.06-7d2dc39`) models `I8.rem` as `ok 0#i8`.
/// The gate runs BOTH the release executable panic check AND the positive allowlist check (which
/// rejects `I8` / signed scalars from `exact` completely).
pub fn bad_rem(a: i8, b: i8) -> i8 {
    a % b
}
