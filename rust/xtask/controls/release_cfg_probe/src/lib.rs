#![no_std]
#![forbid(unsafe_code)]

/// Release configuration gate control: returns `0` under debug assertions and `1` under release.
/// Both the shipped `--release` binary AND the Charon `-- --release` + Aeneas extracted Lean body
/// must agree on `1` (proving extraction matches the shipped release profile).
pub fn release_marker() -> u8 {
    if cfg!(debug_assertions) {
        0
    } else {
        1
    }
}
