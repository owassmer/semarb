#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
use alloc::vec::Vec;

/// Deliberate failing gate control: calls `Vec::pop`, which forces Aeneas to emit
/// `*External_Template.lean` (`alloc.vec.Vec.pop` and `core.mem.maybe_uninit.MaybeUninit`),
/// proving the gate's zero-template and positive-allowlist checks fail for the stated reason.
pub fn pop_last(mut xs: Vec<u64>) -> Option<u64> {
    xs.pop()
}
