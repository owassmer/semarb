//! The proved crate.
//!
//! Every function here is translated by Charon and Aeneas into a Lean model, and Lean proves that
//! model equal to the specification in `lean/SemArb/World/`. A law has no failure case, and no
//! public function has a precondition its argument types do not carry.
//!
//! What the crate may not call or name is in `Cargo.toml` (lints) and `clippy.toml` (methods and
//! types), each entry with what it would let through.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod amount;
pub mod authority;
pub mod certificate;
pub mod fees;
pub mod funding;
pub mod name;
pub mod num;
