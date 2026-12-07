//! The proved crate.
//!
//! Every function here is translated by Charon and Aeneas into a Lean model, and Lean proves that
//! model equal to the specification in `lean/SemArb/World/`. A law has no failure case, and no
//! public function has a precondition its argument types do not carry.
//!
//! A value of a type here is a thing that can exist. Where a type would admit a value that is
//! nothing (a zero with a sign, an index that points nowhere, a tree half built), the type is
//! changed until it does not, and no function is written to answer for such a value.
//!
//! What the crate may not call or name is in `Cargo.toml` (lints) and `clippy.toml` (methods and
//! types), each entry with what it would let through.
//!
//! No local of a function, and no field of a struct, bears the name of a module of this crate.
//! In the model Aeneas writes, a module is a namespace and a local of its name hides it, so
//! `shape.Instant` after a binder named `shape` is read as a field of that binder and Lean
//! refuses the model (measured at `c3c683e`, where a module `shape` held a field `shape`). The
//! check is Lean itself, run on the generated model before a commit.
//!
//! The kernel's types have no constructor outside the crate, so a claim about one that needs a
//! value of it is tested in a `#[cfg(test)]` module beside it. Those modules are the only code
//! here that sees `std`, and they are not part of what is built or extracted.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod amount;
pub mod decimal;
pub mod description;
pub mod fit;
pub mod history;
pub mod instant;
pub mod name;
pub mod num;
pub mod opt;
pub mod schema;
pub mod text;
pub mod tree;
pub mod unit;
