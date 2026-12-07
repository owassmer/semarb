//! What a writer may leave unsaid.
//!
//! An entry has parts its writer does not always state: the balance a posting left, the side a
//! print aggressed on, the deadline of a step. `Opt<T>` holds such a part: said, with its value,
//! or not said. Not said is a value of its own. It is not zero, not false and not empty, and
//! nothing reads it as one.
//!
//! It is `Option` under another name for one reason: a type that derives `Clone` and `PartialEq`
//! over a field of `Option` calls `Option`'s own, which Aeneas does not model
//! (nightly-2026.12.06). `Option` is still what a function returns.

/// A part of an entry: said, or not.
#[derive(Clone, PartialEq, Eq)]
pub enum Opt<T> {
    None,
    Some { value: T },
}
