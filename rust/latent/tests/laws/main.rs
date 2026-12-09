//! The latent space's laws, on entries the kernel made.
//!
//! Each test states one law the state or a read is held to, and could fail. Where a law is that
//! something does not change, a control beside it changes the input in a way that matters and
//! sees the state or the read move.
//!
//! - `state`: what a step takes, and what the state holds after it.
//! - `read`: what a read gives, what it meets, and what it rests on.
//! - `acts`: what the desk's own records move, and what of them enters.

mod acts;
mod common;
mod entries;
mod read;
mod state;
