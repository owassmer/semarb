#![forbid(unsafe_code)]

//! A door into the kernel that holds a socket and decides: the three edges the crate-graph
//! audit refuses of it.

pub use latent::read;
pub use proposer::proposed;
pub use wire::send;
