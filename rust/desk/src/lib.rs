//! Library modules of the `desk` binary (exposed for integration and acceptance tests).

// The recorder is its own crate, `capture`: the process that holds keys and sockets links
// nothing of the learned state. Its commands are the `capture` binary's.
pub use ::capture;
pub use ::capture::this_run;
pub mod dataset_commands;
