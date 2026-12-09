//! The tape: the one store of what arrived and what was sent.
//!
//! Every byte the desk receives or sends is a record, kept exactly, with when and from where.
//! Every other table is a fold of the tape, and a decision is replayed as of a cut of it.
//!
//! - `record`: what the tape holds, what is live at a place of it, and the name of a cut.
//! - `encoding`: how the tape writes a number, a string and a digest as bytes.
//! - `segment`: one file of the tape, written and read.
//! - `directory`: the tape as a directory of segments: its one appender, and its reader, which
//!   delivers each record with the stream it is on and the writer whose clocks stamped it
//!   (`Delivered`).
//! - `receipt`: the one way a record enters the tape as it happens, from any thread; the feed of
//!   them; and a statement that is with the drive before an act's bytes leave (`Synced`).
//! - `gate`: the right to put an act's bytes on the wire, which the transport that writes spends
//!   in one of its two uses, an attempt or a withhold.
//! - `submission`: the statements other processes on the host hand the tape's one appender.
//! - `source`: what a process states of itself, the program it is, the source it was built from
//!   and every input it reads by at run time, so a read computed at a cut can be recomputed.
//! - `this_run`: what the process that writes the tape states of itself, and its clocks: the
//!   wall clock, and the host's continuous clock, which is never set and counts through sleep.

mod compressed;
pub mod directory;
pub mod encoding;
pub mod gate;
pub mod receipt;
pub mod record;
pub mod segment;
pub mod source;
pub mod submission;
pub mod this_run;
