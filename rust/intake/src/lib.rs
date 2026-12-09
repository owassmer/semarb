//! The one door into the kernel.
//!
//! Every record the tape's reader delivers passes through here once and comes out as what it
//! is. A frame of a flow the kernel reads becomes the one input the kernel takes,
//! `exact::evidence::Arrived`, and nothing else does. Both processes of the desk read their tape
//! through this door: the custodian, whose fold releases what it sends, and the desk, whose fold
//! decides. So replay and live are one reading of one tape.
//!
//! - `statement`: the kernel's own statements as bytes, the form in which the desk's
//!   instructions and the custodian's statements stand on the tape, and what an instruction is
//!   called by.
//! - `door`: each record passed as what it is, a tape with a channel nobody reads refused by
//!   name.
//! - `fold`: each record through the door, and each frame of a flow into the view: the one way
//!   both processes fold their tape.
//! - `count`: every record of a tape through the fold, filed under what it is.
//! - `sink`: the custodian's side of an act, from its tie to what became of its write: the right
//!   to enter the write, made only of the tie's witness and the fold's verdict on that record,
//!   and the custodian's statement of how it was used.

pub mod count;
pub mod door;
pub mod fold;
pub mod forecast;
pub mod recording;
pub mod sink;
pub mod statement;
