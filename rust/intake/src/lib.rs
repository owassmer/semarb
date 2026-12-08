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
//! - `count`: every record of a tape through the door and the kernel's fold, filed under what it
//!   is.

pub mod count;
pub mod door;
pub mod statement;
