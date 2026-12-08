//! The leaf: an act's bytes enter the wire under a gate.
//!
//! An act's bytes leave only under a gate ([`tape::gate::Gate`]): a one-use right the custodian
//! makes from the tie it appended and synced and its fold's verdict on that tie at its place. A
//! transport takes the gate with the unit it prepared, its bytes built and signed and its
//! connection ready, so every wait comes before the gate is asked. Then, in this order and with
//! nothing between that can wait, it reads the clock (`r1`), asks the gate's permission at that
//! reading, and on permission enters the write at once. When the write and its flush return, it
//! reads the clock again (`r2`), and records the sent unit's parts stamped `r1` and its end stamped
//! `r2`: the tape encloses the write's entry between the two readings.
//!
//! A gate is spent once, by one of its two uses: the permission, which goes back to the right's
//! maker with the readings for its record of the attempt; or the right withheld, by the gate at
//! its reading, or by a transport that cannot enter the write.

use std::io;

use tape::gate::Gate;
use tape::receipt::Shut;
use tape::record::{Seq, Stamp, Why};

use crate::recording::Recording;

/// An act whose write was entered.
#[derive(Debug)]
pub struct Attempted<P> {
    /// The gate's permission.
    pub permit: P,
    /// The reading the permission was given at. The sent unit's parts are stamped with it.
    pub r1: Stamp,
    /// How the write went.
    pub write: Write,
    /// The record of the sent unit's first frame, or how the tape refused it. The act was
    /// attempted either way.
    pub recorded: Result<Seq, Shut>,
}

/// How an entered write went.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Write {
    /// The write and its flush returned; `r2` was read after them and stamps the unit's end.
    Whole { r2: Stamp },
    /// The write failed after it was entered, in the transport's words. The sent unit's parts
    /// are on the tape with no end, and the stream ended for it.
    Failed { reason: String },
}

/// An act whose write was not entered: its right, withheld.
#[derive(Debug)]
pub enum NotEntered<W> {
    /// The gate withheld the right at its reading.
    Refused { withheld: W, reading: Stamp },
    /// The transport could not enter the write, and withheld the right, in its words.
    Unready { withheld: W, reason: String },
}

/// What a transport did with an act and its gate.
pub type Sent<P, W> = Result<Attempted<P>, NotEntered<W>>;

/// The right withheld by a transport that cannot enter the write, in its words.
pub(crate) fn unready<G: Gate>(gate: G, reason: impl Into<String>) -> NotEntered<G::Withheld> {
    let reason = reason.into();
    NotEntered::Unready {
        withheld: gate.withhold(reason.clone()),
        reason,
    }
}

/// The frames a sent unit is recorded as: the kind of its parts, and its end's kind and bytes.
pub(crate) struct Unit {
    pub(crate) part: u8,
    pub(crate) end: u8,
    pub(crate) end_bytes: Vec<u8>,
}

/// Enter the write of a prepared unit under the gate and record it: read `r1`, ask, write at
/// once, read `r2`, then hand the tape the unit's `tape` bytes as parts at `r1` and its end at
/// `r2`. A write that fails after entry records the parts alone, and the stream ends for it.
pub(crate) fn attempt<G: Gate>(
    gate: G,
    recording: &mut Recording,
    unit: Unit,
    tape: &[u8],
    write: impl FnOnce() -> io::Result<()>,
) -> Sent<G::Permit, G::Withheld> {
    let r1 = recording.now();
    let permit = match gate.permit(r1) {
        Ok(permit) => permit,
        Err(withheld) => {
            return Err(NotEntered::Refused {
                withheld,
                reading: r1,
            })
        }
    };
    let written = write();
    let r2 = recording.now();
    let parts = recording.sent_parts(unit.part, tape, r1);
    match written {
        Ok(()) => {
            let recorded = parts.and_then(|first| {
                let end = recording.sent(unit.end, unit.end_bytes, r2)?;
                Ok(match first {
                    Some(first) => first,
                    None => end,
                })
            });
            Ok(Attempted {
                permit,
                r1,
                write: Write::Whole { r2 },
                recorded,
            })
        }
        Err(error) => {
            let reason = format!("the write failed after it was entered: {error}");
            let recorded = parts.and_then(|first| {
                let ended = recording.end_at(Why::Failed(reason.clone()), r2)?;
                Ok(match first {
                    Some(first) => first,
                    None => ended,
                })
            });
            Ok(Attempted {
                permit,
                r1,
                write: Write::Failed { reason },
                recorded,
            })
        }
    }
}
