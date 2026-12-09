//! The leaf: an act's bytes enter the wire under a gate.
//!
//! An act's bytes leave only under a gate ([`tape::gate::Gate`]): a one-use right the custodian
//! makes from the tie it appended and synced and its own fold of its tape, bound to the act the
//! tie made eligible ([`codec::encode::Bound`]). A transport takes the right alone. It refuses an
//! act that is not its connection's to carry, then writes the act for its own stream with
//! [`codec::encode`], its bytes built and signed and its connection ready, so every wait comes
//! before the gate is asked and no unit reaches the wire but the right's own. Then, in this order
//! and with nothing between that can wait, it enters the write on its stream, which the run does
//! not stop while the entry is held, reads the run's clock within that entry (`r1`), asks the
//! gate's permission at that reading, and on permission writes at once. When the write and its
//! flush return, it reads the clock again (`r2`), records the sent unit's parts stamped `r1` and its
//! end stamped `r2`, and leaves the entry: the tape encloses the write between the two readings,
//! and the run's stop comes after both.
//!
//! A gate is spent once, by one of its two uses: the permission, which goes back to the right's
//! maker with the readings for its record of the attempt; or the right withheld, by the gate at
//! its reading, or by a transport that cannot enter the write.
//!
//! A gate that is bound to no act reaches no transport, so no caller can pair a right with bytes
//! of its own or another act's: every send takes the right alone, and writes the act it is of.
//!
//! ```compile_fail,E0277
//! use tape::gate::Gate;
//! use tape::receipt::Reading;
//!
//! struct Unbound;
//!
//! impl Gate for Unbound {
//!     type Permit = ();
//!     type Withheld = ();
//!     fn permit(self, _reading: Reading<'_>) -> Result<(), ()> {
//!         Ok(())
//!     }
//!     fn withhold(self, _reason: String) {}
//! }
//!
//! fn send(connection: &mut wire::ws::Connection) {
//!     let _ = connection.send(Unbound);
//! }
//! ```
//!
//! The same gate bound to an act is sent:
//!
//! ```no_run
//! use codec::encode::{Bound, Connection};
//! use codec::tree::Node;
//! use tape::gate::Gate;
//! use tape::receipt::Reading;
//!
//! struct Right(Node, codec::Grammar);
//!
//! impl Gate for Right {
//!     type Permit = ();
//!     type Withheld = ();
//!     fn permit(self, _reading: Reading<'_>) -> Result<(), ()> {
//!         Ok(())
//!     }
//!     fn withhold(self, _reason: String) {}
//! }
//!
//! impl Bound for Right {
//!     fn act(&self) -> &Node {
//!         &self.0
//!     }
//!     fn grammar(&self) -> &codec::Grammar {
//!         &self.1
//!     }
//!     fn origin(&self) -> &str {
//!         "kalshi"
//!     }
//!     fn channel(&self) -> &str {
//!         "ws/v2"
//!     }
//!     fn credential(&self) -> Option<&str> {
//!         None
//!     }
//!     fn connection(&self) -> Connection<'_> {
//!         Connection {
//!             server: "external-api-ws.kalshi.com:443",
//!             ordinal: 0,
//!         }
//!     }
//! }
//!
//! fn send(connection: &mut wire::ws::Connection) {
//!     let _ = connection.send(Right(Node::Null, codec::Grammar::named("kalshi/trade-api/ws/v2")));
//! }
//! ```

use std::io;

use codec::encode::Bound;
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
    /// The transport could not enter the write, and withheld the right, which holds its words.
    Unready { withheld: W },
}

/// What a transport did with an act and its gate.
pub type Sent<P, W> = Result<Attempted<P>, NotEntered<W>>;

/// The right withheld by a transport that cannot enter the write, in its words, which the
/// withheld right holds.
pub(crate) fn unready<G: Gate>(gate: G, reason: impl Into<String>) -> NotEntered<G::Withheld> {
    NotEntered::Unready {
        withheld: gate.withhold(reason.into()),
    }
}

/// Why an act is not a connection's to carry, where it is not: it is to another origin, goes on
/// another channel, or names another of the run's connections, than the connection's stream was
/// opened for.
pub(crate) fn not_of<R: Bound>(
    right: &R,
    origin: &str,
    channel: &str,
    endpoint: &str,
    ordinal: u64,
) -> Option<String> {
    let named = right.connection();
    if right.origin() == origin
        && right.channel() == channel
        && named.server == endpoint
        && named.ordinal == ordinal
    {
        return None;
    }
    Some(format!(
        "the act is to {} on {} by connection {} to {}, and this connection is to {origin} on \
         {channel}, connection {ordinal} to {endpoint}",
        right.origin(),
        right.channel(),
        named.ordinal,
        named.server
    ))
}

/// The frames a sent unit is recorded as: the kind of its parts, and its end's kind and bytes.
pub(crate) struct Unit {
    pub(crate) part: u8,
    pub(crate) end: u8,
    pub(crate) end_bytes: Vec<u8>,
}

/// Enter the write of a prepared unit under the gate and record it: enter the write on the
/// stream, which the run does not stop while it is held, read `r1` within that entry, ask, write
/// at once, read `r2`, then hand the tape the unit's `tape` bytes as parts at `r1` and its end at
/// `r2`, and leave the entry. A write the run takes no more is withheld before `r1` is read. A
/// write that fails after entry records the parts alone, and the stream ends for it.
pub(crate) fn attempt<G: Gate>(
    gate: G,
    recording: &mut Recording,
    unit: Unit,
    tape: &[u8],
    write: impl FnOnce() -> io::Result<()>,
) -> Sent<G::Permit, G::Withheld> {
    let entered = match recording.enter() {
        Ok(entered) => entered,
        Err(shut) => return Err(unready(gate, format!("the tape takes no write: {shut}"))),
    };
    let reading = entered.read();
    let r1 = reading.stamp();
    let permit = match gate.permit(reading) {
        Ok(permit) => permit,
        Err(withheld) => {
            return Err(NotEntered::Refused {
                withheld,
                reading: r1,
            })
        }
    };
    let written = write();
    let r2 = entered.read().stamp();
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
