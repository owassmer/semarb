//! The sink: the custodian's side of an act, from its tie to what became of its write.
//!
//! The custodian enters the write of an act's bytes only under a right, and the right is made
//! here of three things and nothing else: the witness that the act's tie is with the drive
//! (`tape::receipt::Synced`), which only the live appender makes and which is bound to its tape and
//! its record; the custodian's own fold's verdict on that very record, that the tie made the act
//! eligible by a deadline; and the clock of the run that wrote the tie, on which the deadline is
//! judged. A tape read again holds no witness, so replay never makes a right; and since the
//! witness is the tying run's, so is the right, as the kernel counts a use only from the run that
//! tied the act.
//!
//! The right is a [`Gate`], spent by value by one of its uses. The transport reads its clock after
//! its last wait (`r1`) and asks: the right permits the write where `r1` is within the deadline, on
//! the deadline's clock, and withholds it otherwise. Or the transport finds it cannot enter the
//! write, and withholds the right with its reason. Or the custodian spends it without asking any
//! transport, where the act is outside what its run carries. Whatever comes back is the
//! custodian's statement of the use, in the kernel's own form as bytes (`statement`), to state on
//! its channel: the attempt, with the stream the act's bytes went on, `r1`, and the reading after
//! the write returned or why it failed; or the withhold, late at `r1`, the transport unready, or
//! out of the run's scope.

use std::fmt;

use exact::evidence::BootClock;
use exact::instruct::{
    custody_to, within, Attempt, Custody, Deadline, Returned, Tie, Why, Withhold,
};
use exact::name::Scoped;
use exact::num::Mag;
use exact::opt::Opt;
use exact::schema::Digest;
use exact::text::Text;
use exact::view::{Gave, Verdict};
use tape::directory::Delivered;
use tape::gate::Gate;
use tape::receipt::{Receipt, Synced};
use tape::record::{Stamp, StreamId};

use crate::door::clock_of;
use crate::fold::Took;
use crate::statement;

/// The custodian's statement that an act goes under a key of the venue's, where the act has one:
/// what the custodian syncs before any byte of the act leaves.
pub fn tie(instruction: Digest, key: Opt<Scoped>) -> Vec<u8> {
    stated(Custody::Tie {
        tie: Tie { instruction, key },
    })
}

/// The custodian's statement, as bytes.
fn stated(custody: Custody) -> Vec<u8> {
    statement::bytes_of(&custody_to(&custody))
}

/// The custodian's statement that no byte of an act left, and why.
fn withheld(instruction: Digest, why: Why) -> Vec<u8> {
    stated(Custody::Withhold {
        withhold: Withhold { instruction, why },
    })
}

/// A reading of the run's monotonic clock, as the kernel holds it.
fn reading(at: Stamp) -> Mag {
    Mag::from_u64(at.monotonic_ns)
}

/// An instruction's identity, written out.
fn hex(instruction: &Digest) -> String {
    instruction
        .bytes()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

/// The right to enter the write of one act's bytes, spent by one use.
pub struct Right {
    /// The witness that the act's tie is with the drive. It goes with the right.
    _tie: Synced,
    instruction: Digest,
    deadline: Deadline,
    /// The clock of the run that wrote the tie, on which the deadline is judged.
    clock: BootClock,
}

/// Why a tie gives no right.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NoRight {
    /// The witness is not of this record of the receipt's tape.
    NotWitnessed,
    /// The fold did not take the record as a tie that made its act eligible.
    NotEligible,
}

impl fmt::Display for NoRight {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NoRight::NotWitnessed => {
                write!(f, "the witness is not of this record of the receipt's tape")
            }
            NoRight::NotEligible => {
                write!(
                    f,
                    "the fold did not take the record as a tie that made its act eligible"
                )
            }
        }
    }
}

impl std::error::Error for NoRight {}

impl Right {
    /// The right to send the act a tie names: where `tie` witnesses, on this receipt's tape, the
    /// very record `delivered` is, and the custodian's own fold took that record as a tie that made
    /// its act eligible. Its deadline is judged on the clock of the run that wrote the tie.
    pub fn of(
        tie: Synced,
        receipt: &Receipt,
        delivered: &Delivered,
        took: &Took,
    ) -> Result<Right, NoRight> {
        if !tie.witnesses(receipt, delivered.record.seq) {
            return Err(NoRight::NotWitnessed);
        }
        let Took::Gave {
            gave:
                Gave::Tied {
                    tie: stated,
                    verdict: Verdict::Eligible { deadline },
                },
            ..
        } = took
        else {
            return Err(NoRight::NotEligible);
        };
        Ok(Right {
            _tie: tie,
            instruction: stated.instruction.clone(),
            deadline: deadline.clone(),
            clock: clock_of(&delivered.writer),
        })
    }

    /// Spend the right without asking any transport, where the act is outside what this run
    /// carries: the custodian's statement that no byte of it left.
    pub fn out_of_scope(self) -> Vec<u8> {
        withheld(self.instruction, Why::OutOfScope)
    }
}

/// A write the right permitted: the act, and the reading it was permitted at.
pub struct Permitted {
    instruction: Digest,
    before: Stamp,
}

impl fmt::Debug for Permitted {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Permitted")
            .field("instruction", &hex(&self.instruction))
            .field("before", &self.before)
            .finish()
    }
}

impl Permitted {
    /// The custodian's statement of the attempt, where the write and its flush returned: the
    /// stream the act's bytes went on, the reading the write was permitted at, and the reading
    /// taken after it returned.
    pub fn whole(self, stream: StreamId, after: Stamp) -> Vec<u8> {
        self.attempt(
            stream,
            Returned::Whole {
                after: reading(after),
            },
        )
    }

    /// The custodian's statement of the attempt, where the write failed after it was entered, in
    /// the transport's words: some of the act's bytes may have left.
    pub fn failed(self, stream: StreamId, reason: &str) -> Vec<u8> {
        self.attempt(
            stream,
            Returned::Failed {
                reason: Text::from_bytes(reason.as_bytes()),
            },
        )
    }

    fn attempt(self, stream: StreamId, returned: Returned) -> Vec<u8> {
        stated(Custody::Attempt {
            attempt: Attempt {
                instruction: self.instruction,
                stream: Mag::from_u64(stream.0 .0),
                before: reading(self.before),
                returned,
            },
        })
    }
}

/// A right spent without a write, and why no byte left.
pub enum Withheld {
    /// It was judged at this reading, which is past the deadline or of another clock.
    Late { instruction: Digest, before: Stamp },
    /// The transport could not enter the write, for this reason.
    Unready { instruction: Digest, reason: String },
}

impl fmt::Debug for Withheld {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Withheld::Late {
                instruction,
                before,
            } => f
                .debug_struct("Late")
                .field("instruction", &hex(instruction))
                .field("before", before)
                .finish(),
            Withheld::Unready {
                instruction,
                reason,
            } => f
                .debug_struct("Unready")
                .field("instruction", &hex(instruction))
                .field("reason", reason)
                .finish(),
        }
    }
}

impl Withheld {
    /// The custodian's statement that no byte of the act left, and why.
    pub fn statement(self) -> Vec<u8> {
        match self {
            Withheld::Late {
                instruction,
                before,
            } => withheld(
                instruction,
                Why::Late {
                    before: reading(before),
                },
            ),
            Withheld::Unready {
                instruction,
                reason,
            } => withheld(
                instruction,
                Why::Unready {
                    reason: Text::from_bytes(reason.as_bytes()),
                },
            ),
        }
    }
}

impl Gate for Right {
    type Permit = Permitted;
    type Withheld = Withheld;

    /// The write is permitted where the reading is within the deadline: of the deadline's clock,
    /// which is the tying run's, and at or before its last reading.
    fn permit(self, at: Stamp) -> Result<Permitted, Withheld> {
        if within(&self.deadline, &self.clock, &reading(at)) {
            Ok(Permitted {
                instruction: self.instruction,
                before: at,
            })
        } else {
            Err(Withheld::Late {
                instruction: self.instruction,
                before: at,
            })
        }
    }

    fn withhold(self, reason: String) -> Withheld {
        Withheld::Unready {
            instruction: self.instruction,
            reason,
        }
    }
}
