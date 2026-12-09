//! The sink: the custodian's side of an act, from its tie to what became of its write.
//!
//! The custodian enters the write of an act's bytes only under a right, and the right is made
//! here of two things and nothing else: the witness that a tie is with the drive
//! (`tape::receipt::Synced`), which only the live appender makes and which is bound to its tape and
//! its record; and the custodian's own fold of its tape, which has taken that record and keeps the
//! act tied at its place, eligible. The right is that act as the view keeps it, and nothing a
//! caller names beside it: its frame, the origin and channel it goes to, the key it goes under,
//! the connection of the channel's it goes on, and its deadline, judged on the clock of the run
//! that wrote the tie. That run is the receipt's
//! own, since a witness is of a record the receipt's writer handed over, and the kernel counts a
//! use only from the run that tied the act. A tape read again holds no witness, so replay never
//! makes a right.
//!
//! The right is a [`Gate`], spent by value by one of its uses, bound to its act ([`Bound`]): a
//! transport takes the right alone and writes the act it carries for its own stream, so no unit
//! reaches the wire but the one the tie made eligible. The transport reads its clock after its
//! last wait (`r1`) and asks: the right permits the write where `r1` is within the deadline, on
//! the deadline's clock, and withholds it otherwise. Or the transport finds it cannot enter the
//! write, and withholds the right with its reason. Or the custodian spends it without asking any
//! transport, where the act is outside what its run carries. Whatever comes back is the
//! custodian's statement of the use, in the kernel's own form as bytes (`statement`), to state on
//! its channel: the attempt, with the stream the act's bytes went on, `r1`, and the reading after
//! the write returned or why it failed; or the withhold, late at `r1`, the transport unready, or
//! out of the run's scope.

use std::fmt;

use codec::encode::{Bound, Connection as Via};
use exact::evidence::BootClock;
use exact::instruct::{
    custody_to, within, Attempt, Connection, Custody, Deadline, Holding, Opening, Returned,
    Standing, Tie, Why, Withhold, Word,
};
use exact::name::Scoped;
use exact::num::{Cmp, Mag};
use exact::opt::Opt;
use exact::schema::Digest;
use exact::text::Text;
use exact::tree::Node;
use tape::directory::Grade;
use tape::gate::Gate;
use tape::receipt::{Reading, Synced};
use tape::record::{Stamp, StreamId};

use crate::door::clock_of;
use crate::fold::Own;
use crate::statement;

/// The custodian's statement that an act goes under a key of the venue's, where the act has one:
/// what the custodian syncs before any byte of the act leaves.
pub fn tie(instruction: Digest, key: Opt<Scoped>) -> Vec<u8> {
    stated(Custody::Tie {
        tie: Tie { instruction, key },
    })
}

/// The custodian's statement that its run carries acts to an origin, under one of its keys, named
/// by the key's public identifier, or under none: what a run states of every scope it carries,
/// public ones included, before it ties any act.
pub fn holding(origin: &str, credential: Option<&str>) -> Vec<u8> {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    stated(Custody::Holding {
        holding: Holding {
            origin: text(origin),
            credential: match credential {
                Some(key) => Opt::Some { value: text(key) },
                None => Opt::None,
            },
        },
    })
}

/// The custodian's statement that its run opens a connection to a flow of an origin's: the origin
/// and the channel, the server it goes to, by the host and port it connects to, and its ordinal
/// among the run's connections to that server on the channel. What a run states of each connection
/// it opens, before any act on it.
pub fn opening(origin: &str, channel: &str, server: &str, ordinal: u64) -> Vec<u8> {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    stated(Custody::Opening {
        opening: Opening {
            origin: text(origin),
            channel: text(channel),
            connection: Connection {
                server: text(server),
                ordinal: Mag::from_u64(ordinal),
            },
        },
    })
}

/// The custodian's statement of the word its run was started on to act: what a run that may act
/// states once, at its beginning, beside its holdings and before it ties any act.
pub fn word(word: Word) -> Vec<u8> {
    stated(Custody::Word { word })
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

/// The right to enter the write of one act's bytes, spent by one use, and the act it is the right
/// of, as the custodian's own view keeps it.
pub struct Right {
    /// The witness that the act's tie is with the drive. It goes with the right, and binds every
    /// reading the right judges to the tie's own tape and run.
    tie: Synced,
    instruction: Digest,
    deadline: Deadline,
    /// The clock of the run that wrote the tie, on which the deadline is judged.
    clock: BootClock,
    /// The act's frame, in the grammar of what the desk sends on its channel.
    act: Node,
    grammar: codec::Grammar,
    origin: String,
    channel: String,
    credential: Option<String>,
    /// The connection the act goes on: the server, by the host and port it connects to, and the
    /// connection's ordinal there.
    server: String,
    ordinal: u64,
    /// Whether the act's effect outlives its sending, as the terms said at its record: such an act
    /// goes only under a holding the run's word names.
    lasting: bool,
}

/// Why a witness gives no right.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NoRight {
    /// The witness is of another tape than the receipt's.
    NotWitnessed,
    /// The fold has not yet taken the record the witness is of. The right is made once it has.
    NotYetTaken,
    /// The view keeps no act as tied by the record at the witness's place.
    NotTied,
    /// The act tied there is not eligible: its tie came past its deadline, or its right was used.
    NotEligible,
    /// The view keeps the act as tied by another run than the receipt's: the fold is not of the
    /// receipt's tape.
    NotThisRun,
    /// The fold's catalog describes nothing the desk sends on the act's channel: its door and its
    /// view were not made of one catalog.
    NotDescribed,
    /// The act names a connection no run opens: its ordinal is wider than a word.
    NoSuchConnection,
    /// The act's effect outlives its sending, and its tie is with the drive only past the death of
    /// the process: a crash of the host could lose the commitment while the order stands at the
    /// venue.
    NotWithTheDrive,
}

impl fmt::Display for NoRight {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NoRight::NotWitnessed => write!(f, "the witness is of another tape than the receipt's"),
            NoRight::NotYetTaken => {
                write!(f, "the fold has not yet taken the record the witness is of")
            }
            NoRight::NotTied => write!(
                f,
                "the view keeps no act as tied by the record at the witness's place"
            ),
            NoRight::NotEligible => write!(f, "the act tied there is not eligible"),
            NoRight::NotThisRun => write!(f, "the act tied there was tied by another run"),
            NoRight::NotDescribed => write!(
                f,
                "the fold's catalog describes nothing the desk sends on the act's channel"
            ),
            NoRight::NoSuchConnection => write!(
                f,
                "the act names a connection whose ordinal is wider than a word"
            ),
            NoRight::NotWithTheDrive => write!(
                f,
                "the act's effect outlives its sending and its tie is not with the drive itself"
            ),
        }
    }
}

impl std::error::Error for NoRight {}

/// A witness that made no right, given back with why: the witness is the custodian's only way to
/// the right, so a fold that has not yet taken its tie makes the right once it has.
pub struct Unmade {
    pub why: NoRight,
    pub witness: Synced,
}

impl fmt::Debug for Unmade {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Unmade")
            .field("why", &self.why)
            .finish_non_exhaustive()
    }
}

/// No right, for this reason, and the witness back.
fn unmade(why: NoRight, witness: Synced) -> Result<Right, Unmade> {
    Err(Unmade { why, witness })
}

/// Whether a tie at this grade is durable enough for its act: an act whose effect outlives its
/// sending needs its tie with the drive itself, so no crash of the host loses the commitment of
/// an order the venue may hold; any other act needs it only past the death of the process.
fn durable_enough(lasting: bool, grade: Grade) -> bool {
    match grade {
        Grade::Drive => true,
        Grade::Process => !lasting,
    }
}

/// A name the kernel holds as bytes, as the text it is: a name that is not text names nothing the
/// catalog describes.
fn utf8(text: &Text) -> Result<String, NoRight> {
    String::from_utf8(text.bytes().to_vec()).map_err(|_| NoRight::NotDescribed)
}

impl Right {
    /// The right to send the act a synced tie made eligible, made of the witness and the fold of
    /// the custodian's own tape alone ([`Own`]), which holds its tape's way in and its fold
    /// together, so no fold of another tape can meet this tape's witness: where `tie` witnesses a
    /// record of that tape, the fold has taken that record, and its view keeps the act tied at
    /// that place as eligible. The right carries that act as the view keeps it, with the grammar
    /// the fold's catalog describes its channel's sent units in, and its deadline is judged on the
    /// clock of the tape's own run, which wrote the tie.
    ///
    /// A fold given beside a way in, which could be of another tape, makes no right:
    ///
    /// ```compile_fail
    /// fn right(witness: tape::receipt::Synced, fold: &intake::fold::Fold) {
    ///     let _ = intake::sink::Right::of(witness, fold);
    /// }
    /// ```
    ///
    /// The fold of the tape's own writer does:
    ///
    /// ```no_run
    /// fn right(witness: tape::receipt::Synced, own: &intake::fold::Own) {
    ///     let _ = intake::sink::Right::of(witness, own);
    /// }
    /// ```
    pub fn of(tie: Synced, own: &Own) -> Result<Right, Unmade> {
        let (receipt, fold) = (own.receipt(), own.fold());
        let record = tie.record();
        if !tie.witnesses(receipt, record) {
            return unmade(NoRight::NotWitnessed, tie);
        }
        let view = fold.view();
        let place = Mag::from_u64(record.0);
        match place.compare(view.next()) {
            Cmp::Less => {}
            Cmp::Equal | Cmp::Greater => return unmade(NoRight::NotYetTaken, tie),
        }
        let Some(instruction) = view.tied_at(&place) else {
            return unmade(NoRight::NotTied, tie);
        };
        let Some(entry) = view.act(&instruction) else {
            return unmade(NoRight::NotTied, tie);
        };
        if entry.standing() != Standing::Eligible {
            return unmade(NoRight::NotEligible, tie);
        }
        if !durable_enough(entry.lasting(), tie.grade()) {
            return unmade(NoRight::NotWithTheDrive, tie);
        }
        // A witness is of a record its receipt's own run handed over, so of the custodian's own
        // fold of its own tape this holds by construction; it refuses a fold of another tape.
        let tied_by_this_run = match entry.tied() {
            Opt::Some { value } => value.run == Mag::from_u64(receipt.run().0 .0),
            Opt::None => false,
        };
        if !tied_by_this_run {
            return unmade(NoRight::NotThisRun, tie);
        }
        let act = entry.act();
        let named = utf8(&act.origin).and_then(|origin| {
            let channel = utf8(&act.channel)?;
            let credential = match &act.credential {
                Opt::Some { value } => Some(utf8(value)?),
                Opt::None => None,
            };
            let server = utf8(&act.connection.server)?;
            let ordinal = match act.connection.ordinal {
                Mag::Small { value } => value,
                Mag::Wide { limbs: _ } => return Err(NoRight::NoSuchConnection),
            };
            Ok((origin, channel, credential, server, ordinal))
        });
        let (origin, channel, credential, server, ordinal) = match named {
            Ok(named) => named,
            Err(why) => return unmade(why, tie),
        };
        let Some(grammar) = fold.door().sent_grammar(&origin, &channel) else {
            return unmade(NoRight::NotDescribed, tie);
        };
        Ok(Right {
            tie,
            instruction,
            deadline: entry.deadline().clone(),
            clock: clock_of(receipt.writer()),
            act: act.frame.clone(),
            grammar: grammar.clone(),
            origin,
            channel,
            credential,
            server,
            ordinal,
            lasting: entry.lasting(),
        })
    }

    /// The act's identity: the SHA-256 of the bytes of the instruction that asked for it.
    pub fn instruction(&self) -> &Digest {
        &self.instruction
    }

    /// Whether the act's effect outlives its sending, as the terms said at its record: such an act
    /// goes only under a holding the word its run was started on names.
    pub fn lasting(&self) -> bool {
        self.lasting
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

impl Bound for Right {
    fn act(&self) -> &Node {
        &self.act
    }

    fn grammar(&self) -> &codec::Grammar {
        &self.grammar
    }

    fn origin(&self) -> &str {
        &self.origin
    }

    fn channel(&self) -> &str {
        &self.channel
    }

    fn credential(&self) -> Option<&str> {
        self.credential.as_deref()
    }

    fn connection(&self) -> Via<'_> {
        Via {
            server: &self.server,
            ordinal: self.ordinal,
        }
    }
}

impl Gate for Right {
    type Permit = Permitted;
    type Withheld = Withheld;

    /// The write is permitted where the reading was taken within a write entered on a stream of
    /// the tie's own tape and run, and is within the deadline: of the deadline's clock, which is
    /// the tying run's, and at or before its last reading. A reading of another tape's or run's
    /// stream withholds the right, since that stream's write would be no use of it.
    fn permit(self, taken: Reading<'_>) -> Result<Permitted, Withheld> {
        let at = taken.stamp();
        if !taken.is_of(&self.tie) {
            return Err(Withheld::Unready {
                instruction: self.instruction,
                reason: "the write's stream is of another tape or run than the tie".to_owned(),
            });
        }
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

#[cfg(test)]
mod tests {
    use tape::directory::Grade;

    use super::durable_enough;

    /// A tie is durable enough for its act at the drive's grade whatever the act, and at the
    /// process's only where the act's effect ends with its sending: an act whose effect outlives its
    /// sending needs its commitment kept through a crash of the host, since the venue may hold its
    /// order after one.
    #[test]
    fn an_act_that_outlives_its_sending_needs_its_tie_with_the_drive() {
        assert!(durable_enough(false, Grade::Process));
        assert!(durable_enough(false, Grade::Drive));
        assert!(durable_enough(true, Grade::Drive));
        assert!(
            !durable_enough(true, Grade::Process),
            "a lasting act's tie at the process's grade was durable enough for its right"
        );
    }
}
