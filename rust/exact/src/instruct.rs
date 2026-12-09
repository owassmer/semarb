//! The desk's acts: what an act is, its instruction, the law its claim rests on, and the
//! custodian's statements of what became of the act.
//!
//! ## An act
//!
//! An act is a frame the desk sends on a flow of an origin, under the credential the origin
//! authenticates it by, where it authenticates one, on one connection of the flow's (`Intent`). A
//! flow may be open more than once, to each server its origin serves it at and to one server more
//! than once, so that what the origin streams is carried on several connections at once; the act
//! names its connection by the server and by its ordinal among the run's connections to that
//! server on that flow, since a right is spent on one write. What the act is, the step of the
//! origin's protocol it asks for, is read from the frame by the row that describes what the desk
//! sends on that flow, the same way a frame the origin sends is read (`evidence::asks`). The desk
//! asserts nothing of what its act means, what it costs, or when it is over: its row says what it
//! asks, the origin's terms say what that costs and whether its effect outlives its sending.
//!
//! The places that carry the act's own coordinates are left out of its frame, and the row says
//! where they are and who fills them: the act's identity, which the custodian writes as it encodes
//! the unit where the protocol has a place for a key (an instruction cannot hold the digest of its
//! own bytes); the credential's token, which the signer writes; and the record, which framing
//! writes in the unit it reads back.
//!
//! An act holds no instant and no identity of its own: its identity is its instruction's.
//!
//! ## An instruction
//!
//! An instruction is the desk's own statement: this act, resting on this claim, to be committed
//! by this deadline, issued after that instruction of the desk's (its log is a chain, and the
//! first names none). It is called by the SHA-256 of its bytes on the tape, which the caller
//! supplies with the record (`evidence::Arrived`). So the same bytes observed again are the same
//! instruction, and any other bytes are another act, judged by the same law. No signature makes
//! it the desk's: on this host whatever can append to the desk's channel can read any key that
//! would sign it, so a signature would gate nothing the fold does not gate already. Nothing an
//! instruction says is believed: the fold judges it at its record (`view`).
//!
//! ## A claim
//!
//! A claim names the law whose hypotheses an instruction asserts of its act. The laws are a
//! family, each a theorem of `Query.lean`, `Statement.lean` or the modules beside them, and a member
//! is here once what it reads is something the view holds. Two are:
//!
//! - **information**: the step the act asks only informs, asking no change of state at the origin
//!   by the origin's own statement of the step, and the origin's terms in hand fix that it costs
//!   nothing. So no financial exposure of it remains once it is sent, and its use settles it.
//! - **funding**: the pool the act draws on covers, in the venue's own measure of buying power,
//!   every working order's reserve and the act's own worst debit however it fills
//!   (`FundingReserves.lean`, `reserves_funded`; realized by `funding::funded`). It reads the view's
//!   base and reserves, so the view judges it, not `admits`.
//!
//! Until a law is here, no instruction of an act that needs it is admitted.
//!
//! ## A deadline
//!
//! The deadline is the last reading of one clock at which the act may be committed, that is,
//! tied and durable. It is the instruction's statement of its own "now", so that an act decided
//! on one book is never sent into another. The clock is one boot's clock of the host
//! (`BootClock`), which is never set and counts through sleep, so a reading is compared with the
//! deadline exactly, with no bound to widen it (`within`). The fold admits an instruction only
//! with its deadline on the clock its own record is stamped on.
//!
//! ## The custodian's statements
//!
//! The custodian, the one process that holds the venue's keys and sockets, states three things
//! of an act on a channel of its own (`Custody`):
//!
//! - **a tie**: the venue's key the act goes under, where the venue has one for it. The tape
//!   makes the tie durable before any of its bytes leave, and the fold judges it at its place:
//!   it makes the act eligible where the act awaits a tie and the tie's own reading is within
//!   the deadline, and otherwise spends it. Either way the act is never tied again, and it is
//!   bound to the run that wrote the tie and to the key (`TiedBy`).
//! - **an attempt**: the right to send an eligible act, used by entering the write. It names the
//!   stream the bytes went on, the reading the right was judged at, taken after the custodian's
//!   last wait (`before`), and what became of the write: whole, with the reading taken after the
//!   call returned, or failed, with why. `before` is the one check of the right: the commitment
//!   was durable before the right existed, and the right existed before `before` was read, so a
//!   `before` within the deadline bounds the commitment within it. For the same reason `before`
//!   is at or after the tie's own reading, so an attempt that states one before it is not the use
//!   the right permits. `before` and the reading after the call enclose entry, once the call has
//!   returned.
//! - **a withhold**: the right used without a write, and why: the readiness sample was past the
//!   deadline (which leaves whether the commitment was on time unsettled, unless something else
//!   evidences it); the transport could not enter the write; or the run carries no such act.
//!
//! The custodian also states each connection its run opens, before any act on it (`Opening`), as
//! it states each origin and key its run carries (`Holding`). A run opens connections as the world
//! needs them, not only at its beginning, so an act's connection counts where its tying run has
//! stated it before the act is used, and a right whose act names a connection its run has not
//! stated is used without a write.
//!
//! A run that may act states, once, at its beginning beside its holdings, the word it was started
//! on (`Word`): the principal's words as he said them, when and where he said them as the record of
//! that conversation states it, the most the acts under the word may lose (`Bound`), and the
//! holdings that may act under it. No principal signs anything, so this is the custodian's
//! statement of the word it was started on, kept on the tape. An act whose effect outlives its
//! sending is carried only under a holding its run's word names; a run that states no word carries
//! none, and a right to such an act is used without a write. The bound is the word's, not a run's:
//! every run under one word writes one tape, so the funding law reads the loss since the word, and
//! the worst case of everything the word's acts left open, from that tape.
//!
//! The right is the tying run's alone: it is made from the tie's durable witness, which is
//! linear and dies with that run. So the fold takes a use only from the run that wrote the tie. A
//! use stated by any other run is no evidence of what became of the tying run's write, and
//! changes nothing.
//!
//! An attempted act whose effect outlives its sending is open until the venue settles it: its
//! own log under the act's key. An act whose effect does not outlive its sending is settled by its
//! use. A withheld act's effect is closed. Neither reading bounds how long local entry takes,
//! which this host does not; an origin's own expiry bounds the event at the origin that its terms
//! govern, and nothing local.
//!
//! ## Where this differs from the Lean
//!
//! - `Query.lean`'s `Intent` holds what the act asks (`DeskEntry.requested`); here it holds the
//!   frame, and what it asks is read from the frame by its row where it is judged.
//! - `Query.lean`'s `Intent` names no connection. Here the act names the one it goes on, since a
//!   flow the custodian opens more than once is still one flow, and the right is spent on one
//!   write.
//! - `Act.lean`'s attempt carries `before` alone, which is all the lifecycle reads. The
//!   statement here also carries the stream and what became of the write, from which the act's
//!   outcome and the enclosure of its entry are read.
//! - `Act.lean`'s withhold carries no why: the lifecycle closes the act the same way whatever
//!   the why is. The why is for the desk's next act.
//!
//! ## The form of a statement
//!
//! These are the desk's own words, so their form is fixed here and not described by a row. A
//! product is an array of its parts in order. A sum is an array whose first part is a number
//! that says which, then that one's parts. A name is its registry and its code, two texts. A
//! digest is its 32 bytes as 64 lowercase hexadecimal digits. A natural number is its decimal
//! digits. A clock is its host, its boot and its name, three texts. An act's frame is the tree it
//! is. Each `..._to` gives a tree and its `..._from` reads it back, and the tests hold the two to
//! each other.

use alloc::vec::Vec;

use crate::decimal::digit;
use crate::description::Code;
use crate::evidence::BootClock;
use crate::history::DeskEntry;
use crate::instant::UtcInstant;
use crate::name::Scoped;
use crate::num::{Cmp, DivRem, Mag, PosMag, PosQ, Q};
use crate::opt::Opt;
use crate::schema::Digest;
use crate::terms::{StepEffect, Terms};
use crate::text::Text;
use crate::tree::Node;

/// One connection of a run's to a flow: the server it goes to, by its host as the channel's
/// servers state it, and its ordinal among the run's connections to that server on that flow,
/// counted from 0.
#[derive(Clone, PartialEq, Eq)]
pub struct Connection {
    pub server: Text,
    pub ordinal: Mag,
}

/// One act of the desk: a frame it sends on a flow of an origin, `origin` and `channel` as the
/// tape's `opened` states them, under the credential the origin authenticates it by (its public
/// identifier), where it authenticates one, on one connection of the flow's. The frame leaves out
/// every place that carries one of the act's coordinates.
#[derive(Clone, PartialEq, Eq)]
pub struct Intent {
    pub origin: Text,
    pub channel: Text,
    pub credential: Opt<Text>,
    pub connection: Connection,
    pub frame: Node,
}

/// What an instruction rests on: the law whose hypotheses it asserts of its act.
#[derive(Clone, PartialEq, Eq)]
pub enum Claim {
    /// The step the act asks only informs, asking no change of state at the origin, and the
    /// origin's terms in hand fix that it costs nothing.
    Informs,
    /// The pool the act draws on covers every working order's reserve and the act's own worst
    /// debit, in the venue's measure of buying power: Lean's `reserves_funded`.
    Funded,
}

fn both(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        false
    }
}

/// Whether the terms say a step only informs.
fn only_informs(effect: Opt<StepEffect>) -> bool {
    match effect {
        Opt::Some { value } => match value {
            StepEffect::Informs => true,
            StepEffect::Acts | StepEffect::Moves => false,
        },
        Opt::None => false,
    }
}

/// Whether a claim's law holds of what an act asks, under the terms in force. The funding law
/// reads the view's base and reserves besides, so it is not decided here: the view judges it.
pub fn admits(
    asked: &DeskEntry,
    claim: &Claim,
    terms_in_force: &Terms,
    credentialed: bool,
) -> bool {
    match claim {
        Claim::Funded => false,
        Claim::Informs => match asked {
            DeskEntry::Requested {
                protocol,
                step,
                interest: _,
                account: _,
                listing: _,
                side: _,
                fields,
                terms: _,
            } => {
                let informs = only_informs(terms_in_force.effect(protocol, step));
                let free = terms_in_force.charges_nothing(protocol, step, fields, credentialed);
                both(informs, free)
            }
        },
    }
}

/// Whether, by the terms in force, what an act asks leaves a financial exposure after its sending,
/// which the funding law carries until the origin settles it: every step does but one the terms say
/// only informs. Its reply, its draw on an allowance and what its read covers are other
/// consequences of the act, read by the laws that use them; this does not say them.
pub fn lasts(asked: &DeskEntry, terms_in_force: &Terms) -> bool {
    match asked {
        DeskEntry::Requested {
            protocol,
            step,
            interest: _,
            account: _,
            listing: _,
            side: _,
            fields: _,
            terms: _,
        } => !only_informs(terms_in_force.effect(protocol, step)),
    }
}

/// The last reading of one clock at which an act may be committed.
#[derive(Clone, PartialEq, Eq)]
pub struct Deadline {
    pub clock: BootClock,
    pub last: Mag,
}

/// Whether a reading of a clock is within a deadline: of the deadline's clock, and at or before
/// its last reading. A reading of another clock is not, since readings of two clocks are not
/// ordered.
pub fn within(deadline: &Deadline, clock: &BootClock, reading: &Mag) -> bool {
    let of_its_clock = *clock == deadline.clock;
    let by_its_last = match reading.compare(&deadline.last) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    };
    both(of_its_clock, by_its_last)
}

/// An instruction: the instruction of the desk's it was issued after, by its identity, where it
/// is not the first; the act; the claim it rests on; and the deadline by which the act may be
/// committed.
#[derive(Clone, PartialEq, Eq)]
pub struct Instruction {
    pub follows: Opt<Digest>,
    pub act: Intent,
    pub claim: Claim,
    pub deadline: Deadline,
}

/// Where an act the desk's log keeps stands: `Act.lean`'s `Standing`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Standing {
    /// Admitted at its record, and awaiting a tie.
    Admitted,
    /// Not admitted: its claim's law does not hold of what it asks.
    Refused,
    /// Spent by a tie whose reading was not within its deadline. Nothing was sent.
    Spent,
    /// Tied within its deadline. The custodian that holds the tie's durable witness may use the
    /// right to send it, once.
    Eligible,
    /// The right used by entering the write, of an act whose effect outlives its sending. Its
    /// effect is open until the venue settles it.
    Attempted,
    /// The right used without a write. Nothing was sent.
    Withheld,
    /// The right used by entering the write, of an act whose effect does not outlive its sending:
    /// its use settles it.
    Settled,
}

/// What a tie binds an act to: the run that wrote the tie, by the tape's name for it (the place
/// of the record that began the run); the venue's key the act goes under, where it has one; the
/// place of the tie's own record, which names the act among those tied, since an act is tied at
/// most once; and the tie's own reading, on the tying run's clock, after which the right's use is
/// read, since the tie was durable before the right existed.
#[derive(Clone, PartialEq, Eq)]
pub struct TiedBy {
    pub run: Mag,
    pub key: Opt<Scoped>,
    pub at: Mag,
    pub reading: Mag,
}

/// How an act's write went once its right was used by entering it: whole on a stream, at the
/// record that stated the use, or failed there.
#[derive(Clone, PartialEq, Eq)]
pub enum Wrote {
    Whole { stream: Mag, at: Mag },
    Failed { at: Mag },
}

/// The wait a reply states before its request is asked again, as RFC 9110 section 10.2.3's
/// Retry-After states one: none stated; a delay in seconds; an instant, which its date names; or
/// a field there in neither of its forms, which is a wait that cannot be read and never no wait.
#[derive(Clone, PartialEq, Eq)]
pub enum Wait {
    Unstated,
    Delay { seconds: Mag },
    Until { instant: UtcInstant },
    Unread,
}

/// The answer a reply gave to the request of an act: its status, the wait it states, and its
/// record. The status is about the request (RFC 9110 section 15): whether it was understood and
/// served. What the venue changed, or did not, only the venue's own statements say.
#[derive(Clone, PartialEq, Eq)]
pub struct Answered {
    pub status: Mag,
    pub wait: Wait,
    pub record: Mag,
}

/// What came back to an act's write: nothing yet; the reply's answer; or the end of the stream it
/// was written on, at that record, before any reply.
#[derive(Clone, PartialEq, Eq)]
pub enum Came {
    Awaited,
    Given { answered: Answered },
    StreamEnded { record: Mag },
}

/// An act as the desk's log keeps it: what it is; what it asks of its origin, as the fold read it
/// from the frame through its row at the instruction's record, once, where the row reads anything
/// of it; its deadline; where it stands; whether its effect outlives its sending; what its
/// admission reserved, the most it can take from its pool however it fills, where the funding law
/// admitted it; what its tie bound it to, where a tie reached it; how its write went, where its
/// right was used by a write; and what came back to that write.
pub struct Instructed {
    act: Intent,
    asks: Opt<DeskEntry>,
    deadline: Deadline,
    standing: Standing,
    lasting: bool,
    reserve: Opt<Q>,
    tied: Opt<TiedBy>,
    wrote: Opt<Wrote>,
    answer: Came,
}

impl Instructed {
    pub(crate) fn of(
        act: Intent,
        asks: Opt<DeskEntry>,
        deadline: Deadline,
        standing: Standing,
        lasting: bool,
        reserve: Opt<Q>,
    ) -> Instructed {
        Instructed {
            act,
            asks,
            deadline,
            standing,
            lasting,
            reserve,
            tied: Opt::None,
            wrote: Opt::None,
            answer: Came::Awaited,
        }
    }

    pub fn act(&self) -> &Intent {
        &self.act
    }

    /// How its write went, where its right was used by entering one.
    pub fn wrote(&self) -> &Opt<Wrote> {
        &self.wrote
    }

    /// What came back to its write.
    pub fn answer(&self) -> &Came {
        &self.answer
    }

    /// What its act asks of its origin, as read at the instruction's record: `History.lean`'s
    /// `DeskEntry`, which `Query.lean`'s `Intent` carries as `requested`. Not said where the act's
    /// frame is of no row that reads what it asks; such an act was refused.
    pub fn asks(&self) -> &Opt<DeskEntry> {
        &self.asks
    }

    pub fn deadline(&self) -> &Deadline {
        &self.deadline
    }

    pub fn standing(&self) -> Standing {
        self.standing
    }

    /// Whether what it asks leaves a financial exposure after its sending, as the terms said at its
    /// record (`lasts`).
    pub fn lasting(&self) -> bool {
        self.lasting
    }

    /// What its admission reserved: the most it can take from its pool however it fills, which
    /// counts against its pool's buying power and the word's bound while it is open. Not said where
    /// it was not admitted under the funding law.
    pub fn reserve(&self) -> &Opt<Q> {
        &self.reserve
    }

    /// The run that tied it and the key it goes under, where a tie reached it.
    pub fn tied(&self) -> &Opt<TiedBy> {
        &self.tied
    }

    /// The same act, standing so.
    pub(crate) fn standing_so(self, standing: Standing) -> Instructed {
        let Instructed {
            act,
            asks,
            deadline,
            standing: _,
            lasting,
            reserve,
            tied,
            wrote,
            answer,
        } = self;
        Instructed {
            act,
            asks,
            deadline,
            standing,
            lasting,
            reserve,
            tied,
            wrote,
            answer,
        }
    }

    /// The same act, standing so, bound by a tie.
    pub(crate) fn tied_so(self, standing: Standing, tied: TiedBy) -> Instructed {
        let Instructed {
            act,
            asks,
            deadline,
            standing: _,
            lasting,
            reserve,
            tied: _,
            wrote,
            answer,
        } = self;
        Instructed {
            act,
            asks,
            deadline,
            standing,
            lasting,
            reserve,
            tied: Opt::Some { value: tied },
            wrote,
            answer,
        }
    }

    /// The same act, standing so, its right used by entering a write that went so.
    pub(crate) fn wrote_so(self, standing: Standing, wrote: Wrote) -> Instructed {
        let Instructed {
            act,
            asks,
            deadline,
            standing: _,
            lasting,
            reserve,
            tied,
            wrote: _,
            answer,
        } = self;
        Instructed {
            act,
            asks,
            deadline,
            standing,
            lasting,
            reserve,
            tied,
            wrote: Opt::Some { value: wrote },
            answer,
        }
    }

    /// The same act, with what came back to its write.
    pub(crate) fn answered_so(self, answer: Came) -> Instructed {
        let Instructed {
            act,
            asks,
            deadline,
            standing,
            lasting,
            reserve,
            tied,
            wrote,
            answer: _,
        } = self;
        Instructed {
            act,
            asks,
            deadline,
            standing,
            lasting,
            reserve,
            tied,
            wrote,
            answer,
        }
    }

    /// Whether a run holds the right to send it: it is eligible, and that run tied it.
    pub(crate) fn right_of(&self, run: &Mag) -> bool {
        let eligible = self.standing == Standing::Eligible;
        let by_it = match &self.tied {
            Opt::Some { value } => value.run == *run,
            Opt::None => false,
        };
        both(eligible, by_it)
    }

    /// Whether the run that tied it is this one, where a tie reached it.
    pub(crate) fn tied_by(&self, run: &Opt<Mag>) -> bool {
        match &self.tied {
            Opt::Some { value } => match run {
                Opt::Some { value: current } => value.run == *current,
                Opt::None => false,
            },
            Opt::None => false,
        }
    }
}

/// The custodian's statement that an act goes under a key of the venue's: the instruction's
/// identity, and the key, where the venue has one for the act. A read has none.
#[derive(Clone, PartialEq, Eq)]
pub struct Tie {
    pub instruction: Digest,
    pub key: Opt<Scoped>,
}

/// What became of a write the custodian entered.
#[derive(Clone, PartialEq, Eq)]
pub enum Returned {
    /// The write returned whole, and this is the reading taken after it did.
    Whole { after: Mag },
    /// The write failed after it was entered, so some of its bytes may have left.
    Failed { reason: Text },
}

/// The custodian's record of the right to send an act used by entering the write: the
/// instruction's identity, the stream the bytes went on, the reading the right was judged at,
/// taken after the custodian's last wait, and what became of the write. Both readings are of
/// the clock of the record that carries them.
#[derive(Clone, PartialEq, Eq)]
pub struct Attempt {
    pub instruction: Digest,
    pub stream: Mag,
    pub before: Mag,
    pub returned: Returned,
}

/// Why the right to send an act was used without a write.
#[derive(Clone, PartialEq, Eq)]
pub enum Why {
    /// The readiness sample, the reading the right was judged at, of the clock of the record that
    /// carries it, was past the deadline. Whether the commitment itself was on time is not
    /// settled by this.
    Late { before: Mag },
    /// The transport could not enter the write: its stream had ended, or the connection that was
    /// to carry it failed.
    Unready { reason: Text },
    /// The custodian's run carries no act of this kind.
    OutOfScope,
}

/// The custodian's statement that the right to send an act was used without a write, and why.
#[derive(Clone, PartialEq, Eq)]
pub struct Withhold {
    pub instruction: Digest,
    pub why: Why,
}

/// The custodian's statement that the run that writes it carries acts to an origin: under a key it
/// holds, by the key's public identifier (the SHA-256 of its SubjectPublicKeyInfo in lowercase hex,
/// as framing gives a unit's credential), or under none, where the origin authenticates nothing. A
/// run states one for each origin and key it carries, at its beginning, and carries nothing it has
/// not stated.
#[derive(Clone, PartialEq, Eq)]
pub struct Holding {
    pub origin: Text,
    pub credential: Opt<Text>,
}

/// The custodian's statement that the run that writes it opens a connection to a flow of an
/// origin's: the origin and the channel, as the tape's `opened` states them, and the connection.
/// A run states each connection when it opens it, before any act on it, and carries no act on a
/// connection it has not stated.
#[derive(Clone, PartialEq, Eq)]
pub struct Opening {
    pub origin: Text,
    pub channel: Text,
    pub connection: Connection,
}

/// The most the acts under a word may lose, in one asset: the asset by its code, in the registry
/// the terms name assets in, and the amount, which is never zero, since a word that bounds the loss
/// at nothing admits nothing.
#[derive(Clone, PartialEq, Eq)]
pub struct Bound {
    pub asset: Code,
    pub loss: PosQ,
}

/// The word a run that may act was started on: the principal's words as he said them (`said`);
/// when he said them (`at`) and where (`given_in`), each as the record of that conversation states
/// it; the most the acts under the word may lose (`bound`); and the holdings that may act under it
/// (`acting`), each as the run states it among its holdings.
#[derive(Clone, PartialEq, Eq)]
pub struct Word {
    pub said: Text,
    pub at: Text,
    pub given_in: Text,
    pub bound: Bound,
    pub acting: Vec<Holding>,
}

/// What the custodian states of an act on its channel, or of what its run carries.
#[derive(Clone, PartialEq, Eq)]
pub enum Custody {
    Tie { tie: Tie },
    Attempt { attempt: Attempt },
    Withhold { withhold: Withhold },
    Holding { holding: Holding },
    Opening { opening: Opening },
    Word { word: Word },
}

// The form of a statement: reading a tree.

fn with_item(so_far: Vec<Node>, item: Node) -> Vec<Node> {
    let mut items = so_far;
    items.push(item);
    items
}

fn array(items: Vec<Node>) -> Node {
    Node::Array { items }
}

fn pair(first: Node, second: Node) -> Node {
    array(with_item(with_item(Vec::new(), first), second))
}

/// The items of an array.
fn items_of(node: &Node) -> Option<&[Node]> {
    match node {
        Node::Array { items } => Some(items),
        Node::Object { members: _ }
        | Node::Text { bytes: _ }
        | Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null => None,
    }
}

/// The items of an array of exactly this many.
fn exactly(node: &Node, count: usize) -> Option<&[Node]> {
    match items_of(node) {
        Some(items) => {
            if items.len() == count {
                Some(items)
            } else {
                None
            }
        }
        None => None,
    }
}

fn text_of(node: &Node) -> Option<&Text> {
    match node {
        Node::Text { bytes } => Some(bytes),
        Node::Object { members: _ }
        | Node::Array { items: _ }
        | Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null => None,
    }
}

fn held_text(node: &Node) -> Option<Text> {
    match text_of(node) {
        Some(held) => Some(held.clone()),
        None => None,
    }
}

fn number_bytes(node: &Node) -> Option<&[u8]> {
    match node {
        Node::Number { bytes } => Some(bytes.bytes()),
        Node::Object { members: _ }
        | Node::Array { items: _ }
        | Node::Text { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null => None,
    }
}

/// The natural number the decimal digits from `start` to the end of the bytes are, where
/// there is one digit at least and nothing else.
fn digits_from(bytes: &[u8], start: usize) -> Option<Mag> {
    let ten = Mag::from_u64(10);
    let mut value = Mag::zero();
    let mut i: usize = start;
    while i < bytes.len() {
        match digit(bytes[i]) {
            Some(d) => {
                value = value.mul(&ten).add(&Mag::from_u64(d.word));
                i += 1;
            }
            None => return None,
        }
    }
    if i > start {
        Some(value)
    } else {
        None
    }
}

fn natural_from(node: &Node) -> Option<Mag> {
    match number_bytes(node) {
        Some(bytes) => digits_from(bytes, 0),
        None => None,
    }
}

/// The small number a tree's numeral is, which is how a sum says which of its forms it is.
fn tag_from(node: &Node) -> Option<u64> {
    match natural_from(node) {
        Some(n) => match n {
            Mag::Small { value } => Some(value),
            Mag::Wide { limbs: _ } => None,
        },
        None => None,
    }
}

/// A sum's tree: which form, and the array that holds it.
struct Kinded<'a> {
    tag: u64,
    items: &'a [Node],
}

fn holds(items: &[Node], place: usize) -> bool {
    place < items.len()
}

fn kinded(node: &Node) -> Option<Kinded<'_>> {
    let items = match items_of(node) {
        Some(items) => items,
        None => return None,
    };
    if !holds(items, 0) {
        return None;
    }
    match tag_from(&items[0]) {
        Some(tag) => Some(Kinded { tag, items }),
        None => None,
    }
}

/// The digest 64 lowercase hexadecimal digits are.
fn digest_from(node: &Node) -> Option<Digest> {
    match text_of(node) {
        Some(held) => Digest::from_lower_hex(held.bytes()),
        None => None,
    }
}

fn named_head(items: &[Node]) -> Option<Opt<Digest>> {
    if items.len() != 2 {
        return None;
    }
    match digest_from(&items[1]) {
        Some(value) => Some(Opt::Some { value }),
        None => None,
    }
}

/// The instruction an instruction was issued after: none, or one by its identity.
fn head_from(node: &Node) -> Option<Opt<Digest>> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => {
                if form.items.len() == 1 {
                    Some(Opt::None)
                } else {
                    None
                }
            }
            1 => named_head(form.items),
            _ => None,
        },
    }
}

fn scoped_from(node: &Node) -> Option<Scoped> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let registry = match text_of(&items[0]) {
        Some(registry) => registry,
        None => return None,
    };
    match text_of(&items[1]) {
        Some(code) => Some(Scoped::of(registry.bytes(), code.bytes())),
        None => None,
    }
}

fn named_credential(items: &[Node]) -> Option<Opt<Text>> {
    if items.len() != 2 {
        return None;
    }
    match held_text(&items[1]) {
        Some(value) => Some(Opt::Some { value }),
        None => None,
    }
}

/// The credential an act goes under: none, or its public identifier.
fn credential_from(node: &Node) -> Option<Opt<Text>> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => {
                if form.items.len() == 1 {
                    Some(Opt::None)
                } else {
                    None
                }
            }
            1 => named_credential(form.items),
            _ => None,
        },
    }
}

/// A connection: its server's host, and its ordinal.
fn connection_from(node: &Node) -> Option<Connection> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let server = match held_text(&items[0]) {
        Some(server) => server,
        None => return None,
    };
    match natural_from(&items[1]) {
        Some(ordinal) => Some(Connection { server, ordinal }),
        None => None,
    }
}

/// An act: its origin, its channel, the credential it goes under, its connection, and its frame,
/// the tree it is.
fn intent_from(node: &Node) -> Option<Intent> {
    let items = match exactly(node, 5) {
        Some(items) => items,
        None => return None,
    };
    let origin = match held_text(&items[0]) {
        Some(origin) => origin,
        None => return None,
    };
    let channel = match held_text(&items[1]) {
        Some(channel) => channel,
        None => return None,
    };
    let credential = match credential_from(&items[2]) {
        Some(credential) => credential,
        None => return None,
    };
    match connection_from(&items[3]) {
        Some(connection) => Some(Intent {
            origin,
            channel,
            credential,
            connection,
            frame: items[4].clone(),
        }),
        None => None,
    }
}

fn claim_from(node: &Node) -> Option<Claim> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => {
                if form.items.len() == 1 {
                    Some(Claim::Informs)
                } else {
                    None
                }
            }
            1 => {
                if form.items.len() == 1 {
                    Some(Claim::Funded)
                } else {
                    None
                }
            }
            _ => None,
        },
    }
}

fn boot_clock_from(node: &Node) -> Option<BootClock> {
    let items = match exactly(node, 3) {
        Some(items) => items,
        None => return None,
    };
    let host = match held_text(&items[0]) {
        Some(host) => host,
        None => return None,
    };
    let boot = match held_text(&items[1]) {
        Some(boot) => boot,
        None => return None,
    };
    match held_text(&items[2]) {
        Some(clock) => Some(BootClock { host, boot, clock }),
        None => None,
    }
}

fn deadline_from(node: &Node) -> Option<Deadline> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let clock = match boot_clock_from(&items[0]) {
        Some(clock) => clock,
        None => return None,
    };
    match natural_from(&items[1]) {
        Some(last) => Some(Deadline { clock, last }),
        None => None,
    }
}

/// The instruction a tree is, where it is one: the instruction it was issued after, the act,
/// the claim, and the deadline.
pub fn instruction_from(node: &Node) -> Option<Instruction> {
    let items = match exactly(node, 4) {
        Some(items) => items,
        None => return None,
    };
    let follows = match head_from(&items[0]) {
        Some(follows) => follows,
        None => return None,
    };
    let act = match intent_from(&items[1]) {
        Some(act) => act,
        None => return None,
    };
    let claim = match claim_from(&items[2]) {
        Some(claim) => claim,
        None => return None,
    };
    match deadline_from(&items[3]) {
        Some(deadline) => Some(Instruction {
            follows,
            act,
            claim,
            deadline,
        }),
        None => None,
    }
}

fn named_key(items: &[Node]) -> Option<Opt<Scoped>> {
    if items.len() != 2 {
        return None;
    }
    match scoped_from(&items[1]) {
        Some(value) => Some(Opt::Some { value }),
        None => None,
    }
}

/// The venue's key an act goes under: none, or the key.
fn key_from(node: &Node) -> Option<Opt<Scoped>> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => {
                if form.items.len() == 1 {
                    Some(Opt::None)
                } else {
                    None
                }
            }
            1 => named_key(form.items),
            _ => None,
        },
    }
}

fn whole_from(items: &[Node]) -> Option<Returned> {
    if items.len() != 2 {
        return None;
    }
    match natural_from(&items[1]) {
        Some(after) => Some(Returned::Whole { after }),
        None => None,
    }
}

fn failed_from(items: &[Node]) -> Option<Returned> {
    if items.len() != 2 {
        return None;
    }
    match held_text(&items[1]) {
        Some(reason) => Some(Returned::Failed { reason }),
        None => None,
    }
}

fn returned_from(node: &Node) -> Option<Returned> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => whole_from(form.items),
            1 => failed_from(form.items),
            _ => None,
        },
    }
}

fn late_from(items: &[Node]) -> Option<Why> {
    if items.len() != 2 {
        return None;
    }
    match natural_from(&items[1]) {
        Some(before) => Some(Why::Late { before }),
        None => None,
    }
}

fn unready_from(items: &[Node]) -> Option<Why> {
    if items.len() != 2 {
        return None;
    }
    match held_text(&items[1]) {
        Some(reason) => Some(Why::Unready { reason }),
        None => None,
    }
}

fn why_from(node: &Node) -> Option<Why> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => late_from(form.items),
            1 => unready_from(form.items),
            2 => {
                if form.items.len() == 1 {
                    Some(Why::OutOfScope)
                } else {
                    None
                }
            }
            _ => None,
        },
    }
}

fn tie_from(items: &[Node]) -> Option<Custody> {
    if items.len() != 3 {
        return None;
    }
    let instruction = match digest_from(&items[1]) {
        Some(instruction) => instruction,
        None => return None,
    };
    match key_from(&items[2]) {
        Some(key) => Some(Custody::Tie {
            tie: Tie { instruction, key },
        }),
        None => None,
    }
}

fn attempt_from(items: &[Node]) -> Option<Custody> {
    if items.len() != 5 {
        return None;
    }
    let instruction = match digest_from(&items[1]) {
        Some(instruction) => instruction,
        None => return None,
    };
    let stream = match natural_from(&items[2]) {
        Some(stream) => stream,
        None => return None,
    };
    let before = match natural_from(&items[3]) {
        Some(before) => before,
        None => return None,
    };
    match returned_from(&items[4]) {
        Some(returned) => Some(Custody::Attempt {
            attempt: Attempt {
                instruction,
                stream,
                before,
                returned,
            },
        }),
        None => None,
    }
}

fn withhold_from(items: &[Node]) -> Option<Custody> {
    if items.len() != 3 {
        return None;
    }
    let instruction = match digest_from(&items[1]) {
        Some(instruction) => instruction,
        None => return None,
    };
    match why_from(&items[2]) {
        Some(why) => Some(Custody::Withhold {
            withhold: Withhold { instruction, why },
        }),
        None => None,
    }
}

fn holding_from(items: &[Node]) -> Option<Custody> {
    if items.len() != 3 {
        return None;
    }
    let origin = match held_text(&items[1]) {
        Some(origin) => origin,
        None => return None,
    };
    match credential_from(&items[2]) {
        Some(credential) => Some(Custody::Holding {
            holding: Holding { origin, credential },
        }),
        None => None,
    }
}

fn opening_from(items: &[Node]) -> Option<Custody> {
    if items.len() != 4 {
        return None;
    }
    let origin = match held_text(&items[1]) {
        Some(origin) => origin,
        None => return None,
    };
    let channel = match held_text(&items[2]) {
        Some(channel) => channel,
        None => return None,
    };
    match connection_from(&items[3]) {
        Some(connection) => Some(Custody::Opening {
            opening: Opening {
                origin,
                channel,
                connection,
            },
        }),
        None => None,
    }
}

/// A code in a registry: its registry and its code, two texts.
fn code_from(node: &Node) -> Option<Code> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let registry = match held_text(&items[0]) {
        Some(registry) => registry,
        None => return None,
    };
    match held_text(&items[1]) {
        Some(code) => Some(Code { registry, code }),
        None => None,
    }
}

/// A positive natural number's tree, where it is one.
fn positive_from(node: &Node) -> Option<PosMag> {
    match natural_from(node) {
        Some(n) => PosMag::from_mag(n),
        None => None,
    }
}

/// A positive rational: its numerator and its denominator, each positive and with no common
/// factor, so that each amount has one form.
fn amount_from(node: &Node) -> Option<PosQ> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let numer = match positive_from(&items[0]) {
        Some(numer) => numer,
        None => return None,
    };
    let denom = match positive_from(&items[1]) {
        Some(denom) => denom,
        None => return None,
    };
    let value = PosQ::of(numer.clone(), denom.clone());
    let lowest = both(*value.numer() == numer, *value.denom() == denom);
    if lowest {
        Some(value)
    } else {
        None
    }
}

fn bound_from(node: &Node) -> Option<Bound> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let asset = match code_from(&items[0]) {
        Some(asset) => asset,
        None => return None,
    };
    match amount_from(&items[1]) {
        Some(loss) => Some(Bound { asset, loss }),
        None => None,
    }
}

/// A holding inside a word: its origin, and the credential it is under or none.
fn acting_from(node: &Node) -> Option<Holding> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let origin = match held_text(&items[0]) {
        Some(origin) => origin,
        None => return None,
    };
    match credential_from(&items[1]) {
        Some(credential) => Some(Holding { origin, credential }),
        None => None,
    }
}

fn actings_from(node: &Node) -> Option<Vec<Holding>> {
    let items = match items_of(node) {
        Some(items) => items,
        None => return None,
    };
    let mut acting: Vec<Holding> = Vec::new();
    let mut i: usize = 0;
    while i < items.len() {
        match acting_from(&items[i]) {
            Some(holding) => acting.push(holding),
            None => return None,
        }
        i += 1;
    }
    Some(acting)
}

fn word_from(items: &[Node]) -> Option<Custody> {
    if items.len() != 6 {
        return None;
    }
    let said = match held_text(&items[1]) {
        Some(said) => said,
        None => return None,
    };
    let at = match held_text(&items[2]) {
        Some(at) => at,
        None => return None,
    };
    let given_in = match held_text(&items[3]) {
        Some(given_in) => given_in,
        None => return None,
    };
    let bound = match bound_from(&items[4]) {
        Some(bound) => bound,
        None => return None,
    };
    match actings_from(&items[5]) {
        Some(acting) => Some(Custody::Word {
            word: Word {
                said,
                at,
                given_in,
                bound,
                acting,
            },
        }),
        None => None,
    }
}

/// The custodian's statement a tree is, where it is one.
pub fn custody_from(node: &Node) -> Option<Custody> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => tie_from(form.items),
            1 => attempt_from(form.items),
            2 => withhold_from(form.items),
            3 => holding_from(form.items),
            4 => opening_from(form.items),
            5 => word_from(form.items),
            _ => None,
        },
    }
}

// The form of a statement: writing a tree.

/// The byte of the last decimal digit of a number that is less than ten. What a number leaves
/// of ten is less than ten, and of such a number the remainder taken here is the number.
fn digit_byte(rem: &Mag) -> u8 {
    48 + rem.limb_at(0).to_le_bytes()[0] % 10
}

/// These bytes, last first.
fn turned(bytes: &[u8]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let mut left = bytes.len();
    while left > 0 {
        left -= 1;
        out.push(bytes[left]);
    }
    out
}

/// A natural number's decimal digits.
pub(crate) fn numeral(n: &Mag) -> Vec<u8> {
    let ten = PosMag::after(&Mag::from_u64(9));
    let mut rest = n.clone();
    let mut backwards: Vec<u8> = Vec::new();
    loop {
        let DivRem { quot, rem } = rest.div_rem(&ten);
        backwards.push(digit_byte(&rem));
        if quot.is_zero() {
            return turned(&backwards);
        }
        rest = quot;
    }
}

fn natural_to(n: &Mag) -> Node {
    Node::Number {
        bytes: Text::of(numeral(n)),
    }
}

fn tag_to(tag: u64) -> Node {
    natural_to(&Mag::from_u64(tag))
}

fn text_to(bytes: &[u8]) -> Node {
    Node::Text {
        bytes: Text::from_bytes(bytes),
    }
}

fn digest_to(digest: &Digest) -> Node {
    Node::Text {
        bytes: Text::of(digest.lower_hex()),
    }
}

fn head_to(head: &Opt<Digest>) -> Node {
    match head {
        Opt::None => array(with_item(Vec::new(), tag_to(0))),
        Opt::Some { value } => pair(tag_to(1), digest_to(value)),
    }
}

fn scoped_to(id: &Scoped) -> Node {
    pair(text_to(id.registry()), text_to(id.code()))
}

fn credential_to(credential: &Opt<Text>) -> Node {
    match credential {
        Opt::None => array(with_item(Vec::new(), tag_to(0))),
        Opt::Some { value } => pair(tag_to(1), text_to(value.bytes())),
    }
}

fn connection_to(connection: &Connection) -> Node {
    pair(
        text_to(connection.server.bytes()),
        natural_to(&connection.ordinal),
    )
}

fn intent_to(act: &Intent) -> Node {
    let items = with_item(Vec::new(), text_to(act.origin.bytes()));
    let items = with_item(items, text_to(act.channel.bytes()));
    let items = with_item(items, credential_to(&act.credential));
    let items = with_item(items, connection_to(&act.connection));
    array(with_item(items, act.frame.clone()))
}

fn claim_to(claim: &Claim) -> Node {
    match claim {
        Claim::Informs => array(with_item(Vec::new(), tag_to(0))),
        Claim::Funded => array(with_item(Vec::new(), tag_to(1))),
    }
}

fn boot_clock_to(clock: &BootClock) -> Node {
    let items = with_item(Vec::new(), text_to(clock.host.bytes()));
    let items = with_item(items, text_to(clock.boot.bytes()));
    array(with_item(items, text_to(clock.clock.bytes())))
}

fn deadline_to(deadline: &Deadline) -> Node {
    pair(boot_clock_to(&deadline.clock), natural_to(&deadline.last))
}

/// The tree of an instruction.
pub fn instruction_to(instruction: &Instruction) -> Node {
    let items = with_item(Vec::new(), head_to(&instruction.follows));
    let items = with_item(items, intent_to(&instruction.act));
    let items = with_item(items, claim_to(&instruction.claim));
    array(with_item(items, deadline_to(&instruction.deadline)))
}

fn key_to(key: &Opt<Scoped>) -> Node {
    match key {
        Opt::None => array(with_item(Vec::new(), tag_to(0))),
        Opt::Some { value } => pair(tag_to(1), scoped_to(value)),
    }
}

fn returned_to(returned: &Returned) -> Node {
    match returned {
        Returned::Whole { after } => pair(tag_to(0), natural_to(after)),
        Returned::Failed { reason } => pair(tag_to(1), text_to(reason.bytes())),
    }
}

fn why_to(why: &Why) -> Node {
    match why {
        Why::Late { before } => pair(tag_to(0), natural_to(before)),
        Why::Unready { reason } => pair(tag_to(1), text_to(reason.bytes())),
        Why::OutOfScope => array(with_item(Vec::new(), tag_to(2))),
    }
}

fn code_to(code: &Code) -> Node {
    pair(text_to(code.registry.bytes()), text_to(code.code.bytes()))
}

fn amount_to(amount: &PosQ) -> Node {
    pair(
        natural_to(amount.numer().as_mag()),
        natural_to(amount.denom().as_mag()),
    )
}

fn word_to(word: &Word) -> Node {
    let items = with_item(Vec::new(), tag_to(5));
    let items = with_item(items, text_to(word.said.bytes()));
    let items = with_item(items, text_to(word.at.bytes()));
    let items = with_item(items, text_to(word.given_in.bytes()));
    let items = with_item(
        items,
        pair(code_to(&word.bound.asset), amount_to(&word.bound.loss)),
    );
    let mut acting: Vec<Node> = Vec::new();
    let mut i: usize = 0;
    while i < word.acting.len() {
        let holding = &word.acting[i];
        acting.push(pair(
            text_to(holding.origin.bytes()),
            credential_to(&holding.credential),
        ));
        i += 1;
    }
    array(with_item(items, array(acting)))
}

/// The tree of a statement of the custodian's.
pub fn custody_to(custody: &Custody) -> Node {
    match custody {
        Custody::Tie { tie } => {
            let items = with_item(Vec::new(), tag_to(0));
            let items = with_item(items, digest_to(&tie.instruction));
            array(with_item(items, key_to(&tie.key)))
        }
        Custody::Attempt { attempt } => {
            let items = with_item(Vec::new(), tag_to(1));
            let items = with_item(items, digest_to(&attempt.instruction));
            let items = with_item(items, natural_to(&attempt.stream));
            let items = with_item(items, natural_to(&attempt.before));
            array(with_item(items, returned_to(&attempt.returned)))
        }
        Custody::Withhold { withhold } => {
            let items = with_item(Vec::new(), tag_to(2));
            let items = with_item(items, digest_to(&withhold.instruction));
            array(with_item(items, why_to(&withhold.why)))
        }
        Custody::Holding { holding } => {
            let items = with_item(Vec::new(), tag_to(3));
            let items = with_item(items, text_to(holding.origin.bytes()));
            array(with_item(items, credential_to(&holding.credential)))
        }
        Custody::Opening { opening } => {
            let items = with_item(Vec::new(), tag_to(4));
            let items = with_item(items, text_to(opening.origin.bytes()));
            let items = with_item(items, text_to(opening.channel.bytes()));
            array(with_item(items, connection_to(&opening.connection)))
        }
        Custody::Word { word } => word_to(word),
    }
}

#[cfg(test)]
mod tests {
    //! Claims about the law of information, a deadline, and the form of an instruction and of
    //! the custodian's statements, read back.

    use super::{
        admits, custody_from, custody_to, instruction_from, instruction_to, lasts, within, Attempt,
        Bound, Claim, Connection, Custody, Deadline, Holding, Instruction, Intent, Opening,
        Returned, Tie, Why, Withhold, Word,
    };
    use crate::amount::Rounding;
    use crate::amount::ScalarExpr;
    use crate::description::{Citation, Code};
    use crate::evidence::BootClock;
    use crate::history::{DeskEntry, NamedNumber, Side};
    use crate::name::Role;
    use crate::name::{Asset, Protocol, Quantity, Scoped, Step};
    use crate::num::{Mag, Q};
    use crate::num::{PosMag, PosQ, Sign};
    use crate::opt::Opt;
    use crate::schema::{ByteSpan, Digest, Param, ParamValue};
    use crate::terms::{
        first_balance_precision_fault, first_draw_fault, first_fault, first_fold_fault,
        first_least_fill_fault, first_precedence_fault, first_term_values_fault, in_force,
        BalancePrecisionWritten, DrawWritten, Fault, FillPayWritten, FoldWritten, LeastFill,
        LeastFillWritten, PayWritten, PrecedenceWritten, ProtocolWritten, Rule, ScheduleWritten,
        StateWritten, StepEffect, StepWritten, TermIs, TermValuesWritten, Terms,
    };
    use crate::text::Text;
    use crate::tree::{Member, Node};

    fn held(text: &str) -> Text {
        Text::from_bytes(text.as_bytes())
    }

    fn code(registry: &str, code: &str) -> Code {
        Code {
            registry: held(registry),
            code: held(code),
        }
    }

    fn scoped(code: &str) -> Scoped {
        Scoped::of(b"a registry", code.as_bytes())
    }

    fn passage() -> Citation {
        Citation {
            source: code("source", "a venue's API"),
            version: Digest::from_bytes(&[3u8; 32]).expect("32 bytes are a digest"),
            span: ByteSpan::of(Mag::from_u64(0), Mag::from_u64(10)).expect("a span"),
        }
    }

    /// The venue's request-and-reply protocol, whose read only informs, and its order protocol,
    /// whose create acts.
    fn protocols() -> Vec<ProtocolWritten> {
        let step = |name: &str, protocol: &str, from: Vec<Text>, to: &str, effect| StepWritten {
            step: code(protocol, name),
            from,
            to: vec![held(to)],
            effect,
            passages: vec![passage()],
        };
        vec![
            ProtocolWritten {
                protocol: code("protocol", "a venue request"),
                states: vec![StateWritten {
                    code: held("answered"),
                    terminal: true,
                }],
                steps: vec![step(
                    "GetBalances",
                    "a venue request",
                    Vec::new(),
                    "answered",
                    StepEffect::Informs,
                )],
                passages: vec![passage()],
            },
            ProtocolWritten {
                protocol: code("protocol", "a venue order"),
                states: vec![StateWritten {
                    code: held("resting"),
                    terminal: false,
                }],
                steps: vec![step(
                    "CreateOrder",
                    "a venue order",
                    Vec::new(),
                    "resting",
                    StepEffect::Acts,
                )],
                passages: vec![passage()],
            },
        ]
    }

    /// A pay term of zero on a step.
    fn free(protocol: &str, step: &str) -> PayWritten {
        PayWritten {
            protocol: code("protocol", protocol),
            step: code(protocol, step),
            asset: code("iso4217", "USD"),
            inputs: Vec::new(),
            amount: ScalarExpr::Const { value: Q::zero() },
            passages: vec![passage()],
        }
    }

    /// A schedule that makes the pay terms of a protocol the whole of what the venue charges for
    /// its steps.
    fn covering(protocol: &str) -> ScheduleWritten {
        ScheduleWritten {
            access: crate::terms::ChargeScope::All,
            protocols: vec![code("protocol", protocol)],
            passages: vec![passage()],
        }
    }

    fn terms(schedules: Vec<ScheduleWritten>, pay: Vec<PayWritten>) -> Terms {
        in_force(protocols(), schedules, pay, Vec::new()).expect("the terms are a set")
    }

    /// The venue's terms with both its protocols under its schedule.
    fn scheduled(pay: Vec<PayWritten>) -> Terms {
        let schedule = ScheduleWritten {
            access: crate::terms::ChargeScope::All,
            protocols: vec![
                code("protocol", "a venue request"),
                code("protocol", "a venue order"),
            ],
            passages: vec![passage()],
        };
        terms(vec![schedule], pay)
    }

    fn asked(protocol: &str, step: &str, fields: Vec<NamedNumber>) -> DeskEntry {
        DeskEntry::Requested {
            protocol: Protocol::of(Scoped::of(b"protocol", protocol.as_bytes())),
            step: Step::of(Scoped::of(protocol.as_bytes(), step.as_bytes())),
            interest: Opt::None,
            account: Opt::None,
            listing: Opt::None,
            side: Opt::None,
            fields,
            terms: Vec::new(),
        }
    }

    /// The law of information holds of a step the terms say only informs, where the terms in
    /// hand fix that it costs nothing: a schedule covers its protocol, and no pay term on it charges
    /// anything, none at all included. So the act's effect does not outlive its sending.
    #[test]
    fn a_read_that_costs_nothing_informs() {
        let read = asked("a venue request", "GetBalances", Vec::new());
        let in_hand = scheduled(Vec::new());
        assert!(admits(&read, &Claim::Informs, &in_hand, false));
        assert!(!lasts(&read, &in_hand));
        let with_a_zero_term = scheduled(vec![free("a venue request", "GetBalances")]);
        assert!(admits(&read, &Claim::Informs, &with_a_zero_term, false));
    }

    #[test]
    fn a_public_read_schedule_applies_only_without_an_account() {
        let read = asked("a venue request", "GetBalances", Vec::new());
        let mut schedule = covering("a venue request");
        schedule.access = crate::terms::ChargeScope::Public;
        let public = terms(vec![schedule], Vec::new());
        assert!(admits(&read, &Claim::Informs, &public, false));
        assert!(!admits(&read, &Claim::Informs, &public, true));
    }

    /// It holds of no step that acts, whatever it costs, and of no step whose cost the terms in
    /// hand do not fix: a step of a protocol no schedule covers is not free, a zero term on it
    /// included, since nothing says its terms are all; and neither is one whose term charges
    /// something, or reads a number the step does not say.
    #[test]
    fn a_step_that_acts_or_has_no_fixed_cost_does_not_inform() {
        let order = asked("a venue order", "CreateOrder", Vec::new());
        let in_hand = scheduled(vec![free("a venue order", "CreateOrder")]);
        assert!(!admits(&order, &Claim::Informs, &in_hand, false));
        assert!(lasts(&order, &in_hand));
        let read = asked("a venue request", "GetBalances", Vec::new());
        assert!(!admits(
            &read,
            &Claim::Informs,
            &terms(Vec::new(), Vec::new()),
            false
        ));
        let unscheduled = terms(Vec::new(), vec![free("a venue request", "GetBalances")]);
        assert!(!admits(&read, &Claim::Informs, &unscheduled, false));
        let only_orders = terms(vec![covering("a venue order")], Vec::new());
        assert!(!admits(&read, &Claim::Informs, &only_orders, false));
        let mut charged = free("a venue request", "GetBalances");
        charged.amount = ScalarExpr::Const { value: Q::one() };
        assert!(!admits(
            &read,
            &Claim::Informs,
            &scheduled(vec![charged]),
            false
        ));
        let mut by_count = free("a venue request", "GetBalances");
        by_count.inputs = vec![code("quantity", "count")];
        by_count.amount = ScalarExpr::Mul {
            a: Box::new(ScalarExpr::Input { name: 0 }),
            b: Box::new(ScalarExpr::Const { value: Q::zero() }),
        };
        assert!(!admits(
            &read,
            &Claim::Informs,
            &scheduled(vec![by_count]),
            false
        ));
        let counted = asked(
            "a venue request",
            "GetBalances",
            vec![NamedNumber {
                quantity: Quantity::of(Scoped::of(b"quantity", b"count")),
                value: Q::from_u64(3),
            }],
        );
        let mut by_count = free("a venue request", "GetBalances");
        by_count.inputs = vec![code("quantity", "count")];
        by_count.amount = ScalarExpr::Mul {
            a: Box::new(ScalarExpr::Input { name: 0 }),
            b: Box::new(ScalarExpr::Const { value: Q::zero() }),
        };
        assert!(admits(
            &counted,
            &Claim::Informs,
            &scheduled(vec![by_count]),
            false
        ));
        // A step the terms do not state is taken to outlive its sending.
        let unknown = asked("a venue request", "GetPositions", Vec::new());
        assert!(lasts(&unknown, &in_hand));
    }

    /// A rational of a whole numerator over a positive denominator.
    fn ratio(sign: Sign, numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(sign, numer, PosMag::from_u64(denom).expect("positive"))
    }

    /// A draw of the order protocol's fills on one side, opening or closing, over the fill's
    /// quantity (input 0) and price (input 1).
    fn draw(side: Side, opens: bool, amount: ScalarExpr<usize>) -> DrawWritten {
        DrawWritten {
            protocol: code("protocol", "a venue order"),
            side,
            opens,
            asset: code("iso4217", "USD"),
            projection: code("quantity", "balance"),
            amount,
            passages: vec![passage()],
        }
    }

    /// What a fill draws on the buying power of its pool, by its side and whether it opens a
    /// position, as PMUS's Collateral and Margin page states it: 100 contracts bought at $0.60 take
    /// $60; 100 sold short at $0.60 take $40, the $100 margin less the $60 proceeds; 100 sold to
    /// close a long free $60. A side and opening no term states shows no draw. And draws are a
    /// set: of a protocol the terms state, one per side and opening, reading only the fill's two
    /// numbers, and cited.
    #[test]
    fn a_fill_draws_on_buying_power_by_its_side_and_opening() {
        let input = |name: usize| ScalarExpr::Input { name };
        let times = |a: ScalarExpr<usize>, b: ScalarExpr<usize>| ScalarExpr::Mul {
            a: Box::new(a),
            b: Box::new(b),
        };
        let one_less_price = ScalarExpr::Add {
            a: Box::new(ScalarExpr::Const {
                value: Q::from_u64(1),
            }),
            b: Box::new(ScalarExpr::Neg {
                a: Box::new(input(1)),
            }),
        };
        let long = draw(Side::Buy, true, times(input(0), input(1)));
        let short = draw(Side::Sell, true, times(input(0), one_less_price));
        let closing = draw(
            Side::Sell,
            false,
            ScalarExpr::Neg {
                a: Box::new(times(input(0), input(1))),
            },
        );
        let terms = in_force(protocols(), Vec::new(), Vec::new(), Vec::new())
            .expect("the terms are a set")
            .with_draws(vec![long, short, closing])
            .expect("the draws are a set");
        let order = Protocol::of(Scoped::of(b"protocol", b"a venue order"));
        let hundred = Q::from_u64(100);
        let at_60 = ratio(Sign::Pos, 60, 100);
        let drawn = |side: Side, opens: bool| terms.draw(&order, side, opens, &hundred, &at_60);
        assert!(
            drawn(Side::Buy, true)
                == Opt::Some {
                    value: Q::from_u64(60)
                }
        );
        assert!(
            drawn(Side::Sell, true)
                == Opt::Some {
                    value: Q::from_u64(40)
                }
        );
        assert!(
            drawn(Side::Sell, false)
                == Opt::Some {
                    value: Q::from_u64(60).neg()
                }
        );
        assert!(drawn(Side::Buy, false) == Opt::None, "no term states it");
        let fault = |draws: Vec<DrawWritten>| first_draw_fault(&protocols(), &draws);
        let mut stray = draw(Side::Buy, true, input(0));
        stray.protocol = code("protocol", "a venue's transfers");
        assert!(
            fault(vec![stray])
                == Some(Fault::Draw {
                    at: 0,
                    rule: Rule::NoSuchProtocol
                })
        );
        assert!(
            fault(vec![
                draw(Side::Buy, true, input(0)),
                draw(Side::Buy, true, input(1))
            ]) == Some(Fault::Draw {
                at: 1,
                rule: Rule::SaidTwice
            })
        );
        assert!(
            fault(vec![draw(Side::Buy, true, input(2))])
                == Some(Fault::Draw {
                    at: 0,
                    rule: Rule::PastItsInputs
                })
        );
        let mut uncited = draw(Side::Buy, true, input(0));
        uncited.passages = Vec::new();
        assert!(
            fault(vec![uncited])
                == Some(Fault::Draw {
                    at: 0,
                    rule: Rule::Uncited
                })
        );
    }

    /// A charge on the order protocol's taker fills: Kalshi's standard trading fee, round up
    /// (0.07 x C x P x (1 - P)) to a centicent, over the fill's quantity C (input 0) and price P
    /// (input 1).
    fn taker_fee() -> FillPayWritten {
        let input = |name: usize| ScalarExpr::Input { name };
        let value = |v: Q| ScalarExpr::Const { value: v };
        let times = |a: ScalarExpr<usize>, b: ScalarExpr<usize>| ScalarExpr::Mul {
            a: Box::new(a),
            b: Box::new(b),
        };
        let one_less_price = ScalarExpr::Add {
            a: Box::new(value(Q::from_u64(1))),
            b: Box::new(ScalarExpr::Neg {
                a: Box::new(input(1)),
            }),
        };
        FillPayWritten {
            protocol: code("protocol", "a venue order"),
            role: code("role", "taker"),
            asset: code("iso4217", "USD"),
            when: Vec::new(),
            reads: Vec::new(),
            amount: ScalarExpr::Round {
                mode: Rounding::Up,
                quantum: PosQ::of(
                    PosMag::from_u64(1).expect("positive"),
                    PosMag::from_u64(10_000).expect("positive"),
                ),
                a: Box::new(times(
                    times(value(ratio(Sign::Pos, 7, 100)), input(0)),
                    times(input(1), one_less_price),
                )),
            },
            passages: vec![passage()],
        }
    }

    /// A venue that charges by the fill charges each fill by its own quantity, price and role.
    /// Kalshi's standard taker fee, as a charge on fills, gives each of three of Kalshi's own
    /// taker fills of 3 December 2026 exactly the fee Kalshi charged it: 19 at 0.12 is 0.1405, 15
    /// at 0.16 is 0.1412, 16 at 0.11 is 0.1097. A maker's fill, which no charge names, is charged
    /// nothing where a schedule covers the protocol, and no charge is fixed where none does. And
    /// charges on fills are a set: of a protocol the terms state, one per role, reading only the
    /// fill's two numbers, and cited.
    #[test]
    fn a_fill_is_charged_by_its_own_numbers_and_role() {
        let order = Protocol::of(Scoped::of(b"protocol", b"a venue order"));
        let taker = Role::of(Scoped::of(b"role", b"taker"));
        let maker = Role::of(Scoped::of(b"role", b"maker"));
        let covered = vec![ScheduleWritten {
            access: crate::terms::ChargeScope::All,
            protocols: vec![code("protocol", "a venue order")],
            passages: vec![passage()],
        }];
        let terms = in_force(protocols(), covered, Vec::new(), vec![taker_fee()])
            .expect("the terms are a set");
        for (count, price, fee) in [(19, 12, 1405), (15, 16, 1412), (16, 11, 1097)] {
            let charged = terms.fill_charge(
                &order,
                &taker,
                &Q::from_u64(count),
                &ratio(Sign::Pos, price, 100),
                &[],
            );
            assert!(
                charged
                    == Opt::Some {
                        value: ratio(Sign::Pos, fee, 10_000)
                    },
                "{count} at 0.{price}"
            );
        }
        let resting = terms.fill_charge(
            &order,
            &maker,
            &Q::from_u64(10),
            &ratio(Sign::Pos, 52, 100),
            &[],
        );
        assert!(resting == Opt::Some { value: Q::zero() });
        let uncovered = in_force(protocols(), Vec::new(), Vec::new(), vec![taker_fee()])
            .expect("the terms are a set");
        let unfixed = uncovered.fill_charge(
            &order,
            &maker,
            &Q::from_u64(10),
            &ratio(Sign::Pos, 52, 100),
            &[],
        );
        assert!(unfixed == Opt::None);
        let fault = |fill_pay: Vec<FillPayWritten>| first_fault(&protocols(), &[], &[], &fill_pay);
        let mut stray = taker_fee();
        stray.protocol = code("protocol", "a venue's transfers");
        assert!(
            fault(vec![stray])
                == Some(Fault::FillPay {
                    at: 0,
                    rule: Rule::NoSuchProtocol
                })
        );
        assert!(
            fault(vec![taker_fee(), taker_fee()])
                == Some(Fault::FillPay {
                    at: 1,
                    rule: Rule::SaidTwice
                })
        );
        let mut past = taker_fee();
        past.amount = ScalarExpr::Input { name: 2 };
        assert!(
            fault(vec![past])
                == Some(Fault::FillPay {
                    at: 0,
                    rule: Rule::PastItsInputs
                })
        );
        let mut uncited = taker_fee();
        uncited.passages = Vec::new();
        assert!(
            fault(vec![uncited])
                == Some(Fault::FillPay {
                    at: 0,
                    rule: Rule::Uncited
                })
        );
    }

    fn micro() -> PosQ {
        PosQ::of(
            PosMag::from_u64(1).expect("positive"),
            PosMag::from_u64(1_000_000).expect("positive"),
        )
    }

    /// A dollar amount in millionths, with its sign.
    fn micros(sign: Sign, millionths: u64) -> Q {
        ratio(sign, millionths, 1_000_000)
    }

    /// Kalshi's fee by its series' fee formula and multiplier, in one liquidity role: in force for
    /// a listing whose fee formula is `formula`, reading its fee multiplier M as input 2, and
    /// charging ceil to $0.000001 of M x coefficient x C x P x (1 - P), the trade charge before
    /// the order's fold.
    fn fee_by_series(role: &str, formula: &str, coefficient: Q) -> FillPayWritten {
        let input = |name: usize| ScalarExpr::Input { name };
        let value = |v: Q| ScalarExpr::Const { value: v };
        let times = |a: ScalarExpr<usize>, b: ScalarExpr<usize>| ScalarExpr::Mul {
            a: Box::new(a),
            b: Box::new(b),
        };
        let one_less_price = ScalarExpr::Add {
            a: Box::new(value(Q::from_u64(1))),
            b: Box::new(ScalarExpr::Neg {
                a: Box::new(input(1)),
            }),
        };
        FillPayWritten {
            protocol: code("protocol", "a venue order"),
            role: code("role", role),
            asset: code("iso4217", "USD"),
            when: vec![TermIs {
                term: code("term", "fee formula"),
                is: code("a venue's fee formula", formula),
            }],
            reads: vec![code("term", "fee multiplier")],
            amount: ScalarExpr::Round {
                mode: Rounding::Up,
                quantum: micro(),
                a: Box::new(times(
                    times(times(input(2), value(coefficient)), input(0)),
                    times(input(1), one_less_price),
                )),
            },
            passages: vec![passage()],
        }
    }

    /// A maker's charge in force where these terms name these codes, of this coefficient times the
    /// contracts and the price.
    fn maker_where(when: &[(&str, &str, &str)], coefficient: Q) -> FillPayWritten {
        FillPayWritten {
            protocol: code("protocol", "a venue order"),
            role: code("role", "maker"),
            asset: code("iso4217", "USD"),
            when: when
                .iter()
                .map(|(term, registry, is)| TermIs {
                    term: code("term", term),
                    is: code(registry, is),
                })
                .collect(),
            reads: Vec::new(),
            amount: ScalarExpr::Mul {
                a: Box::new(ScalarExpr::Const { value: coefficient }),
                b: Box::new(ScalarExpr::Mul {
                    a: Box::new(ScalarExpr::Input { name: 0 }),
                    b: Box::new(ScalarExpr::Input { name: 1 }),
                }),
            },
            passages: vec![passage()],
        }
    }

    /// The values a term can hold, as stated.
    fn values_of(term: &str, registry: &str, values: &[&str]) -> TermValuesWritten {
        TermValuesWritten {
            term: code("term", term),
            values: values.iter().map(|value| code(registry, value)).collect(),
            passages: vec![passage()],
        }
    }

    /// Where every term a role's charges are conditioned on has its values stated, the charges
    /// partition every assignment of them, as PMUS's maker charges do: a straight's by its maker
    /// rebate tier (Tier 1 nothing, Tiers 2 to 4 a rebate), a combo's one charge at every tier. A
    /// tier left out is an assignment no charge holds, a condition naming a tier the table lacks
    /// names no stated value, and a term's values stated twice are said twice; a term whose values
    /// are not stated (Kalshi's fee formula) leaves its charges unchecked.
    #[test]
    fn charges_partition_the_values_their_terms_state() {
        let kind = "a venue's product kind";
        let tier = "a venue's maker tier";
        let maker_charges = |tiers: &[&str]| -> Vec<FillPayWritten> {
            let mut charges: Vec<FillPayWritten> = tiers
                .iter()
                .map(|t| {
                    maker_where(
                        &[("product kind", kind, "straight"), ("maker tier", tier, t)],
                        Q::zero(),
                    )
                })
                .collect();
            charges.push(maker_where(
                &[("product kind", kind, "combo")],
                ratio(Sign::Pos, 3, 100),
            ));
            charges
        };
        let stated = vec![
            values_of("product kind", kind, &["straight", "combo"]),
            values_of("maker tier", tier, &["1", "2", "3", "4"]),
        ];
        assert!(first_term_values_fault(&maker_charges(&["1", "2", "3", "4"]), &stated).is_none());
        assert!(
            first_term_values_fault(&maker_charges(&["1", "2", "4"]), &stated)
                == Some(Fault::FillPay {
                    at: 0,
                    rule: Rule::Uncovered
                })
        );
        assert!(
            first_term_values_fault(&maker_charges(&["1", "2", "3", "4", "5"]), &stated)
                == Some(Fault::FillPay {
                    at: 4,
                    rule: Rule::NotAStatedValue
                })
        );
        let twice = vec![
            values_of("product kind", kind, &["straight", "combo"]),
            values_of("maker tier", tier, &["1", "2", "3", "4"]),
            values_of("maker tier", tier, &["1"]),
        ];
        assert!(
            first_term_values_fault(&maker_charges(&["1", "2", "3", "4"]), &twice)
                == Some(Fault::TermValues {
                    at: 2,
                    rule: Rule::SaidTwice
                })
        );
        let by_series = vec![fee_by_series("maker", "quadratic", Q::zero())];
        assert!(first_term_values_fault(&by_series, &stated).is_none());
        let terms = in_force(
            protocols(),
            Vec::new(),
            Vec::new(),
            maker_charges(&["1", "2", "3", "4"]),
        )
        .and_then(|terms| terms.with_term_values(stated))
        .expect("the charges partition the stated values");
        assert!(matches!(
            terms.term_values(&code("term", "maker tier")),
            Opt::Some { value } if value.len() == 4
        ));
    }

    /// A listing's terms naming its fee formula and its fee multiplier.
    fn series_terms(formula: &str, multiplier: Q) -> Vec<Param> {
        vec![
            Param {
                quantity: Quantity::of(Scoped::of(b"term", b"fee formula")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(
                        b"a venue's fee formula",
                        formula.as_bytes(),
                    )),
                },
            },
            Param {
                quantity: Quantity::of(Scoped::of(b"term", b"fee multiplier")),
                value: ParamValue::Scalar { value: multiplier },
            },
        ]
    }

    /// A charge on fills is in force for the listings whose terms name its branch, and reads the
    /// listing's own numbers: Kalshi's fee by its series' fee formula and multiplier. Kalshi's
    /// taker fill of 41 at 0.15 has the trade charge 0.07 x 41 x 0.15 x 0.85 = $0.365925 on a
    /// series at multiplier 1, and twice that at 2; a maker's fill under a formula with no maker
    /// fee is charged the nothing its branch states. A listing whose formula no branch states, or
    /// whose multiplier is unsaid or said two ways, has no charge the terms fix, though a schedule
    /// covers the protocol: unstated is not zero. Branches a listing could hold at once are one
    /// charge said twice; branches of different formulas are not.
    #[test]
    fn a_fill_is_charged_by_the_branch_its_listing_is_under() {
        let order = Protocol::of(Scoped::of(b"protocol", b"a venue order"));
        let taker = Role::of(Scoped::of(b"role", b"taker"));
        let maker = Role::of(Scoped::of(b"role", b"maker"));
        let covered = vec![ScheduleWritten {
            access: crate::terms::ChargeScope::All,
            protocols: vec![code("protocol", "a venue order")],
            passages: vec![passage()],
        }];
        let no_maker_fee = FillPayWritten {
            reads: Vec::new(),
            amount: ScalarExpr::Const { value: Q::zero() },
            ..fee_by_series("maker", "quadratic", Q::zero())
        };
        let charges = vec![
            fee_by_series("taker", "quadratic", ratio(Sign::Pos, 7, 100)),
            no_maker_fee,
        ];
        let terms =
            in_force(protocols(), covered, Vec::new(), charges).expect("the terms are a set");
        let one = series_terms("quadratic", Q::from_u64(1));
        let two = series_terms("quadratic", Q::from_u64(2));
        let taken = |listing: &[Param]| {
            terms.fill_charge(
                &order,
                &taker,
                &Q::from_u64(41),
                &ratio(Sign::Pos, 15, 100),
                listing,
            )
        };
        assert!(
            taken(&one)
                == Opt::Some {
                    value: micros(Sign::Pos, 365_925)
                }
        );
        assert!(
            taken(&two)
                == Opt::Some {
                    value: micros(Sign::Pos, 731_850)
                }
        );
        let resting = terms.fill_charge(
            &order,
            &maker,
            &Q::from_u64(10),
            &ratio(Sign::Pos, 52, 100),
            &one,
        );
        assert!(resting == Opt::Some { value: Q::zero() });
        assert!(taken(&series_terms("flat", Q::from_u64(1))) == Opt::None);
        let formula_alone: Vec<Param> = vec![one[0].clone()];
        assert!(taken(&formula_alone) == Opt::None);
        let mut two_multipliers = one.clone();
        two_multipliers.push(two[1].clone());
        assert!(taken(&two_multipliers) == Opt::None);

        let coefficient = || ratio(Sign::Pos, 7, 100);
        let fault = |fill_pay: Vec<FillPayWritten>| first_fault(&protocols(), &[], &[], &fill_pay);
        assert!(fault(vec![
            fee_by_series("taker", "quadratic", coefficient()),
            fee_by_series("taker", "flat", coefficient()),
        ])
        .is_none());
        assert!(
            fault(vec![
                fee_by_series("taker", "quadratic", coefficient()),
                fee_by_series("taker", "quadratic", coefficient()),
            ]) == Some(Fault::FillPay {
                at: 1,
                rule: Rule::SaidTwice
            })
        );
        let everywhere = FillPayWritten {
            when: Vec::new(),
            ..fee_by_series("taker", "quadratic", coefficient())
        };
        assert!(
            fault(vec![
                everywhere,
                fee_by_series("taker", "flat", coefficient()),
            ]) == Some(Fault::FillPay {
                at: 1,
                rule: Rule::SaidTwice
            })
        );
        let mut past = fee_by_series("taker", "quadratic", coefficient());
        past.amount = ScalarExpr::Input { name: 3 };
        assert!(
            fault(vec![past])
                == Some(Fault::FillPay {
                    at: 0,
                    rule: Rule::PastItsInputs
                })
        );
    }

    /// Kalshi's fee accumulator as a fold over an order's fills: input 0 the trade charge, 1 the
    /// revenue, 2 the grid, 3 the rounding the order carries. The balance moves by the grid's
    /// floor of revenue less trade charge; the difference is the rounding fee, added to what the
    /// order carries; and whole steps of the grid of what it carries are rebated, never more than
    /// the fill's own charge (docs.kalshi.com/getting_started/fee_rounding.md).
    fn kalshi_fold() -> FoldWritten {
        let input = |name: usize| ScalarExpr::Input { name };
        let plus = |a: ScalarExpr<usize>, b: ScalarExpr<usize>| ScalarExpr::Add {
            a: Box::new(a),
            b: Box::new(b),
        };
        let less = |a: ScalarExpr<usize>, b: ScalarExpr<usize>| ScalarExpr::Add {
            a: Box::new(a),
            b: Box::new(ScalarExpr::Neg { a: Box::new(b) }),
        };
        let floor_grid = |x: ScalarExpr<usize>| ScalarExpr::Mul {
            a: Box::new(ScalarExpr::Round {
                mode: Rounding::Down,
                quantum: PosQ::one(),
                a: Box::new(ScalarExpr::DivOr {
                    a: Box::new(x),
                    b: Box::new(input(2)),
                    otherwise: Box::new(ScalarExpr::Const { value: Q::zero() }),
                }),
            }),
            b: Box::new(input(2)),
        };
        let moved = less(input(1), input(0));
        let rounding = less(moved.clone(), floor_grid(moved));
        let carried = plus(input(3), rounding.clone());
        let fee = plus(input(0), rounding);
        let rebate = floor_grid(ScalarExpr::Least {
            a: Box::new(carried.clone()),
            b: Box::new(fee.clone()),
        });
        FoldWritten {
            protocol: code("protocol", "a venue order"),
            asset: code("iso4217", "USD"),
            state: vec![code("term", "rounding carried")],
            per_price: Vec::new(),
            cap: Opt::None,
            charge: less(fee, rebate.clone()),
            next: vec![less(carried, rebate)],
            next_per_price: Vec::new(),
            passages: vec![passage()],
        }
    }

    /// One fill through the order protocol's fold: its charge and what it carries on.
    fn folded(terms: &Terms, pay: Q, revenue: Q, grid: &Q, state: &[Q]) -> (Q, Vec<Q>) {
        let order = Protocol::of(Scoped::of(b"protocol", b"a venue order"));
        match terms.fold_fill(&order, &pay, &revenue, grid, state, &[]) {
            Opt::Some { value } => (value.charge, value.state),
            Opt::None => panic!("the amounts carried in are the fold's"),
        }
    }

    /// An interest's fills are charged through its protocol's fold, each by what came before it in
    /// its order. Kalshi's fee accumulator gives the Fee Rounding page's own examples: a fill of
    /// -$0.055 revenue and a $0.003639 trade charge on the cent grid moves the balance by -$0.06
    /// and is charged $0.005; three fills each adding $0.004 of rounding carry $0.004, then
    /// $0.008, and the third, whose charge covers it, takes a $0.01 rebate and carries $0.002. And
    /// it gives a real order of 3 December 2026 what Kalshi charged: on the $0.0001 grid, a
    /// 1-contract fill at 0.15 then a 41-contract fill at 0.15 are charged $0.0090 and $0.3659,
    /// the second taking the $0.0001 the two carried. Taken the other way round they are charged
    /// $0.3660 and $0.0089, so a fill's charge is no function of the fill alone; a protocol no
    /// fold is stated for charges a fill its trade charge and carries nothing.
    #[test]
    fn an_interest_s_fills_are_charged_through_its_fold() {
        let order = Protocol::of(Scoped::of(b"protocol", b"a venue order"));
        let terms = in_force(protocols(), Vec::new(), Vec::new(), Vec::new())
            .and_then(|terms| terms.with_folds(vec![kalshi_fold()]))
            .expect("the terms are a set");
        let start = terms.fold_start(&order);
        assert!(start == vec![Q::zero()]);
        let cent = ratio(Sign::Pos, 1, 100);
        let (charge, carried) = folded(
            &terms,
            micros(Sign::Pos, 3_639),
            micros(Sign::Neg, 55_000),
            &cent,
            &start,
        );
        assert!(charge == micros(Sign::Pos, 5_000));
        assert!(carried == vec![micros(Sign::Pos, 1_361)]);

        let (first, after_first) = folded(
            &terms,
            micros(Sign::Pos, 2_000),
            micros(Sign::Neg, 54_000),
            &cent,
            &start,
        );
        assert!(first == micros(Sign::Pos, 6_000));
        assert!(after_first == vec![micros(Sign::Pos, 4_000)]);
        let (second, after_second) = folded(
            &terms,
            micros(Sign::Pos, 2_000),
            micros(Sign::Neg, 54_000),
            &cent,
            &after_first,
        );
        assert!(second == micros(Sign::Pos, 6_000));
        assert!(after_second == vec![micros(Sign::Pos, 8_000)]);
        let (third, after_third) = folded(
            &terms,
            micros(Sign::Pos, 7_000),
            micros(Sign::Neg, 49_000),
            &cent,
            &after_second,
        );
        assert!(third == micros(Sign::Pos, 1_000));
        assert!(after_third == vec![micros(Sign::Pos, 2_000)]);

        let grid = ratio(Sign::Pos, 1, 10_000);
        let one_lot = || (micros(Sign::Pos, 8_925), micros(Sign::Neg, 150_000));
        let forty_one = || (micros(Sign::Pos, 365_925), micros(Sign::Neg, 6_150_000));
        let (pay, revenue) = one_lot();
        let (small, carried) = folded(&terms, pay, revenue, &grid, &start);
        let (pay, revenue) = forty_one();
        let (large, _) = folded(&terms, pay, revenue, &grid, &carried);
        assert!(small == micros(Sign::Pos, 9_000));
        assert!(large == micros(Sign::Pos, 365_900));
        let (pay, revenue) = forty_one();
        let (large_first, carried) = folded(&terms, pay, revenue, &grid, &start);
        let (pay, revenue) = one_lot();
        let (small_second, _) = folded(&terms, pay, revenue, &grid, &carried);
        assert!(large_first == micros(Sign::Pos, 366_000));
        assert!(small_second == micros(Sign::Pos, 8_900));

        let unfolded =
            in_force(protocols(), Vec::new(), Vec::new(), Vec::new()).expect("the terms are a set");
        assert!(unfolded.fold_start(&order).is_empty());
        let (pay, revenue) = forty_one();
        let (charge, carried) = folded(&unfolded, pay, revenue, &grid, &[]);
        assert!(charge == micros(Sign::Pos, 365_925));
        assert!(carried.is_empty());
        assert!(matches!(
            terms.fold_fill(
                &order,
                &micros(Sign::Pos, 1),
                &micros(Sign::Neg, 1),
                &grid,
                &[],
                &[]
            ),
            Opt::None
        ));
    }

    /// A capped fold: each fill its own charge rounded to the cent, half to even, held by the terms
    /// to what is left under the banker's rounding of the interest's cumulative trade charge. PMUS's
    /// E3JGRF8G35PB of 3 December 2026: 42 contracts at 0.49 (0.7294581 exact) are charged 0.73,
    /// then 13 at 0.48 (0.2255136 exact, 0.23 rounded alone) only the 0.22 left under 0.95.
    #[test]
    fn a_fold_s_cap_holds_an_interest_s_charges_together() {
        let order = Protocol::of(Scoped::of(b"protocol", b"a venue order"));
        let cent = PosQ::unit_fraction(PosMag::from_u64(100).expect("a hundred is more than zero"));
        let rounded = |a: ScalarExpr<usize>| ScalarExpr::Round {
            mode: Rounding::HalfEven,
            quantum: cent.clone(),
            a: Box::new(a),
        };
        let capped = FoldWritten {
            protocol: code("protocol", "a venue order"),
            asset: code("iso4217", "USD"),
            state: Vec::new(),
            per_price: Vec::new(),
            cap: Opt::Some {
                value: rounded(ScalarExpr::Input { name: 0 }),
            },
            charge: rounded(ScalarExpr::Input { name: 0 }),
            next: Vec::new(),
            next_per_price: Vec::new(),
            passages: vec![passage()],
        };
        let terms = in_force(protocols(), Vec::new(), Vec::new(), Vec::new())
            .and_then(|terms| terms.with_folds(vec![capped]))
            .expect("the terms are a set");
        let start = terms.fold_start(&order);
        assert!(start == vec![Q::zero(), Q::zero()]);
        let grid = ratio(Sign::Pos, 1, 100);
        let fill = |pay: Q, state: &[Q]| match terms.fold_fill(
            &order,
            &pay,
            &micros(Sign::Neg, 1),
            &grid,
            state,
            &[],
        ) {
            Opt::Some { value } => (value.charge, value.state),
            Opt::None => panic!("the amounts carried in are the fold's"),
        };
        let (first, after_first) = fill(ratio(Sign::Pos, 7_294_581, 10_000_000), &start);
        assert!(first == ratio(Sign::Pos, 73, 100));
        let (second, _) = fill(ratio(Sign::Pos, 2_255_136, 10_000_000), &after_first);
        assert!(second == ratio(Sign::Pos, 22, 100));
        assert!(matches!(
            terms.fold_cap(&order, &ratio(Sign::Pos, 9_549_717, 10_000_000)),
            Opt::Some { value } if value == ratio(Sign::Pos, 95, 100)
        ));
        let mut wide = kalshi_fold();
        wide.cap = Opt::Some {
            value: ScalarExpr::Input { name: 1 },
        };
        assert!(
            first_fold_fault(&protocols(), &[wide])
                == Some(Fault::Fold {
                    at: 0,
                    rule: Rule::PastItsInputs
                })
        );
    }

    /// Folds are a set: of a protocol the terms state, one per protocol, a next value for each
    /// amount carried, reading only a fill's three numbers and the amounts carried, and cited.
    #[test]
    fn folds_are_a_set() {
        let fault = |folds: Vec<FoldWritten>| first_fold_fault(&protocols(), &folds);
        assert!(fault(vec![kalshi_fold()]).is_none());
        let mut stray = kalshi_fold();
        stray.protocol = code("protocol", "a venue's transfers");
        assert!(
            fault(vec![stray])
                == Some(Fault::Fold {
                    at: 0,
                    rule: Rule::NoSuchProtocol
                })
        );
        assert!(
            fault(vec![kalshi_fold(), kalshi_fold()])
                == Some(Fault::Fold {
                    at: 1,
                    rule: Rule::SaidTwice
                })
        );
        let mut unpaired = kalshi_fold();
        unpaired.next = Vec::new();
        assert!(
            fault(vec![unpaired])
                == Some(Fault::Fold {
                    at: 0,
                    rule: Rule::NotOnePerAmount
                })
        );
        let mut unpaired_at_price = kalshi_fold();
        unpaired_at_price.per_price = vec![code("term", "exact fee at the price")];
        assert!(
            fault(vec![unpaired_at_price])
                == Some(Fault::Fold {
                    at: 0,
                    rule: Rule::NotOnePerAmount
                })
        );
        let mut past = kalshi_fold();
        past.charge = ScalarExpr::Input { name: 4 };
        assert!(
            fault(vec![past])
                == Some(Fault::Fold {
                    at: 0,
                    rule: Rule::PastItsInputs
                })
        );
        let mut uncited = kalshi_fold();
        uncited.passages = Vec::new();
        assert!(
            fault(vec![uncited])
                == Some(Fault::Fold {
                    at: 0,
                    rule: Rule::Uncited
                })
        );
    }

    /// A hundredth: the least fill of Kalshi's order, in contracts.
    fn hundredth() -> PosQ {
        PosQ::unit_fraction(PosMag::from_u64(100).expect("a hundred is more than zero"))
    }

    /// A ten-thousandth: a direct member's balance precision on Kalshi, in dollars.
    fn ten_thousandth() -> PosQ {
        PosQ::unit_fraction(PosMag::from_u64(10_000).expect("ten thousand is more than zero"))
    }

    fn least_fill() -> LeastFillWritten {
        LeastFillWritten {
            protocol: code("protocol", "a venue order"),
            least: LeastFill::Quantum {
                quantum: hundredth(),
            },
            passages: vec![passage()],
        }
    }

    fn dollar_precision() -> BalancePrecisionWritten {
        BalancePrecisionWritten {
            protocol: code("protocol", "a venue order"),
            asset: code("asset", "USD"),
            quantum: ten_thousandth(),
            passages: vec![passage()],
        }
    }

    /// A protocol may state its least fill as each listing's own term, as Polymarket US states
    /// each market's step: the quantum is then the positive number the listing's terms state under
    /// that term, said once. A listing that does not state it, states it twice, or states a number
    /// that is not positive shows none.
    #[test]
    fn a_protocol_s_least_fill_may_be_each_listing_s_own() {
        let order = Protocol::of(Scoped::of(b"protocol", b"a venue order"));
        let mut per_listing = least_fill();
        per_listing.least = LeastFill::ListingTerm {
            term: code("term", "least fill"),
        };
        let terms = in_force(protocols(), Vec::new(), Vec::new(), Vec::new())
            .and_then(|terms| terms.with_least_fills(vec![per_listing]))
            .expect("the terms are a set");
        let step = |value: Q| Param {
            quantity: Quantity::of(Scoped::of(b"term", b"least fill")),
            value: ParamValue::Scalar { value },
        };
        let a_hundredth = hundredth().to_q();
        assert!(
            terms.least_fill(&order, &[step(a_hundredth.clone())])
                == Opt::Some { value: hundredth() }
        );
        assert!(
            terms.least_fill(&order, &[]) == Opt::None,
            "a listing that states no step"
        );
        assert!(
            terms.least_fill(&order, &[step(a_hundredth), step(Q::one())]) == Opt::None,
            "a step said twice"
        );
        assert!(
            terms.least_fill(&order, &[step(Q::zero())]) == Opt::None,
            "a step that is no positive number"
        );
    }

    /// Whose statement of a term stands between two agreements a listing is under is the venue's
    /// to say: the terms read back exactly the precedences stated, by the term and the registries of
    /// the two agreements, and no other order. Precedences are a set: none puts an agreement over
    /// its own kind or reverses another of its term, none is said twice, and each is cited.
    #[test]
    fn whose_term_stands_is_the_precedence_the_venue_states() {
        let event_over_series = || PrecedenceWritten {
            term: code("term", "fee formula"),
            over: held("kalshi event"),
            under: held("kalshi series"),
            passages: vec![passage()],
        };
        let terms = in_force(protocols(), Vec::new(), Vec::new(), Vec::new())
            .and_then(|terms| terms.with_precedences(vec![event_over_series()]))
            .expect("the terms are a set");
        let formula = Quantity::of(Scoped::of(b"term", b"fee formula"));
        let multiplier = Quantity::of(Scoped::of(b"term", b"fee multiplier"));
        assert!(terms.stands_over(&formula, b"kalshi event", b"kalshi series"));
        assert!(
            !terms.stands_over(&formula, b"kalshi series", b"kalshi event"),
            "not the other way round"
        );
        assert!(
            !terms.stands_over(&multiplier, b"kalshi event", b"kalshi series"),
            "nor for a term it does not name"
        );

        let fault = |precedences: Vec<PrecedenceWritten>| first_precedence_fault(&precedences);
        assert!(fault(vec![event_over_series()]).is_none());
        let mut reversed = event_over_series();
        reversed.over = held("kalshi series");
        reversed.under = held("kalshi event");
        assert!(
            fault(vec![event_over_series(), reversed])
                == Some(Fault::Precedence {
                    at: 1,
                    rule: Rule::BothWays
                })
        );
        let mut itself = event_over_series();
        itself.under = held("kalshi event");
        assert!(
            fault(vec![itself])
                == Some(Fault::Precedence {
                    at: 0,
                    rule: Rule::BothWays
                })
        );
        assert!(
            fault(vec![event_over_series(), event_over_series()])
                == Some(Fault::Precedence {
                    at: 1,
                    rule: Rule::SaidTwice
                })
        );
        let mut uncited = event_over_series();
        uncited.passages = Vec::new();
        assert!(
            fault(vec![uncited])
                == Some(Fault::Precedence {
                    at: 0,
                    rule: Rule::Uncited
                })
        );
    }

    /// An order protocol states the least quantity its interests fill in and the precision an
    /// account's dollars are held to under its agreement, each read back by the protocol (and the
    /// asset): a hundredth of a contract and $0.0001, as Kalshi states them for a direct member.
    /// Neither is shown for a protocol or an asset the terms state none for. They are a set: of a
    /// protocol the terms state, one per protocol (one per protocol and asset for a precision, so
    /// a protocol may hold its dollars and its euros to two), and cited.
    #[test]
    fn an_order_protocol_states_its_least_fill_and_its_balance_precision() {
        let order = Protocol::of(Scoped::of(b"protocol", b"a venue order"));
        let transfers = Protocol::of(Scoped::of(b"protocol", b"a venue's transfers"));
        let usd = Asset::of(Scoped::of(b"asset", b"USD"));
        let eur = Asset::of(Scoped::of(b"asset", b"EUR"));
        let terms = in_force(protocols(), Vec::new(), Vec::new(), Vec::new())
            .and_then(|terms| terms.with_least_fills(vec![least_fill()]))
            .and_then(|terms| terms.with_balance_precisions(vec![dollar_precision()]))
            .expect("the terms are a set");
        assert!(terms.least_fill(&order, &[]) == Opt::Some { value: hundredth() });
        assert!(
            terms.balance_precision(&order, &usd)
                == Opt::Some {
                    value: ten_thousandth()
                }
        );
        assert!(terms.least_fill(&transfers, &[]) == Opt::None);
        assert!(terms.balance_precision(&order, &eur) == Opt::None);
        assert!(terms.balance_precision(&transfers, &usd) == Opt::None);

        let least =
            |least_fills: Vec<LeastFillWritten>| first_least_fill_fault(&protocols(), &least_fills);
        assert!(least(vec![least_fill()]).is_none());
        let mut stray = least_fill();
        stray.protocol = code("protocol", "a venue's transfers");
        assert!(
            least(vec![stray])
                == Some(Fault::LeastFill {
                    at: 0,
                    rule: Rule::NoSuchProtocol
                })
        );
        assert!(
            least(vec![least_fill(), least_fill()])
                == Some(Fault::LeastFill {
                    at: 1,
                    rule: Rule::SaidTwice
                })
        );
        let mut uncited = least_fill();
        uncited.passages = Vec::new();
        assert!(
            least(vec![uncited])
                == Some(Fault::LeastFill {
                    at: 0,
                    rule: Rule::Uncited
                })
        );
        let refused = in_force(protocols(), Vec::new(), Vec::new(), Vec::new())
            .and_then(|terms| terms.with_least_fills(vec![least_fill(), least_fill()]));
        assert!(refused.is_none());

        let precision = |precisions: Vec<BalancePrecisionWritten>| {
            first_balance_precision_fault(&protocols(), &precisions)
        };
        let mut euros = dollar_precision();
        euros.asset = code("asset", "EUR");
        assert!(precision(vec![dollar_precision(), euros]).is_none());
        assert!(
            precision(vec![dollar_precision(), dollar_precision()])
                == Some(Fault::BalancePrecision {
                    at: 1,
                    rule: Rule::SaidTwice
                })
        );
        let mut stray = dollar_precision();
        stray.protocol = code("protocol", "a venue's transfers");
        assert!(
            precision(vec![stray])
                == Some(Fault::BalancePrecision {
                    at: 0,
                    rule: Rule::NoSuchProtocol
                })
        );
        let mut uncited = dollar_precision();
        uncited.passages = Vec::new();
        assert!(
            precision(vec![uncited])
                == Some(Fault::BalancePrecision {
                    at: 0,
                    rule: Rule::Uncited
                })
        );
    }

    /// The first fault of written terms, where they have one; and `in_force` refuses them exactly
    /// where they have one.
    fn fault_of(
        protocols: Vec<ProtocolWritten>,
        schedules: Vec<ScheduleWritten>,
        pay: Vec<PayWritten>,
    ) -> Option<Fault> {
        let fault = first_fault(&protocols, &schedules, &pay, &[]);
        let made = in_force(protocols, schedules, pay, Vec::new());
        assert!(made.is_some() == fault.is_none());
        fault
    }

    /// Terms are a set: no protocol said twice, nor a state or a step twice in one; no state a
    /// step names that its protocol lacks; no step that reaches no state, or that leaves a
    /// terminal one; no step's code outside its protocol's registry; no
    /// schedule of a protocol there is not, and no protocol covered twice; no pay term of a step
    /// there is not, or reading past its inputs; and no term that cites no passage. Where they are
    /// not, the first term that breaks a rule is named by its place, with the rule.
    #[test]
    fn terms_are_a_set() {
        let stray_term = vec![free("a venue request", "GetPositions")];
        let on_no_step = Fault::Pay {
            at: 0,
            rule: Rule::NoSuchStep,
        };
        assert!(fault_of(protocols(), Vec::new(), stray_term) == Some(on_no_step));
        let step_fault = |rule: Rule| Fault::Step {
            protocol: 0,
            at: 0,
            rule,
        };
        let mut strays = protocols();
        strays[0].steps[0].to = vec![held("closed")];
        let stray_state = step_fault(Rule::NotItsProtocolsState);
        assert!(fault_of(strays, Vec::new(), Vec::new()) == Some(stray_state));
        let mut repeated = protocols();
        repeated[0].steps[0].to = vec![held("answered"), held("answered")];
        let named_twice = step_fault(Rule::StateTwiceInAStep);
        assert!(fault_of(repeated, Vec::new(), Vec::new()) == Some(named_twice));
        let mut nowhere = protocols();
        nowhere[0].steps[0].to = Vec::new();
        let reaches_none = step_fault(Rule::ReachesNoState);
        assert!(fault_of(nowhere, Vec::new(), Vec::new()) == Some(reaches_none));
        let mut past_the_end = protocols();
        past_the_end[0].steps[0].from = vec![held("answered")];
        let leaves_terminal = step_fault(Rule::LeavesATerminalState);
        assert!(fault_of(past_the_end, Vec::new(), Vec::new()) == Some(leaves_terminal));
        let mut misnamed = protocols();
        misnamed[0].steps[0].step = code("another protocol", "GetBalances");
        let misnamed_step = step_fault(Rule::NotInItsRegistry);
        assert!(fault_of(misnamed, Vec::new(), Vec::new()) == Some(misnamed_step));
        let mut twice = protocols();
        twice.push(protocols().remove(0));
        let said_twice = Fault::Protocol {
            at: 2,
            rule: Rule::SaidTwice,
        };
        assert!(fault_of(twice, Vec::new(), Vec::new()) == Some(said_twice));
        let mut state_twice = protocols();
        state_twice[0].states.push(StateWritten {
            code: held("answered"),
            terminal: true,
        });
        let state_said_twice = Fault::State {
            protocol: 0,
            at: 1,
            rule: Rule::SaidTwice,
        };
        assert!(fault_of(state_twice, Vec::new(), Vec::new()) == Some(state_said_twice));
        let covered_fault = |rule: Rule| Fault::Covered {
            schedule: 0,
            at: 0,
            rule,
        };
        let of_nothing_stated = vec![covering("a venue's transfers")];
        let no_such_protocol = covered_fault(Rule::NoSuchProtocol);
        assert!(fault_of(protocols(), of_nothing_stated, Vec::new()) == Some(no_such_protocol));
        let under_two = vec![covering("a venue request"), covering("a venue request")];
        let covered_twice = covered_fault(Rule::CoveredTwice);
        assert!(fault_of(protocols(), under_two, Vec::new()) == Some(covered_twice));
        assert!(fault_of(protocols(), vec![covering("a venue request")], Vec::new()).is_none());
        let mut uncited_schedule = covering("a venue request");
        uncited_schedule.passages = Vec::new();
        let schedule_uncited = Fault::Schedule {
            at: 0,
            rule: Rule::Uncited,
        };
        assert!(
            fault_of(protocols(), vec![uncited_schedule], Vec::new()) == Some(schedule_uncited)
        );
        let mut uncited_term = free("a venue request", "GetBalances");
        uncited_term.passages = Vec::new();
        let term_uncited = Fault::Pay {
            at: 0,
            rule: Rule::Uncited,
        };
        assert!(fault_of(protocols(), Vec::new(), vec![uncited_term]) == Some(term_uncited));
        let mut past_inputs = free("a venue request", "GetBalances");
        past_inputs.amount = ScalarExpr::Input { name: 0 };
        let reads_past = Fault::Pay {
            at: 0,
            rule: Rule::PastItsInputs,
        };
        assert!(fault_of(protocols(), Vec::new(), vec![past_inputs]) == Some(reads_past));
        let mut uncited_step = protocols();
        uncited_step[0].steps[0].passages = Vec::new();
        let step_uncited = step_fault(Rule::Uncited);
        assert!(fault_of(uncited_step, Vec::new(), Vec::new()) == Some(step_uncited));
        let mut uncited_protocol = protocols();
        uncited_protocol[1].passages = Vec::new();
        let protocol_uncited = Fault::Protocol {
            at: 1,
            rule: Rule::Uncited,
        };
        assert!(fault_of(uncited_protocol, Vec::new(), Vec::new()) == Some(protocol_uncited));
        // The first in their order is the one named: an uncited protocol before a stray pay term.
        let mut both_wrong = protocols();
        both_wrong[1].passages = Vec::new();
        let stray_term = vec![free("a venue request", "GetPositions")];
        assert!(fault_of(both_wrong, Vec::new(), stray_term) == Some(protocol_uncited));
    }

    /// A quantity a request says twice is one value where its readings agree, and none where they
    /// disagree: a pay term that reads it then fixes no charge, in whichever order the readings
    /// come, so the verdict does not turn on how a row lists them.
    #[test]
    fn a_quantity_said_twice_is_one_value_or_none() {
        let count = |value: u64| NamedNumber {
            quantity: Quantity::of(Scoped::of(b"quantity", b"count")),
            value: Q::from_u64(value),
        };
        // Nothing where the count is zero, and the count otherwise: a charge that turns on which
        // reading is taken.
        let mut by_count = free("a venue request", "GetBalances");
        by_count.inputs = vec![code("quantity", "count")];
        by_count.amount = ScalarExpr::IfLe {
            a: Box::new(ScalarExpr::Input { name: 0 }),
            b: Box::new(ScalarExpr::Const { value: Q::zero() }),
            when_le: Box::new(ScalarExpr::Const { value: Q::zero() }),
            otherwise: Box::new(ScalarExpr::Input { name: 0 }),
        };
        let in_hand = scheduled(vec![by_count]);
        let free_with = |fields: Vec<NamedNumber>| {
            let read = asked("a venue request", "GetBalances", fields);
            admits(&read, &Claim::Informs, &in_hand, false)
        };
        assert!(free_with(vec![count(0)]));
        assert!(!free_with(vec![count(5)]));
        assert!(free_with(vec![count(0), count(0)]));
        assert!(!free_with(vec![count(5), count(0)]));
        assert!(!free_with(vec![count(0), count(5)]));
    }

    fn boot(of: &str) -> BootClock {
        BootClock {
            host: held("a host"),
            boot: held(of),
            clock: held("CLOCK_MONOTONIC_RAW"),
        }
    }

    fn by(last: u64) -> Deadline {
        Deadline {
            clock: boot("the first boot"),
            last: Mag::from_u64(last),
        }
    }

    fn digest(id: u8) -> Digest {
        Digest::from_bytes(&[id; 32]).expect("32 bytes are a digest")
    }

    /// The first connection of a run's to a venue's server.
    fn the_connection() -> Connection {
        Connection {
            server: held("api.a-venue.com"),
            ordinal: Mag::from_u64(0),
        }
    }

    /// A read of a venue's balances: its request's tree, under a credential or none, on the run's
    /// first connection to the venue's server.
    fn a_read(credential: Opt<Text>) -> Intent {
        Intent {
            origin: held("a venue"),
            channel: held("a venue's balances"),
            credential,
            connection: the_connection(),
            frame: Node::Object {
                members: vec![
                    Member {
                        key: held("method"),
                        value: Node::Text { bytes: held("GET") },
                    },
                    Member {
                        key: held("path"),
                        value: Node::Array {
                            items: vec![Node::Text {
                                bytes: held("balances"),
                            }],
                        },
                    },
                ],
            },
        }
    }

    /// An instruction of an act, by a deadline, issued after the instruction of this digest
    /// where after any.
    fn instruction(follows: &[u8], act: Intent) -> Instruction {
        let follows = match follows {
            [] => Opt::None,
            [id] => Opt::Some { value: digest(*id) },
            _ => panic!("an instruction follows one"),
        };
        Instruction {
            follows,
            act,
            claim: Claim::Informs,
            deadline: by(1_700_000_000_000),
        }
    }

    /// A reading is within a deadline where it is of the deadline's clock and at or before its
    /// last reading. A reading of another boot's clock is within no deadline of this one's,
    /// whatever its value.
    #[test]
    fn a_reading_is_within_a_deadline_on_its_clock_and_by_its_last() {
        let first = boot("the first boot");
        assert!(within(&by(100), &first, &Mag::from_u64(99)));
        assert!(within(&by(100), &first, &Mag::from_u64(100)));
        assert!(!within(&by(100), &first, &Mag::from_u64(101)));
        let second = boot("the second boot");
        assert!(!within(&by(100), &second, &Mag::from_u64(1)));
        let other_clock = BootClock {
            clock: held("CLOCK_MONOTONIC"),
            ..first
        };
        assert!(!within(&by(100), &other_clock, &Mag::from_u64(1)));
    }

    /// Every instruction is read back from its own tree as itself, under a credential or none,
    /// first or issued after another, its frame whole.
    #[test]
    fn an_instruction_is_read_back_from_its_tree() {
        for credential in [
            Opt::None,
            Opt::Some {
                value: held("0123abcd"),
            },
        ] {
            for follows in [&[][..], &[171][..]] {
                let stated = instruction(follows, a_read(credential.clone()));
                let read = instruction_from(&instruction_to(&stated));
                assert!(read == Some(stated));
            }
        }
    }

    fn items(node: Node) -> Vec<Node> {
        match node {
            Node::Array { items } => items,
            Node::Object { .. }
            | Node::Text { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null => panic!("the node is an array"),
        }
    }

    fn number(digits: &str) -> Node {
        Node::Number {
            bytes: held(digits),
        }
    }

    fn text(written: &str) -> Node {
        Node::Text {
            bytes: held(written),
        }
    }

    /// The tree of the first instruction of a read, with one part of the act's form replaced.
    fn with_part(place: usize, part: Node) -> Node {
        let mut stated = items(instruction_to(&instruction(&[], a_read(Opt::None))));
        let mut form = items(stated.remove(1));
        form[place] = part;
        stated.insert(1, Node::Array { items: form });
        Node::Array { items: stated }
    }

    /// A tree that is not the form of an instruction is none: an origin or a channel that is no
    /// text, a credential's form there is not, a connection that is no server and natural ordinal,
    /// a part missing or one too many, a head, a claim or a deadline there is not.
    #[test]
    fn a_tree_that_is_not_an_instruction_s_form_is_none() {
        // The control: a part replaced by an equal one is the instruction.
        assert!(
            instruction_from(&with_part(0, text("a venue")))
                == Some(instruction(&[], a_read(Opt::None)))
        );
        assert!(instruction_from(&with_part(0, number("1"))).is_none());
        assert!(instruction_from(&with_part(1, Node::Null)).is_none());
        assert!(instruction_from(&with_part(
            2,
            Node::Array {
                items: vec![number("2")]
            }
        ))
        .is_none());
        assert!(instruction_from(&with_part(
            2,
            Node::Array {
                items: vec![number("0"), text("a key")]
            }
        ))
        .is_none());
        assert!(instruction_from(&with_part(3, Node::Null)).is_none());
        assert!(instruction_from(&with_part(
            3,
            Node::Array {
                items: vec![text("api.a-venue.com"), number("-1")]
            }
        ))
        .is_none());
        let whole = || items(instruction_to(&instruction(&[], a_read(Opt::None))));
        let mut too_many = whole();
        too_many.push(Node::Null);
        assert!(instruction_from(&Node::Array { items: too_many }).is_none());
        let mut too_few = whole();
        too_few.pop();
        assert!(instruction_from(&Node::Array { items: too_few }).is_none());
        let mut no_head = whole();
        no_head[0] = number("0");
        assert!(instruction_from(&Node::Array { items: no_head }).is_none());
        let mut funded = whole();
        funded[2] = Node::Array {
            items: vec![number("1")],
        };
        assert!(
            instruction_from(&Node::Array { items: funded }).is_some(),
            "the funding claim is a claim"
        );
        let mut another_claim = whole();
        another_claim[2] = Node::Array {
            items: vec![number("2")],
        };
        assert!(instruction_from(&Node::Array {
            items: another_claim
        })
        .is_none());
        // A deadline whose reading has a sign, whose clock lacks a part, or that is no pair.
        let with_deadline = |deadline: Node| {
            let mut stated = whole();
            stated[3] = deadline;
            instruction_from(&Node::Array { items: stated })
        };
        let clock = || Node::Array {
            items: vec![
                text("a host"),
                text("the first boot"),
                text("CLOCK_MONOTONIC_RAW"),
            ],
        };
        assert!(
            with_deadline(Node::Array {
                items: vec![clock(), number("1700000000000")]
            }) == Some(instruction(&[], a_read(Opt::None)))
        );
        assert!(with_deadline(Node::Array {
            items: vec![clock(), number("-5")]
        })
        .is_none());
        assert!(with_deadline(Node::Array {
            items: vec![
                Node::Array {
                    items: vec![text("a host"), text("the first boot")]
                },
                number("5")
            ]
        })
        .is_none());
        assert!(with_deadline(number("5")).is_none());
        assert!(instruction_from(&Node::Null).is_none());
    }

    fn every_statement() -> Vec<Custody> {
        let attempt = |returned: Returned| Custody::Attempt {
            attempt: Attempt {
                instruction: digest(11),
                stream: Mag::from_u64(42),
                before: Mag::from_u64(1_000),
                returned,
            },
        };
        let withhold = |why: Why| Custody::Withhold {
            withhold: Withhold {
                instruction: digest(11),
                why,
            },
        };
        vec![
            Custody::Tie {
                tie: Tie {
                    instruction: digest(11),
                    key: Opt::Some {
                        value: scoped("a client order id"),
                    },
                },
            },
            Custody::Tie {
                tie: Tie {
                    instruction: digest(12),
                    key: Opt::None,
                },
            },
            attempt(Returned::Whole {
                after: Mag::from_u64(1_040),
            }),
            attempt(Returned::Failed {
                reason: held("the connection was reset"),
            }),
            withhold(Why::Late {
                before: Mag::from_u64(2_000),
            }),
            withhold(Why::Unready {
                reason: held("the stream ended"),
            }),
            withhold(Why::OutOfScope),
            Custody::Holding {
                holding: Holding {
                    origin: held("polymarket-us"),
                    credential: Opt::Some {
                        value: held(
                            "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
                        ),
                    },
                },
            },
            Custody::Holding {
                holding: Holding {
                    origin: held("api.weather.gov"),
                    credential: Opt::None,
                },
            },
            Custody::Opening {
                opening: Opening {
                    origin: held("kalshi"),
                    channel: held("kalshi/trade-api/ws/v2"),
                    connection: Connection {
                        server: held("api.elections.kalshi.com"),
                        ordinal: Mag::from_u64(1),
                    },
                },
            },
            Custody::Word {
                word: Word {
                    said: held("$50 cap, go when ready"),
                    at: held("2026-12-09T07:01Z"),
                    given_in: held("the conversation in which the principal gave it"),
                    bound: Bound {
                        asset: code("asset", "USD"),
                        loss: PosQ::whole(PosMag::after(&Mag::from_u64(49))),
                    },
                    acting: vec![
                        Holding {
                            origin: held("kalshi"),
                            credential: Opt::Some {
                                value: held(
                                    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
                                ),
                            },
                        },
                        Holding {
                            origin: held("api.weather.gov"),
                            credential: Opt::None,
                        },
                    ],
                },
            },
        ]
    }

    /// Every statement of the custodian's is read back from its own tree as itself: a tie with
    /// a key and without one, an attempt whose write returned whole and one that failed, a
    /// withhold for each of its three reasons, a holding under a key and under none, a
    /// connection opened, and the word a run was started on.
    #[test]
    fn a_custodian_s_statement_is_read_back_from_its_tree() {
        for statement in every_statement() {
            assert!(custody_from(&custody_to(&statement)) == Some(statement));
        }
    }

    /// A tree that is not the form of a custodian's statement is none: a kind there is not, a
    /// part missing or one too many, an identity that is no digest, a reading with a sign, a
    /// why or a write's end there is not, and a word whose bound is no positive amount in lowest
    /// terms or whose acting holding names no origin.
    #[test]
    fn a_tree_that_is_not_a_custodian_s_statement_is_none() {
        let tree_of = |at: usize| items(custody_to(&every_statement()[at]));
        let read = |parts: Vec<Node>| custody_from(&Node::Array { items: parts });
        // The control: the attempt's tree with its stream replaced by an equal one.
        let mut same = tree_of(2);
        same[2] = number("42");
        assert!(read(same) == Some(every_statement()[2].clone()));
        let mut another_kind = tree_of(0);
        another_kind[0] = number("6");
        assert!(read(another_kind).is_none());
        // A word's bound: an amount not in lowest terms, a zero amount, and a word acting under a
        // holding that names no origin.
        let usd = || Node::Array {
            items: vec![text("asset"), text("USD")],
        };
        let bound_of = |numer: &str, denom: &str| Node::Array {
            items: vec![
                usd(),
                Node::Array {
                    items: vec![number(numer), number(denom)],
                },
            ],
        };
        let mut in_lowest_terms = tree_of(10);
        in_lowest_terms[4] = bound_of("50", "1");
        assert!(read(in_lowest_terms) == Some(every_statement()[10].clone()));
        let mut not_lowest = tree_of(10);
        not_lowest[4] = bound_of("100", "2");
        assert!(read(not_lowest).is_none());
        let mut zero_bound = tree_of(10);
        zero_bound[4] = bound_of("0", "1");
        assert!(read(zero_bound).is_none());
        let mut no_origin = tree_of(10);
        no_origin[5] = Node::Array {
            items: vec![Node::Array {
                items: vec![
                    number("1"),
                    Node::Array {
                        items: vec![number("0")],
                    },
                ],
            }],
        };
        assert!(read(no_origin).is_none());
        // A connection whose ordinal has a sign, or that names no server.
        let mut signed_ordinal = tree_of(9);
        signed_ordinal[3] = Node::Array {
            items: vec![text("api.elections.kalshi.com"), number("-1")],
        };
        assert!(read(signed_ordinal).is_none());
        let mut no_server = tree_of(9);
        no_server[3] = Node::Array {
            items: vec![number("1"), number("1")],
        };
        assert!(read(no_server).is_none());
        let mut too_many = tree_of(0);
        too_many.push(Node::Null);
        assert!(read(too_many).is_none());
        let mut too_few = tree_of(2);
        too_few.pop();
        assert!(read(too_few).is_none());
        let mut no_digest = tree_of(4);
        no_digest[1] = text("11");
        assert!(read(no_digest).is_none());
        let mut signed_reading = tree_of(2);
        signed_reading[3] = number("-1");
        assert!(read(signed_reading).is_none());
        let mut no_such_why = tree_of(6);
        no_such_why[2] = Node::Array {
            items: vec![number("3")],
        };
        assert!(read(no_such_why).is_none());
        let mut no_such_end = tree_of(2);
        no_such_end[4] = Node::Array {
            items: vec![number("2"), number("1")],
        };
        assert!(read(no_such_end).is_none());
        // A key's form with a key beside the number that says there is none.
        let mut key_beside_none = tree_of(1);
        key_beside_none[2] = Node::Array {
            items: vec![
                number("0"),
                Node::Array {
                    items: vec![text("a registry"), text("a key")],
                },
            ],
        };
        assert!(read(key_beside_none).is_none());
        assert!(custody_from(&Node::Null).is_none());
    }
}
