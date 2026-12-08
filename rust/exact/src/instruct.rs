//! The desk's acts: what the desk can do, its instruction of one act, the law its claim rests
//! on, and the custodian's statements of what became of the act.
//!
//! ## An act
//!
//! `Intent` is `Query.lean`'s, one for one, without its key: an order, a cancel, a transfer,
//! an exercise, the desk's own paid work. It holds no instant and no identity: an act's
//! identity is its instruction's.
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
//! family, each a theorem of `Query.lean` or `Statement.lean`, and a member is here once what
//! it reads is something the view holds. One is, so far:
//!
//! - **work that costs nothing**: the desk's own work under a ceiling of zero.
//!
//! The laws for an act that moves cash or draws on an allowance read terms, and come with the
//! terms. Until a law is here, no instruction of an act that needs it is admitted.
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
//!   `before` within the deadline bounds the commitment within it. `before` and the reading
//!   after the call enclose entry, once the call has returned.
//! - **a withhold**: the right used without a write, and why: the readiness sample was past the
//!   deadline (which leaves whether the commitment was on time unsettled, unless something else
//!   evidences it); the transport could not enter the write; or the run carries no such act.
//!
//! The right is the tying run's alone: it is made from the tie's durable witness, which is
//! linear and dies with that run. So the fold takes a use only from the run that wrote the tie. A
//! use stated by any other run is no evidence of what became of the tying run's write, and
//! changes nothing.
//!
//! An attempted act's effect is open until the venue settles it: its own log under the act's
//! key, or for a read the reply on the stream. A withheld act's is closed. Neither reading bounds
//! how long local entry takes, which this host does not; an origin's own expiry bounds the event
//! at the origin that its terms govern, and nothing local.
//!
//! ## Where this differs from the Lean
//!
//! - `Query.lean`'s `Intent` carries an `idempotencyKey` the policy picks. Here an act's
//!   identity is its instruction's, the SHA-256 of its bytes. A key beside it would be a second
//!   identity of one act, under which two acts could stand.
//! - `Act.lean`'s attempt carries `before` alone, which is all the lifecycle reads. The
//!   statement here also carries the stream and what became of the write, from which the act's
//!   outcome and the enclosure of its entry are read.
//! - `Act.lean`'s withhold carries no why: the lifecycle closes the act the same way whatever
//!   the why is. The why is for the desk's next act.
//! - `Intent.deskWork` names no account that pays, so priced work has no law until it does.
//!
//! ## The form of a statement
//!
//! These are the desk's own words, so their form is fixed here and not described by a row. A
//! product is an array of its parts in order. A sum is an array whose first part is a number
//! that says which, then that one's parts. A name is its registry and its code, two texts. A
//! digest is its 32 bytes as 64 lowercase hexadecimal digits. A natural number is its decimal
//! digits; an integer is those after a `-` where it is negative; a rational is an integer over
//! a natural number that is not zero, so every rational has a form, which a decimal does not
//! give it. A clock is its host, its boot and its name, three texts. Each `..._to` gives a tree
//! and its `..._from` reads it back, and the tests hold the two to each other.

use alloc::vec::Vec;

use crate::decimal::digit;
use crate::evidence::BootClock;
use crate::history::{DeskWorkKind, Side};
use crate::name::{Agreement, Asset, Protocol, Scoped, Source, Step};
use crate::num::{Cmp, DivRem, Int, Mag, PosMag, PosQ, Sign, Q};
use crate::opt::Opt;
use crate::schema::{Digest, ProvisionId, Route};
use crate::text::Text;
use crate::tree::Node;

/// One act of the desk. `Query.lean`'s `Intent`, without its key.
#[derive(Clone, PartialEq, Eq)]
#[allow(
    clippy::large_enum_variant,
    reason = "an act is stated once, judged once and kept once"
)]
pub enum Intent {
    Order {
        route: Route,
        protocol: Protocol,
        step: Step,
        listing: Agreement,
        side: Side,
        price: Q,
        quantity: Q,
    },
    Cancel {
        route: Route,
        protocol: Protocol,
        step: Step,
        target_interest: Scoped,
    },
    Transfer {
        rail: Agreement,
        from_account: Agreement,
        to_account: Agreement,
        asset: Asset,
        moved: Q,
    },
    Exercise {
        account: Agreement,
        agreement: Agreement,
        provision: ProvisionId,
    },
    DeskWork {
        kind: DeskWorkKind,
        cost_asset: Asset,
        max_cost: Q,
    },
}

/// What an instruction rests on: the law whose hypotheses it asserts of its act.
#[derive(Clone, PartialEq, Eq)]
pub enum Claim {
    /// The act is the desk's own work under a ceiling of zero, so nobody is paid, no pool is
    /// drawn on and nothing can be lost.
    CostsNothing,
}

fn both(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        false
    }
}

/// Whether an act is the desk's own work under a ceiling of zero.
fn costs_nothing(act: &Intent) -> bool {
    match act {
        Intent::DeskWork {
            kind: _,
            cost_asset: _,
            max_cost,
        } => max_cost.is_zero(),
        Intent::Order {
            route: _,
            protocol: _,
            step: _,
            listing: _,
            side: _,
            price: _,
            quantity: _,
        }
        | Intent::Cancel {
            route: _,
            protocol: _,
            step: _,
            target_interest: _,
        }
        | Intent::Transfer {
            rail: _,
            from_account: _,
            to_account: _,
            asset: _,
            moved: _,
        }
        | Intent::Exercise {
            account: _,
            agreement: _,
            provision: _,
        } => false,
    }
}

/// Whether a claim's law holds of an act.
pub fn admits(act: &Intent, claim: &Claim) -> bool {
    match claim {
        Claim::CostsNothing => costs_nothing(act),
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

/// Where an act the desk's log keeps stands. `Act.lean`'s `Standing`, but for `settled`, which
/// comes with the protocol terms that make a record of the venue's terminal for an act.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Standing {
    /// Admitted at its record, and awaiting a tie.
    Admitted,
    /// Not admitted: its claim's law does not hold of it.
    Refused,
    /// Spent by a tie whose reading was not within its deadline. Nothing was sent.
    Spent,
    /// Tied within its deadline. The custodian that holds the tie's durable witness may use the
    /// right to send it, once.
    Eligible,
    /// The right used by entering the write. Its effect is open until the venue settles it.
    Attempted,
    /// The right used without a write. Nothing was sent.
    Withheld,
}

/// What a tie binds an act to: the run that wrote the tie, by the tape's name for it (the place
/// of the record that began the run), and the venue's key the act goes under, where it has one.
#[derive(Clone, PartialEq, Eq)]
pub struct TiedBy {
    pub run: Mag,
    pub key: Opt<Scoped>,
}

/// An act as the desk's log keeps it: what it is, its deadline, where it stands, and what its tie
/// bound it to, where a tie reached it.
pub struct Instructed {
    act: Intent,
    deadline: Deadline,
    standing: Standing,
    tied: Opt<TiedBy>,
}

impl Instructed {
    pub(crate) fn of(act: Intent, deadline: Deadline, standing: Standing) -> Instructed {
        Instructed {
            act,
            deadline,
            standing,
            tied: Opt::None,
        }
    }

    pub fn act(&self) -> &Intent {
        &self.act
    }

    pub fn deadline(&self) -> &Deadline {
        &self.deadline
    }

    pub fn standing(&self) -> Standing {
        self.standing
    }

    /// The run that tied it and the key it goes under, where a tie reached it.
    pub fn tied(&self) -> &Opt<TiedBy> {
        &self.tied
    }

    /// The same act, standing so.
    pub(crate) fn standing_so(self, standing: Standing) -> Instructed {
        let Instructed {
            act,
            deadline,
            standing: _,
            tied,
        } = self;
        Instructed {
            act,
            deadline,
            standing,
            tied,
        }
    }

    /// The same act, standing so, bound by a tie.
    pub(crate) fn tied_so(self, standing: Standing, tied: TiedBy) -> Instructed {
        let Instructed {
            act,
            deadline,
            standing: _,
            tied: _,
        } = self;
        Instructed {
            act,
            deadline,
            standing,
            tied: Opt::Some { value: tied },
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

/// What the custodian states of an act on its channel.
#[derive(Clone, PartialEq, Eq)]
pub enum Custody {
    Tie { tie: Tie },
    Attempt { attempt: Attempt },
    Withhold { withhold: Withhold },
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

/// Whether the byte at a place is a minus sign.
fn is_minus_at(bytes: &[u8], place: usize) -> bool {
    place < bytes.len() && bytes[place] == 45
}

fn signed(sign: Sign, size: Option<Mag>) -> Option<Int> {
    match size {
        Some(size) => Some(Int::of(sign, size)),
        None => None,
    }
}

fn integer_from(node: &Node) -> Option<Int> {
    match number_bytes(node) {
        Some(bytes) => {
            if is_minus_at(bytes, 0) {
                signed(Sign::Neg, digits_from(bytes, 1))
            } else {
                signed(Sign::Pos, digits_from(bytes, 0))
            }
        }
        None => None,
    }
}

fn positive_natural_from(node: &Node) -> Option<PosMag> {
    match natural_from(node) {
        Some(n) => PosMag::from_mag(n),
        None => None,
    }
}

fn rational_from(node: &Node) -> Option<Q> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let numer = match integer_from(&items[0]) {
        Some(numer) => numer,
        None => return None,
    };
    match positive_natural_from(&items[1]) {
        Some(denom) => Some(numer.to_q().over(Sign::Pos, &PosQ::whole(denom))),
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

/// The value of a lowercase hexadecimal digit.
fn hex_value(byte: u8) -> Option<u8> {
    if byte < 48 {
        None
    } else if byte <= 57 {
        Some(byte - 48)
    } else if byte < 97 {
        None
    } else if byte <= 102 {
        Some(byte - 87)
    } else {
        None
    }
}

/// The byte two hexadecimal digits are.
fn hex_pair(high: u8, low: u8) -> Option<u8> {
    match hex_value(high) {
        Some(sixteens) => match hex_value(low) {
            Some(ones) => Some(sixteens * 16 + ones),
            None => None,
        },
        None => None,
    }
}

/// The digest 64 lowercase hexadecimal digits are.
fn digest_from(node: &Node) -> Option<Digest> {
    let held = match text_of(node) {
        Some(held) => held,
        None => return None,
    };
    let written = held.bytes();
    if written.len() != 64 {
        return None;
    }
    let mut bytes: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < 32 {
        match hex_pair(written[2 * i], written[2 * i + 1]) {
            Some(byte) => {
                bytes.push(byte);
                i += 1;
            }
            None => return None,
        }
    }
    Digest::from_bytes(&bytes)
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

/// A name of a kind, read as its registry and code.
macro_rules! named {
    ($( $read:ident, $kind:ident; )+) => {
        $(
            fn $read(node: &Node) -> Option<$kind> {
                match scoped_from(node) {
                    Some(id) => Some($kind::of(id)),
                    None => None,
                }
            }
        )+
    };
}

named! {
    agreement_from, Agreement;
    asset_from, Asset;
    protocol_from, Protocol;
    step_from, Step;
    source_from, Source;
}

fn provision_from(node: &Node) -> Option<ProvisionId> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let source = match source_from(&items[0]) {
        Some(source) => source,
        None => return None,
    };
    match text_of(&items[1]) {
        Some(locator) => Some(ProvisionId {
            source,
            locator: locator.clone(),
        }),
        None => None,
    }
}

fn and_agreement(
    so_far: Option<Vec<Agreement>>,
    next: Option<Agreement>,
) -> Option<Vec<Agreement>> {
    match so_far {
        None => None,
        Some(held) => match next {
            None => None,
            Some(one) => {
                let mut held = held;
                held.push(one);
                Some(held)
            }
        },
    }
}

fn agreements_from(node: &Node) -> Option<Vec<Agreement>> {
    match items_of(node) {
        None => None,
        Some(items) => {
            let mut so_far: Option<Vec<Agreement>> = Some(Vec::new());
            let mut i: usize = 0;
            while i < items.len() {
                so_far = and_agreement(so_far, agreement_from(&items[i]));
                i += 1;
            }
            so_far
        }
    }
}

fn route_from(node: &Node) -> Option<Route> {
    let items = match exactly(node, 3) {
        Some(items) => items,
        None => return None,
    };
    let account = match agreement_from(&items[0]) {
        Some(account) => account,
        None => return None,
    };
    let agreements = match agreements_from(&items[1]) {
        Some(agreements) => agreements,
        None => return None,
    };
    match agreement_from(&items[2]) {
        Some(listing) => Some(Route {
            account,
            agreements,
            listing,
        }),
        None => None,
    }
}

fn work_from(node: &Node) -> Option<DeskWorkKind> {
    match tag_from(node) {
        Some(tag) => match tag {
            0 => Some(DeskWorkKind::Fetch),
            1 => Some(DeskWorkKind::Inquire),
            2 => Some(DeskWorkKind::AcquireSource),
            3 => Some(DeskWorkKind::Compute),
            4 => Some(DeskWorkKind::Train),
            _ => None,
        },
        None => None,
    }
}

fn side_from(node: &Node) -> Option<Side> {
    match tag_from(node) {
        Some(tag) => match tag {
            0 => Some(Side::Buy),
            1 => Some(Side::Sell),
            _ => None,
        },
        None => None,
    }
}

fn order_from(items: &[Node]) -> Option<Intent> {
    if items.len() != 8 {
        return None;
    }
    let route = match route_from(&items[1]) {
        Some(route) => route,
        None => return None,
    };
    let protocol = match protocol_from(&items[2]) {
        Some(protocol) => protocol,
        None => return None,
    };
    let step = match step_from(&items[3]) {
        Some(step) => step,
        None => return None,
    };
    let listing = match agreement_from(&items[4]) {
        Some(listing) => listing,
        None => return None,
    };
    let side = match side_from(&items[5]) {
        Some(side) => side,
        None => return None,
    };
    let price = match rational_from(&items[6]) {
        Some(price) => price,
        None => return None,
    };
    match rational_from(&items[7]) {
        Some(quantity) => Some(Intent::Order {
            route,
            protocol,
            step,
            listing,
            side,
            price,
            quantity,
        }),
        None => None,
    }
}

fn cancel_from(items: &[Node]) -> Option<Intent> {
    if items.len() != 5 {
        return None;
    }
    let route = match route_from(&items[1]) {
        Some(route) => route,
        None => return None,
    };
    let protocol = match protocol_from(&items[2]) {
        Some(protocol) => protocol,
        None => return None,
    };
    let step = match step_from(&items[3]) {
        Some(step) => step,
        None => return None,
    };
    match scoped_from(&items[4]) {
        Some(target_interest) => Some(Intent::Cancel {
            route,
            protocol,
            step,
            target_interest,
        }),
        None => None,
    }
}

fn transfer_from(items: &[Node]) -> Option<Intent> {
    if items.len() != 6 {
        return None;
    }
    let rail = match agreement_from(&items[1]) {
        Some(rail) => rail,
        None => return None,
    };
    let from_account = match agreement_from(&items[2]) {
        Some(from_account) => from_account,
        None => return None,
    };
    let to_account = match agreement_from(&items[3]) {
        Some(to_account) => to_account,
        None => return None,
    };
    let asset = match asset_from(&items[4]) {
        Some(asset) => asset,
        None => return None,
    };
    match rational_from(&items[5]) {
        Some(moved) => Some(Intent::Transfer {
            rail,
            from_account,
            to_account,
            asset,
            moved,
        }),
        None => None,
    }
}

fn exercise_from(items: &[Node]) -> Option<Intent> {
    if items.len() != 4 {
        return None;
    }
    let account = match agreement_from(&items[1]) {
        Some(account) => account,
        None => return None,
    };
    let agreement = match agreement_from(&items[2]) {
        Some(agreement) => agreement,
        None => return None,
    };
    match provision_from(&items[3]) {
        Some(provision) => Some(Intent::Exercise {
            account,
            agreement,
            provision,
        }),
        None => None,
    }
}

fn work_intent_from(items: &[Node]) -> Option<Intent> {
    if items.len() != 4 {
        return None;
    }
    let kind = match work_from(&items[1]) {
        Some(kind) => kind,
        None => return None,
    };
    let cost_asset = match asset_from(&items[2]) {
        Some(cost_asset) => cost_asset,
        None => return None,
    };
    match rational_from(&items[3]) {
        Some(max_cost) => Some(Intent::DeskWork {
            kind,
            cost_asset,
            max_cost,
        }),
        None => None,
    }
}

fn intent_from(node: &Node) -> Option<Intent> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => order_from(form.items),
            1 => cancel_from(form.items),
            2 => transfer_from(form.items),
            3 => exercise_from(form.items),
            4 => work_intent_from(form.items),
            _ => None,
        },
    }
}

fn claim_from(node: &Node) -> Option<Claim> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => {
                if form.items.len() == 1 {
                    Some(Claim::CostsNothing)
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

/// The custodian's statement a tree is, where it is one.
pub fn custody_from(node: &Node) -> Option<Custody> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => tie_from(form.items),
            1 => attempt_from(form.items),
            2 => withhold_from(form.items),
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

fn with_byte(so_far: Vec<u8>, byte: u8) -> Vec<u8> {
    let mut bytes = so_far;
    bytes.push(byte);
    bytes
}

/// These bytes after a first one.
fn after_byte(first: u8, rest: &[u8]) -> Vec<u8> {
    let mut out = with_byte(Vec::new(), first);
    let mut i: usize = 0;
    while i < rest.len() {
        out.push(rest[i]);
        i += 1;
    }
    out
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

fn integer_to(n: &Int) -> Node {
    match n {
        Int::Zero => natural_to(&Mag::zero()),
        Int::Of { sign, mag } => match sign {
            Sign::Pos => natural_to(mag.as_mag()),
            Sign::Neg => Node::Number {
                bytes: Text::of(after_byte(45, &numeral(mag.as_mag()))),
            },
        },
    }
}

fn rational_to(q: &Q) -> Node {
    match q {
        Q::Zero => pair(natural_to(&Mag::zero()), natural_to(&Mag::one())),
        Q::Of { sign, size } => pair(
            integer_to(&Int::Of {
                sign: *sign,
                mag: size.numer().clone(),
            }),
            natural_to(size.denom().as_mag()),
        ),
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

/// The lowercase hexadecimal digit of a number under sixteen. Half a byte is under sixteen,
/// and of such a number the remainder taken here is the number.
fn hex_digit(half: u8) -> u8 {
    if half < 10 {
        48 + half
    } else {
        87 + half % 16
    }
}

fn digest_to(digest: &Digest) -> Node {
    let bytes = digest.bytes();
    let mut written: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < bytes.len() {
        written.push(hex_digit(bytes[i] / 16));
        written.push(hex_digit(bytes[i] % 16));
        i += 1;
    }
    Node::Text {
        bytes: Text::of(written),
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

fn provision_to(provision: &ProvisionId) -> Node {
    pair(
        scoped_to(provision.source.id()),
        text_to(provision.locator.bytes()),
    )
}

fn agreements_to(agreements: &[Agreement]) -> Node {
    let mut items: Vec<Node> = Vec::new();
    let mut i: usize = 0;
    while i < agreements.len() {
        items.push(scoped_to(agreements[i].id()));
        i += 1;
    }
    array(items)
}

fn route_to(route: &Route) -> Node {
    let items = with_item(Vec::new(), scoped_to(route.account.id()));
    let items = with_item(items, agreements_to(&route.agreements));
    array(with_item(items, scoped_to(route.listing.id())))
}

fn work_to(kind: DeskWorkKind) -> Node {
    match kind {
        DeskWorkKind::Fetch => tag_to(0),
        DeskWorkKind::Inquire => tag_to(1),
        DeskWorkKind::AcquireSource => tag_to(2),
        DeskWorkKind::Compute => tag_to(3),
        DeskWorkKind::Train => tag_to(4),
    }
}

fn side_to(side: Side) -> Node {
    match side {
        Side::Buy => tag_to(0),
        Side::Sell => tag_to(1),
    }
}

fn intent_to(act: &Intent) -> Node {
    match act {
        Intent::Order {
            route,
            protocol,
            step,
            listing,
            side,
            price,
            quantity,
        } => {
            let items = with_item(Vec::new(), tag_to(0));
            let items = with_item(items, route_to(route));
            let items = with_item(items, scoped_to(protocol.id()));
            let items = with_item(items, scoped_to(step.id()));
            let items = with_item(items, scoped_to(listing.id()));
            let items = with_item(items, side_to(*side));
            let items = with_item(items, rational_to(price));
            array(with_item(items, rational_to(quantity)))
        }
        Intent::Cancel {
            route,
            protocol,
            step,
            target_interest,
        } => {
            let items = with_item(Vec::new(), tag_to(1));
            let items = with_item(items, route_to(route));
            let items = with_item(items, scoped_to(protocol.id()));
            let items = with_item(items, scoped_to(step.id()));
            array(with_item(items, scoped_to(target_interest)))
        }
        Intent::Transfer {
            rail,
            from_account,
            to_account,
            asset,
            moved,
        } => {
            let items = with_item(Vec::new(), tag_to(2));
            let items = with_item(items, scoped_to(rail.id()));
            let items = with_item(items, scoped_to(from_account.id()));
            let items = with_item(items, scoped_to(to_account.id()));
            let items = with_item(items, scoped_to(asset.id()));
            array(with_item(items, rational_to(moved)))
        }
        Intent::Exercise {
            account,
            agreement,
            provision,
        } => {
            let items = with_item(Vec::new(), tag_to(3));
            let items = with_item(items, scoped_to(account.id()));
            let items = with_item(items, scoped_to(agreement.id()));
            array(with_item(items, provision_to(provision)))
        }
        Intent::DeskWork {
            kind,
            cost_asset,
            max_cost,
        } => {
            let items = with_item(Vec::new(), tag_to(4));
            let items = with_item(items, work_to(*kind));
            let items = with_item(items, scoped_to(cost_asset.id()));
            array(with_item(items, rational_to(max_cost)))
        }
    }
}

fn claim_to(claim: &Claim) -> Node {
    match claim {
        Claim::CostsNothing => array(with_item(Vec::new(), tag_to(0))),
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
    }
}

#[cfg(test)]
mod tests {
    //! Claims about acts, the first law of the family, a deadline, and the form of an
    //! instruction and of the custodian's statements, read back.

    use super::{
        admits, custody_from, custody_to, instruction_from, instruction_to, within, Attempt,
        Claim, Custody, Deadline, Instruction, Intent, Returned, Tie, Why, Withhold,
    };
    use crate::evidence::BootClock;
    use crate::history::{DeskWorkKind, Side};
    use crate::name::{Agreement, Asset, Protocol, Scoped, Source, Step};
    use crate::num::{Mag, PosMag, Sign, Q};
    use crate::opt::Opt;
    use crate::schema::{Digest, ProvisionId, Route};
    use crate::text::Text;
    use crate::tree::Node;

    fn scoped(code: &str) -> Scoped {
        Scoped::of(b"a registry", code.as_bytes())
    }

    fn agreement(code: &str) -> Agreement {
        Agreement::of(scoped(code))
    }

    fn usd() -> Asset {
        Asset::of(scoped("USD"))
    }

    fn route() -> Route {
        Route {
            account: agreement("A"),
            agreements: vec![agreement("A"), agreement("a clearing house")],
            listing: agreement("a listing"),
        }
    }

    fn third() -> Q {
        Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(3).expect("three"))
    }

    fn order() -> Intent {
        Intent::Order {
            route: route(),
            protocol: Protocol::of(scoped("a book")),
            step: Step::of(scoped("create")),
            listing: agreement("a listing"),
            side: Side::Sell,
            price: third(),
            quantity: Q::from_u64(7),
        }
    }

    fn cancel() -> Intent {
        Intent::Cancel {
            route: route(),
            protocol: Protocol::of(scoped("a book")),
            step: Step::of(scoped("cancel")),
            target_interest: scoped("an order"),
        }
    }

    fn transfer() -> Intent {
        Intent::Transfer {
            rail: agreement("a rail"),
            from_account: agreement("A"),
            to_account: agreement("B"),
            asset: usd(),
            moved: Q::from_u64(5),
        }
    }

    fn exercise() -> Intent {
        Intent::Exercise {
            account: agreement("A"),
            agreement: agreement("an option"),
            provision: ProvisionId {
                source: Source::of(scoped("a rulebook")),
                locator: Text::from_bytes(b"Rule 7(b)"),
            },
        }
    }

    fn work(kind: DeskWorkKind, max_cost: Q) -> Intent {
        Intent::DeskWork {
            kind,
            cost_asset: usd(),
            max_cost,
        }
    }

    fn fetch() -> Intent {
        work(DeskWorkKind::Fetch, Q::zero())
    }

    fn every_act() -> Vec<Intent> {
        vec![
            order(),
            cancel(),
            transfer(),
            exercise(),
            work(DeskWorkKind::Train, third()),
            fetch(),
        ]
    }

    fn digest(id: u8) -> Digest {
        Digest::from_bytes(&[id; 32]).expect("32 bytes are a digest")
    }

    fn boot(of: &str) -> BootClock {
        BootClock {
            host: Text::from_bytes(b"a host"),
            boot: Text::from_bytes(of.as_bytes()),
            clock: Text::from_bytes(b"CLOCK_MONOTONIC_RAW"),
        }
    }

    fn by(last: u64) -> Deadline {
        Deadline {
            clock: boot("the first boot"),
            last: Mag::from_u64(last),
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
            claim: Claim::CostsNothing,
            deadline: by(1_700_000_000_000),
        }
    }

    /// Work that costs nothing is the desk's own work under a ceiling of zero. The law holds of
    /// no act that moves cash, and of no work under another ceiling.
    #[test]
    fn work_under_a_ceiling_of_zero_costs_nothing() {
        assert!(admits(&fetch(), &Claim::CostsNothing));
        assert!(admits(
            &work(DeskWorkKind::Train, Q::zero()),
            &Claim::CostsNothing
        ));
        let priced = work(DeskWorkKind::Fetch, third());
        for act in [priced, order(), cancel(), transfer(), exercise()] {
            assert!(!admits(&act, &Claim::CostsNothing));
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
            clock: Text::from_bytes(b"CLOCK_MONOTONIC"),
            ..first
        };
        assert!(!within(&by(100), &other_clock, &Mag::from_u64(1)));
    }

    /// Every instruction is read back from its own tree as itself, for every kind of act, first
    /// or issued after another.
    #[test]
    fn an_instruction_is_read_back_from_its_tree() {
        for act in every_act() {
            for follows in [&[][..], &[171][..]] {
                let stated = instruction(follows, act.clone());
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
            bytes: Text::from_bytes(digits.as_bytes()),
        }
    }

    fn text(written: &str) -> Node {
        Node::Text {
            bytes: Text::from_bytes(written.as_bytes()),
        }
    }

    /// The tree of the first instruction of this act, with one part of the act's form replaced.
    fn with_part(act: Intent, place: usize, part: Node) -> Node {
        let mut stated = items(instruction_to(&instruction(&[], act)));
        let mut form = items(stated.remove(1));
        form[place] = part;
        stated.insert(1, Node::Array { items: form });
        Node::Array { items: stated }
    }

    /// A tree that is not the form of an instruction is none: a side there is not, a kind of
    /// act there is not, a part missing or one too many, a head, a claim or a deadline there
    /// is not.
    #[test]
    fn a_tree_that_is_not_an_instruction_s_form_is_none() {
        // The control: a part replaced by an equal one is the instruction.
        assert!(
            instruction_from(&with_part(order(), 5, number("1")))
                == Some(instruction(&[], order()))
        );
        assert!(instruction_from(&with_part(order(), 5, number("2"))).is_none());
        assert!(instruction_from(&with_part(order(), 0, number("5"))).is_none());
        assert!(instruction_from(&with_part(order(), 6, number("1"))).is_none());
        // An order's parts under the number of a cancel.
        assert!(instruction_from(&with_part(order(), 0, number("1"))).is_none());
        let whole = || items(instruction_to(&instruction(&[], fetch())));
        let mut too_many = whole();
        too_many.push(Node::Null);
        assert!(instruction_from(&Node::Array { items: too_many }).is_none());
        let mut too_few = whole();
        too_few.pop();
        assert!(instruction_from(&Node::Array { items: too_few }).is_none());
        let mut no_head = whole();
        no_head[0] = number("0");
        assert!(instruction_from(&Node::Array { items: no_head }).is_none());
        let mut another_claim = whole();
        another_claim[2] = Node::Array {
            items: vec![number("1")],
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
        let clock = || {
            Node::Array {
                items: vec![text("a host"), text("the first boot"), text("CLOCK_MONOTONIC_RAW")],
            }
        };
        assert!(
            with_deadline(Node::Array {
                items: vec![clock(), number("1700000000000")]
            }) == Some(instruction(&[], fetch()))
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
                reason: Text::from_bytes(b"the connection was reset"),
            }),
            withhold(Why::Late {
                before: Mag::from_u64(2_000),
            }),
            withhold(Why::Unready {
                reason: Text::from_bytes(b"the stream ended"),
            }),
            withhold(Why::OutOfScope),
        ]
    }

    /// Every statement of the custodian's is read back from its own tree as itself: a tie with
    /// a key and without one, an attempt whose write returned whole and one that failed, and a
    /// withhold for each of its three reasons.
    #[test]
    fn a_custodian_s_statement_is_read_back_from_its_tree() {
        for statement in every_statement() {
            assert!(custody_from(&custody_to(&statement)) == Some(statement));
        }
    }

    /// A tree that is not the form of a custodian's statement is none: a kind there is not, a
    /// part missing or one too many, an identity that is no digest, a reading with a sign, and
    /// a why or a write's end there is not.
    #[test]
    fn a_tree_that_is_not_a_custodian_s_statement_is_none() {
        let tree_of = |at: usize| items(custody_to(&every_statement()[at]));
        let read = |parts: Vec<Node>| custody_from(&Node::Array { items: parts });
        // The control: the attempt's tree with its stream replaced by an equal one.
        let mut same = tree_of(2);
        same[2] = number("42");
        assert!(read(same) == Some(every_statement()[2].clone()));
        let mut another_kind = tree_of(0);
        another_kind[0] = number("3");
        assert!(read(another_kind).is_none());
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
