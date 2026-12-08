//! The desk's acts: what the desk can do, its instruction of one act, what establishes the
//! instruction's claim, and the hand-off the fold releases.
//!
//! ## An act
//!
//! `Intent` is `Query.lean`'s, one for one, without its key: an order, a cancel, a transfer,
//! an exercise, the desk's own paid work. It holds no instant, since the fold takes the
//! instant of an act from the record that instructs it. It holds no identity either: an act's
//! identity is its instruction's.
//!
//! ## An instruction
//!
//! An instruction is the desk's own statement: this act, under this mandate of the
//! principal's (by its digest), resting on this claim. The desk is a writer with a log of its
//! own, and it issues an instruction as the principal issues a statement, by one append: the
//! desk signs it with a key of its own against the head of that log, so an instruction names
//! the instruction it was issued after (the first names none). Its identity is the digest of
//! its signed bytes, which the leaf that verified the signature supplies with the attester.
//! The desk's key authorizes nothing: what an act may do is for the principal's mandate to
//! say.
//!
//! So the same bytes observed again are the same instruction, and any other bytes are
//! another act, judged by the same law. No two acts can have one identity. That the desk's
//! log has one successor to each head is for the desk's software to hold where it signs. No
//! law reads the desk's order, so the kernel has no rule for a log that broke it: each
//! instruction it holds is an act under the one law.
//!
//! An instruction is a record like any other, and the fold believes nothing in it. On
//! applying an instruction's record the fold itself
//!
//! 1. holds that the desk attested it, so that appending to the tape is not instructing;
//! 2. establishes the claim of the act (`established`), which gives what the act is to be
//!    charged: its notional, the most it can lose, and what that rests on;
//! 3. asks the principal's authority whether the mandate named authorizes that
//!    (`authority::authorized_under`), at the cut the record is on the tape and at the
//!    instant of its stamp;
//! 4. and only then charges the mandate and releases the hand-off.
//!
//! An instruction states no charge, since the fold computes it: a statement has no field the
//! view determines. Usage of a mandate is therefore a fold of the instructions admitted, and
//! recovery after a restart is the fold.
//!
//! ## A claim
//!
//! A claim names the law whose hypotheses an instruction asserts of its act. The laws are a
//! family, each a theorem of `Query.lean` or `Statement.lean`, and a member is here once what
//! it reads is something the view holds. One is, so far:
//!
//! - **work that costs nothing**: the desk's own work under a ceiling of zero. Nobody is
//!   paid, so no pool is drawn on at any prefix and nothing can be lost. This is the law
//!   under which the desk's reads of the world (a subscription, a paged read, a fetch) are
//!   acts like any other, mandated and handed off.
//!
//! The laws for an act that moves cash (an order, a cancel, a transfer, an exercise, priced
//! work) read terms (a fee, an admission rule, what a keeper's attested projection is), and
//! come with the terms. Until a law is here, no instruction of an act that needs it is
//! admitted: there is no claim it could name.
//!
//! ## A hand-off
//!
//! `Handoff` is the right to put one act on the wire, once. It has one constructor, called by
//! the fold where it admits an instruction; it cannot be copied; and it owns the act it is of
//! and the act's identity, so the bytes sent are encoded from it and from nothing beside it.
//! On the wire the act's key is that identity in the venue's key form, a term of the venue's
//! protocol. Where a venue assigns the key itself as the act is sent, the key is the one
//! requested, and the identity also goes in the field the venue echoes back.
//!
//! ## A tie
//!
//! The custodian, the one process that holds the venue's keys and sockets, ties a hand-off
//! before its bytes leave: it appends to a channel of its own, and syncs, its statement that
//! the act goes under this key of the venue's (`Tie`). A hand-off a tie names is spent, and is
//! never sent again, whatever follows: a death between the tie and the bytes leaves the tie on
//! the tape. Whether the venue performed the act is then the venue's own log under that key,
//! read like any other log, by its own step or by a read-back. A retry is a new instruction,
//! charged as a new attempt.
//!
//! ## The instant of an act
//!
//! The kernel reads no clock. The instant of an act is its record's stamp on the host's wall
//! clock, widened by the bound within which the desk's operator holds that clock to universal
//! time (`WallClock`). The bound is given with the desk, as the descriptions and the writers
//! are, until a law reads it from the clock exchanges on the tape.
//!
//! ## Where this differs from the Lean
//!
//! - `Query.lean`'s `Intent` carries an `idempotencyKey` the policy picks. Here an act's
//!   identity is its instruction's, the digest of the bytes the desk signed. A key beside it
//!   would be a second identity of one act, under which two acts could stand.
//! - `History.lean`'s `DeskEntry` states `worstLossCharge` and `cutDigest`. Here the charge
//!   is what the fold establishes, and the cut is the record's place.
//! - `DeskEntry` holds an order's step and fields, which cannot hold a cancel's target or a
//!   transfer's accounts. An instruction holds the `Intent` itself.
//! - `Intent.deskWork` names no account that pays, so priced work has no law until it does.

use alloc::vec::Vec;

use crate::authority::{
    agreement_from, array, asset_from, authorized_under, digest_from, digest_to, exactly,
    handoff_recheck_authorized, head_from, head_to, kinded, protocol_from, provision_from,
    provision_to, rational_from, rational_to, route_from, route_to, scoped_from, scoped_to,
    signed_part, step_from, tag_from, tag_to, with_item, work_from, work_to, ActScope,
    AuthorityState, ClaimBasis, Dispatch,
};
use crate::description::Code;
use crate::evidence::{Attested, Stamp};
use crate::history::{DeskWorkKind, Side};
use crate::instant::{Precision, UtcInstant};
use crate::name::{Agreement, Asset, Clock, Protocol, Scoped, Step};
use crate::num::{Mag, PosMag, Q};
use crate::opt::Opt;
use crate::schema::{Digest, ProvisionId, Route};
use crate::tree::Node;

/// One act of the desk. `Query.lean`'s `Intent`, without its key.
#[derive(Clone, PartialEq, Eq)]
#[allow(
    clippy::large_enum_variant,
    reason = "an act is stated once, checked once and handed off once"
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

impl Intent {
    /// The scope a mandate must cover for this act. `Intent.actScope`.
    pub fn act_scope(&self) -> ActScope {
        match self {
            Intent::Order {
                route,
                protocol,
                step,
                listing: _,
                side: _,
                price: _,
                quantity: _,
            } => ActScope::OrderOnRoute {
                route: route.clone(),
                protocol: protocol.clone(),
                step: step.clone(),
            },
            Intent::Cancel {
                route,
                protocol,
                step: _,
                target_interest: _,
            } => ActScope::CancelOnRoute {
                route: route.clone(),
                protocol: protocol.clone(),
            },
            Intent::Transfer {
                rail,
                from_account,
                to_account,
                asset,
                moved: _,
            } => ActScope::TransferOnRail {
                rail: rail.clone(),
                from_account: from_account.clone(),
                to_account: to_account.clone(),
                asset: asset.clone(),
            },
            Intent::Exercise {
                account,
                agreement,
                provision,
            } => ActScope::Exercise {
                account: account.clone(),
                agreement: agreement.clone(),
                provision: provision.clone(),
            },
            Intent::DeskWork {
                kind,
                cost_asset,
                max_cost: _,
            } => ActScope::DeskWork {
                kind: *kind,
                cost_asset: cost_asset.clone(),
            },
        }
    }
}

/// What an instruction rests on: the law whose hypotheses it asserts of its act.
#[derive(Clone, PartialEq, Eq)]
pub enum Claim {
    /// The act is the desk's own work under a ceiling of zero, so nobody is paid, no pool is
    /// drawn on and nothing can be lost.
    CostsNothing,
}

/// An instruction: the instruction of the desk's it was issued after, by the digest of its
/// signed bytes, where it is not the first; the act; the mandate of the principal's it is
/// under, by the digest of that mandate's signed bytes; and the claim it rests on.
#[derive(Clone, PartialEq, Eq)]
pub struct Instruction {
    pub follows: Opt<Digest>,
    pub act: Intent,
    pub mandate: Digest,
    pub claim: Claim,
}

/// What a law establishes of an act: its notional, the most it can lose, and what that rests
/// on.
pub struct Bound {
    pub notional: Q,
    pub worst_loss: Q,
    pub basis: ClaimBasis,
}

/// The bound of work that costs nothing, where the act is the desk's own work under a ceiling
/// of zero.
fn of_free_work(act: &Intent) -> Opt<Bound> {
    match act {
        Intent::DeskWork {
            kind: _,
            cost_asset: _,
            max_cost,
        } => {
            if max_cost.is_zero() {
                Opt::Some {
                    value: Bound {
                        notional: Q::zero(),
                        worst_loss: Q::zero(),
                        basis: ClaimBasis::Certified,
                    },
                }
            } else {
                Opt::None
            }
        }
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
        } => Opt::None,
    }
}

/// What a claim establishes of an act, where the claim's law holds of it.
pub fn established(act: &Intent, claim: &Claim) -> Opt<Bound> {
    match claim {
        Claim::CostsNothing => of_free_work(act),
    }
}

/// Whether the fold admits an instruction at a cut and an instant: its claim is established
/// of its act, and the mandate it names authorizes the act as that claim bounds it. Gives the
/// most the act can lose, which is what the mandate is charged.
pub fn admitted(
    auth: &AuthorityState,
    instruction: &Instruction,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> Opt<Q> {
    match established(&instruction.act, &instruction.claim) {
        Opt::Some { value } => {
            let Bound {
                notional,
                worst_loss,
                basis,
            } = value;
            let dispatch = Dispatch {
                act: instruction.act.act_scope(),
                notional,
                worst_loss: worst_loss.clone(),
                basis,
            };
            if authorized_under(auth, &instruction.mandate, &dispatch, cut, at_utc) {
                Opt::Some { value: worst_loss }
            } else {
                Opt::None
            }
        }
        Opt::None => Opt::None,
    }
}

/// One instruction as the desk's log holds it: what was stated, the place of its record, who
/// attested it and the digest of what they signed where anyone did, and whether the fold
/// admitted it.
pub struct Instructed {
    stated: Instruction,
    position: Mag,
    attested: Opt<Attested>,
    admitted: bool,
}

impl Instructed {
    pub(crate) fn of(
        stated: Instruction,
        position: Mag,
        attested: Opt<Attested>,
        admitted: bool,
    ) -> Instructed {
        Instructed {
            stated,
            position,
            attested,
            admitted,
        }
    }

    pub fn stated(&self) -> &Instruction {
        &self.stated
    }

    pub fn position(&self) -> &Mag {
        &self.position
    }

    /// Who attested it and the digest of what they signed, where anyone did. Where the desk
    /// attested it, the digest is the instruction's identity.
    pub fn attested(&self) -> &Opt<Attested> {
        &self.attested
    }

    /// Whether the fold admitted it: charged its mandate and released its hand-off.
    pub fn admitted(&self) -> bool {
        self.admitted
    }
}

fn either(left: bool, right: bool) -> bool {
    if left {
        true
    } else {
        right
    }
}

/// Whether a held instruction is the one these signed bytes are, attested the same.
fn is_it(entry: &Instructed, attested: &Attested) -> bool {
    match &entry.attested {
        Opt::Some { value } => *value == *attested,
        Opt::None => false,
    }
}

/// Whether an instruction is already held: the same signed bytes, attested the same.
pub fn held_already(held: &[Instructed], attested: &Attested) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < held.len() {
        let same = is_it(&held[i], attested);
        found = either(found, same);
        i += 1;
    }
    found
}

/// The right to put one act on the wire, once: the act, the mandate it was charged to, the
/// instruction it is the hand-off of, and the place of that instruction's record.
pub struct Handoff {
    act: Intent,
    mandate: Digest,
    instruction: Digest,
    instructed_at: Mag,
}

impl Handoff {
    /// The hand-off of an instruction the fold has admitted, whose signed bytes have this
    /// digest. The fold calls this, and nothing else does.
    pub(crate) fn release(instruction: &Instruction, identity: &Digest, position: &Mag) -> Handoff {
        Handoff {
            act: instruction.act.clone(),
            mandate: instruction.mandate.clone(),
            instruction: identity.clone(),
            instructed_at: position.clone(),
        }
    }

    pub fn act(&self) -> &Intent {
        &self.act
    }

    pub fn mandate(&self) -> &Digest {
        &self.mandate
    }

    /// The instruction it is the hand-off of, by the digest of the bytes the desk signed: the
    /// act's identity, whose form on the wire is the act's key.
    pub fn instruction(&self) -> &Digest {
        &self.instruction
    }

    pub fn instructed_at(&self) -> &Mag {
        &self.instructed_at
    }
}

/// The custodian's statement that the act of a hand-off goes under a key of the venue's: the
/// instruction's identity, and the key.
#[derive(Clone, PartialEq, Eq)]
pub struct Tie {
    pub instruction: Digest,
    pub key: Scoped,
}

fn is_of_it(tie: &Tie, instruction: &Digest) -> bool {
    tie.instruction == *instruction
}

/// Whether a tie among these names this instruction.
pub fn tied(ties: &[Tie], instruction: &Digest) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < ties.len() {
        let names_it = is_of_it(&ties[i], instruction);
        found = either(found, names_it);
        i += 1;
    }
    found
}

/// Whether a hand-off may still be put on the wire at a cut and an instant: the mandate it
/// was charged to still stands for its act. Nothing is charged again.
pub fn still_authorized(
    auth: &AuthorityState,
    handoff: &Handoff,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    handoff_recheck_authorized(
        auth,
        &handoff.mandate,
        &handoff.act.act_scope(),
        cut,
        at_utc,
    )
}

/// The host's wall clock as the desk's operator holds it: its name, and the bound in
/// nanoseconds within which it is held to universal time.
pub struct WallClock {
    pub clock: Code,
    pub within_ns: Mag,
}

impl WallClock {
    /// The instant a stamp's wall reading stands for: every instant within the bound of it.
    pub fn instant_of(&self, stamp: &Stamp) -> UtcInstant {
        let earliest = stamp.wall_ns.difference(&self.within_ns);
        let width = PosMag::after(&self.within_ns.add(&self.within_ns));
        UtcInstant::on(
            Clock::of(Scoped::of(
                self.clock.registry.bytes(),
                self.clock.code.bytes(),
            )),
            earliest,
            Precision::of(width),
        )
    }
}

// The form of an instruction: reading a tree. A product is an array of its parts in order and
// a sum is a number that says which, as in `authority`.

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

/// The instruction a tree is, where it is one: the instruction it was issued after, the act,
/// the mandate's digest, and the claim.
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
    let mandate = match digest_from(&items[2]) {
        Some(mandate) => mandate,
        None => return None,
    };
    match claim_from(&items[3]) {
        Some(claim) => Some(Instruction {
            follows,
            act,
            mandate,
            claim,
        }),
        None => None,
    }
}

/// The tie a tree is, where it is one: the instruction's identity, and the venue's key.
pub fn tie_from(node: &Node) -> Option<Tie> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let instruction = match digest_from(&items[0]) {
        Some(instruction) => instruction,
        None => return None,
    };
    match scoped_from(&items[1]) {
        Some(key) => Some(Tie { instruction, key }),
        None => None,
    }
}

/// What a frame on the desk's channel instructs, where it is an instruction beside its
/// attestation's bytes.
pub fn desk_stated(root: &Node) -> Option<Instruction> {
    match signed_part(root) {
        Some(part) => instruction_from(part),
        None => None,
    }
}

// The form of an instruction: writing a tree.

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

/// The tree of a tie.
pub fn tie_to(tie: &Tie) -> Node {
    let items = with_item(Vec::new(), digest_to(&tie.instruction));
    array(with_item(items, scoped_to(&tie.key)))
}

/// The tree of an instruction.
pub fn instruction_to(instruction: &Instruction) -> Node {
    let items = with_item(Vec::new(), head_to(&instruction.follows));
    let items = with_item(items, intent_to(&instruction.act));
    let items = with_item(items, digest_to(&instruction.mandate));
    array(with_item(items, claim_to(&instruction.claim)))
}

#[cfg(test)]
mod tests {
    //! Claims about acts, the first law of the family, an instruction's identity, the instant
    //! of an act, and the form of an instruction and of its frame, read back.

    use super::{
        desk_stated, established, held_already, instruction_from, instruction_to, tie_from, tie_to,
        tied, Claim, Instructed, Instruction, Intent, Tie, WallClock,
    };
    use crate::authority::{ActScope, ClaimBasis};
    use crate::description::Code;
    use crate::evidence::{Attested, Stamp};
    use crate::history::{DeskWorkKind, Side};
    use crate::instant::{Precision, UtcInstant};
    use crate::name::{Agreement, Asset, Clock, Party, Protocol, Scoped, Source, Step};
    use crate::num::{Int, Mag, PosMag, Sign, Q};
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

    /// An instruction of an act under the mandate of digest 1, issued after the instruction of
    /// this digest where after any.
    fn instruction(follows: &[u8], act: Intent) -> Instruction {
        let follows = match follows {
            [] => Opt::None,
            [id] => Opt::Some { value: digest(*id) },
            _ => panic!("an instruction follows one"),
        };
        Instruction {
            follows,
            act,
            mandate: digest(1),
            claim: Claim::CostsNothing,
        }
    }

    /// Attested by a party, as the signed bytes of this digest.
    fn by(party: &str, id: u8) -> Attested {
        Attested::of(Party::of(scoped(party)), digest(id))
    }

    /// Each act's scope is the scope of its kind, of its own route, accounts and assets, and
    /// a cancel's is a cancel's. `Intent.actScope`.
    #[test]
    fn an_act_s_scope_is_of_its_kind() {
        assert!(matches!(
            order().act_scope(),
            ActScope::OrderOnRoute { route: of, .. } if of == route()
        ));
        assert!(matches!(
            cancel().act_scope(),
            ActScope::CancelOnRoute { route: of, .. } if of == route()
        ));
        assert!(matches!(
            transfer().act_scope(),
            ActScope::TransferOnRail { from_account, to_account, .. }
                if from_account == agreement("A") && to_account == agreement("B")
        ));
        assert!(matches!(
            exercise().act_scope(),
            ActScope::Exercise { account, .. } if account == agreement("A")
        ));
        assert!(matches!(
            fetch().act_scope(),
            ActScope::DeskWork { kind: DeskWorkKind::Fetch, cost_asset } if cost_asset == usd()
        ));
    }

    /// Work that costs nothing is the desk's own work under a ceiling of zero: its notional
    /// and the most it can lose are zero, certified. The law holds of no act that moves cash.
    #[test]
    fn work_under_a_ceiling_of_zero_costs_nothing() {
        match established(&fetch(), &Claim::CostsNothing) {
            Opt::Some { value } => {
                assert!(value.notional.is_zero() && value.worst_loss.is_zero());
                assert!(value.basis == ClaimBasis::Certified);
            }
            Opt::None => panic!("a fetch under a ceiling of zero costs nothing"),
        }
        let train_for_free = work(DeskWorkKind::Train, Q::zero());
        assert!(matches!(
            established(&train_for_free, &Claim::CostsNothing),
            Opt::Some { .. }
        ));
        // Work under any other ceiling may cost, and every other kind of act moves cash.
        let priced = work(DeskWorkKind::Fetch, third());
        for act in [priced, order(), cancel(), transfer(), exercise()] {
            assert!(matches!(established(&act, &Claim::CostsNothing), Opt::None));
        }
    }

    /// An instruction is its signed bytes: the same attestation again is the instruction
    /// held. Another digest, or the same digest attested by another party, is not.
    #[test]
    fn an_instruction_is_its_signed_bytes() {
        let held = vec![
            Instructed::of(
                instruction(&[], fetch()),
                Mag::from_u64(3),
                Opt::Some {
                    value: by("the desk", 11),
                },
                true,
            ),
            Instructed::of(
                instruction(&[11], order()),
                Mag::from_u64(4),
                Opt::Some {
                    value: by("the desk", 12),
                },
                false,
            ),
            Instructed::of(
                instruction(&[], fetch()),
                Mag::from_u64(5),
                Opt::None,
                false,
            ),
        ];
        assert!(held_already(&held, &by("the desk", 11)));
        assert!(held_already(&held, &by("the desk", 12)));
        assert!(!held_already(&held, &by("the desk", 13)));
        assert!(!held_already(&held, &by("another", 11)));
        assert!(!held_already(&[], &by("the desk", 11)));
    }

    /// The instant of a stamp is every instant within the clock's bound of its wall reading,
    /// and an instant before the epoch where the bound reaches past it.
    #[test]
    fn a_stamp_stands_for_the_instants_within_the_clock_s_bound() {
        let wall = WallClock {
            clock: Code {
                registry: Text::from_bytes(b"clock"),
                code: Text::from_bytes(b"the host's wall clock"),
            },
            within_ns: Mag::from_u64(1_000),
        };
        let reading = |ticks: Int, step: u64| {
            UtcInstant::on(
                Clock::of(Scoped::of(b"clock", b"the host's wall clock")),
                ticks,
                Precision::of(PosMag::from_u64(step).expect("a step is not zero")),
            )
        };
        let at = |wall_ns: u64| {
            wall.instant_of(&Stamp {
                wall_ns: Mag::from_u64(wall_ns),
                monotonic_ns: Mag::zero(),
            })
        };
        // From 700 to 2,700, both included: 2,001 nanoseconds.
        assert!(at(1_700) == reading(Int::of(Sign::Pos, Mag::from_u64(700)), 2_001));
        assert!(at(400) == reading(Int::of(Sign::Neg, Mag::from_u64(600)), 2_001));
        // A clock held exactly stands for the one nanosecond it reads.
        let exact = WallClock {
            clock: Code {
                registry: Text::from_bytes(b"clock"),
                code: Text::from_bytes(b"the host's wall clock"),
            },
            within_ns: Mag::zero(),
        };
        let read = exact.instant_of(&Stamp {
            wall_ns: Mag::from_u64(1_700),
            monotonic_ns: Mag::zero(),
        });
        assert!(read == reading(Int::of(Sign::Pos, Mag::from_u64(1_700)), 1));
    }

    /// Every instruction is read back from its own tree as itself, for every kind of act,
    /// first or issued after another.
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

    /// The tree of the first instruction of this act, with one part of the act's form
    /// replaced.
    fn with_part(act: Intent, place: usize, part: Node) -> Node {
        let mut stated = items(instruction_to(&instruction(&[], act)));
        let mut form = items(stated.remove(1));
        form[place] = part;
        stated.insert(1, Node::Array { items: form });
        Node::Array { items: stated }
    }

    /// A tree that is not the form of an instruction is none: a side there is not, a kind of
    /// act there is not, a part missing or one too many, a head, a mandate or a claim there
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
        another_claim[3] = Node::Array {
            items: vec![number("1")],
        };
        assert!(instruction_from(&Node::Array {
            items: another_claim
        })
        .is_none());
        let mut no_mandate = whole();
        no_mandate[2] = text("01");
        assert!(instruction_from(&Node::Array { items: no_mandate }).is_none());
        assert!(instruction_from(&Node::Null).is_none());
    }

    /// A tie is read back from its tree as itself, and names the one instruction it ties. A
    /// tree that is not a tie's form is none.
    #[test]
    fn a_tie_names_the_instruction_it_ties() {
        let tie = Tie {
            instruction: digest(11),
            key: scoped("a client order id"),
        };
        assert!(tie_from(&tie_to(&tie)) == Some(tie.clone()));
        let ties = vec![tie];
        assert!(tied(&ties, &digest(11)));
        assert!(!tied(&ties, &digest(12)));
        assert!(!tied(&[], &digest(11)));
        let mut parts = items(tie_to(&ties[0]));
        parts.pop();
        assert!(tie_from(&Node::Array { items: parts }).is_none());
        let mut not_a_digest = items(tie_to(&ties[0]));
        not_a_digest[0] = text("11");
        assert!(tie_from(&Node::Array {
            items: not_a_digest
        })
        .is_none());
        assert!(tie_from(&Node::Null).is_none());
    }

    /// A frame on the desk's channel is an instruction beside its attestation's bytes, both.
    #[test]
    fn a_desk_s_frame_is_an_instruction_and_its_attestation() {
        let framed = |parts: Vec<Node>| desk_stated(&Node::Array { items: parts });
        let said = || instruction_to(&instruction(&[], fetch()));
        assert!(framed(vec![said(), text("a signature")]) == Some(instruction(&[], fetch())));
        assert!(framed(vec![said()]).is_none());
        assert!(framed(vec![said(), Node::Null]).is_none());
        assert!(framed(vec![text("a signature"), said()]).is_none());
        assert!(framed(vec![said(), text("a signature"), text("a signature")]).is_none());
        assert!(desk_stated(&said()).is_none());
    }
}
