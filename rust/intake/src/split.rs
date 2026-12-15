//! The split between the exact state and the market.
//!
//! The desk keeps two kinds of state apart. The exact state (custody and the catalog: our accounts
//! and orders, the listings and their terms and lives) is folded from receipts in the sequencer's
//! order, each step linked into the publisher's chain; an order is admitted against it, and a
//! restart restores it. The market (books, prints, the series quotes are made from) changes far
//! faster than anything the exact state needs of it. Its latest state is in shared-memory cells,
//! written by the thread that reads each socket, with an entry for every change on the change feed
//! ([`tape::shm::cells`], [`tape::shm::changes`]). The tape records every frame of both.
//!
//! So a frame the declarations place on the market alone is never folded: no step exists for it,
//! the ring and the ops store never carry it, and no follower of the ring applies it. A frame
//! placed on custody or the catalog, alone or with the market, is folded, and its step keeps none
//! of the market's ops ([`view::Op::is_market`]). Session::reads and exact_only are the whole rule, the same
//! for capture's live fold, its restart, its spill to the tape, and every replay that must reach
//! the same steps and chain.

use view::{Op, Transition};

/// Keep only the exact state's ops in a step: every op that writes the market alone (a book, a
/// print, a subscription retirement) goes. Stream and session resets also retire ledger
/// evidence and stay in the ordered step. A step left with no op
/// keeps one that advances the cut, as a receipt's step always does.
pub fn exact_only(transition: &mut Transition) {
    transition.ops.retain(|op| !op.is_market());
    if transition.ops.is_empty() {
        transition.ops.push(Op::Advance);
    }
}
