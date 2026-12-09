//! What a state is of: the thing a mechanism's log is about.
//!
//! Every log the world writes is about one thing, named in the kernel's own names (`Mechanism`
//! in `exact::history`): the agreement a venue lists, a keeper keeps, a rail moves on, a power is
//! exercised on, or its parties constitute; the source an issuer issues; the quantity a
//! publisher reports. That thing is a subject, and a record moves the state of the subject its
//! log is about and of no other. So a listing's book, its trades, its terms and the fix of its
//! payout are records of one subject, and the fix is read against the state that saw the book.
//!
//! The desk's own log is about the desk, and each of its acts moves the desk. An act is also a
//! statement about what it asks something of, the listing it would trade and the account it would
//! act for, so it moves those as well: a listing's state is the state of a listing the desk has an
//! order in, from the moment the write may have reached the venue.
//!
//! A subject is kept under the bytes its names read back, for storage alone: no value the state
//! computes depends on the order those bytes give.

use exact::history::Written;
use exact::name::{Agreement, Party, Quantity, Scoped, Source};

/// The bytes a quantity is kept under, where the state relates an agreement's terms to the
/// reports of what they name. Storage alone: no value the state computes depends on their order.
pub(crate) fn quantity_key(quantity: &Quantity) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    put_scoped(&mut out, quantity.id());
    out
}

/// The thing a mechanism's log is about.
#[derive(Clone, PartialEq, Eq)]
pub enum Subject {
    /// A listing, an account, a rail, an agreement a power is exercised on, or one its parties
    /// constitute.
    Agreement(Agreement),
    /// A source, which an issuer issues and withdraws versions of.
    Source(Source),
    /// A quantity, as one publisher reports it.
    Reported { party: Party, quantity: Quantity },
    /// The desk itself: the log of its own acts, which it writes.
    Desk,
}

impl Subject {
    /// The subject of the log an entry is written in.
    pub fn of(written: &Written) -> Subject {
        match written {
            Written::Publisher {
                party,
                quantity,
                entry: _,
            } => Subject::Reported {
                party: party.clone(),
                quantity: quantity.clone(),
            },
            Written::Power {
                agreement,
                provision: _,
                entry: _,
            } => Subject::Agreement(agreement.clone()),
            Written::Venue { listing, entry: _ } => Subject::Agreement(listing.clone()),
            Written::Rail {
                rail_agreement,
                entry: _,
            } => Subject::Agreement(rail_agreement.clone()),
            Written::Keeper { account, entry: _ } => Subject::Agreement(account.clone()),
            Written::Issuer { source, entry: _ } => Subject::Source(source.clone()),
            Written::Parties {
                agreement,
                entry: _,
            } => Subject::Agreement(agreement.clone()),
        }
    }

    /// The bytes the subject is kept under: a tag for its kind, then each of its names as its
    /// registry and its code, each with its length before it, so that no two subjects share
    /// them.
    pub(crate) fn key(&self) -> Vec<u8> {
        let mut out: Vec<u8> = Vec::new();
        match self {
            Subject::Agreement(agreement) => {
                out.push(0);
                put_scoped(&mut out, agreement.id());
            }
            Subject::Source(source) => {
                out.push(1);
                put_scoped(&mut out, source.id());
            }
            Subject::Reported { party, quantity } => {
                out.push(2);
                put_scoped(&mut out, party.id());
                put_scoped(&mut out, quantity.id());
            }
            Subject::Desk => out.push(3),
        }
        out
    }

    /// How many bytes its names hold.
    pub(crate) fn name_bytes(&self) -> usize {
        let of = |s: &Scoped| s.registry().len() + s.code().len();
        match self {
            Subject::Agreement(agreement) => of(agreement.id()),
            Subject::Source(source) => of(source.id()),
            Subject::Reported { party, quantity } => of(party.id()) + of(quantity.id()),
            Subject::Desk => 0,
        }
    }
}

pub(crate) fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&bytes.len().to_le_bytes());
    out.extend_from_slice(bytes);
}

pub(crate) fn put_scoped(out: &mut Vec<u8>, scoped: &Scoped) {
    put_bytes(out, scoped.registry());
    put_bytes(out, scoped.code());
}
