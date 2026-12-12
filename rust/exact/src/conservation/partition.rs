//! A coverage witness for one required keeper coordinate and posting class.
//!
//! The caller binds the declared inventory of requirements, evidence and
//! issuer authority, just as for check_inception_coverage. All IDs are local
//! to one immutable evidence prefix. Scope identifies the origin, account,
//! asset or instrument, accounting coordinate and posting class together.
//! Keeper boundaries are order-interned: Before(t) < After(t). Thus even a
//! closed singleton has a nonempty half-open representation. No rounding
//! or synthetic successor timestamp is necessary. Physical sequence numbers
//! are compared only with the exclusive observation cut, never keeper time.
//!
//! The ledger is the independently folded, active inventory from inception.
//! An occurrence ID is a dense index of the native identity (not a hash or
//! page position); revision identifies the full applicable posting including
//! units and amount. The provider must retain the original version graph,
//! resolve withdrawal, conflict and ordered supersession at the same cut,
//! and supply every relevant current source, not just a convenient cover.
//! A later correction invalidates that binding and requires a new check.

use crate::certificate::{RejectReason, Verdict};
use alloc::vec::Vec;

pub struct Request {
    pub scope: u64,
    pub start: u64,
    pub end: u64,
    /// Keeper revision horizon for this attestation.
    pub as_of: u64,
    /// Physical receipt of the actual attestation.
    pub attested: u64,
    pub through: u64,
}

pub struct Entry {
    pub effective: u64,
    pub occurrence: usize,
    pub revision: u64,
}

pub struct Window {
    pub scope: u64,
    /// Restrict both endpoints and entries to the requested keeper period.
    pub start: u64,
    pub end: u64,
    /// Effective validity of the source in keeper revision order. A statement
    /// alone establishes only its own horizon, never intraday stability.
    pub issued: u64,
    pub stable_through: u64,
    /// Latest physical receipt among this window's evidence, including
    /// issuer evidence establishing coverage stability and the active tip.
    pub observed: u64,
    pub version: u64,
    pub active_version: u64,
    /// Lower bound of start in the independent ledger, checked below.
    pub first: usize,
    pub entries: Vec<Entry>,
}

fn valid_window(r: &Request, w: &Window, cursor: u64) -> bool {
    w.scope == r.scope
        && r.start <= w.start
        && w.start <= cursor
        && w.start < w.end
        && w.end <= r.end
        && w.issued <= r.as_of
        && r.as_of <= w.stable_through
        && w.observed < r.through
        && w.version == w.active_version
}

fn same(a: &Entry, b: &Entry) -> bool {
    a.occurrence == b.occurrence && a.effective == b.effective && a.revision == b.revision
}

fn before(a: &Entry, b: &Entry) -> bool {
    a.effective < b.effective || (a.effective == b.effective && a.occurrence < b.occurrence)
}

/// The inverse permutation proves uniqueness even if a second copy changes
/// effective time, avoiding a pairwise check across the full history.
fn valid_ledger(r: &Request, ledger: &[Entry], by_occurrence: &[usize]) -> bool {
    if ledger.len() != by_occurrence.len() {
        return false;
    }
    let mut i = 0;
    while i < ledger.len() {
        let e = &ledger[i];
        if e.effective < r.start || e.effective >= r.end || e.occurrence >= by_occurrence.len() {
            return false;
        }
        if by_occurrence[e.occurrence] != i {
            return false;
        }
        if i > 0 && !before(&ledger[i - 1], e) {
            return false;
        }
        i += 1;
    }
    true
}

fn first_at(ledger: &[Entry], w: &Window) -> bool {
    w.first <= ledger.len() && (w.first == 0 || ledger[w.first - 1].effective < w.start)
}

/// Both neighbors and every supplied entry are checked. Equality to a
/// common restriction enforces overlap consistency in both directions,
/// including an omitted posting, without re-summing the overlap.
fn matches_window(ledger: &[Entry], w: &Window) -> bool {
    let mut i = w.first;
    if !first_at(ledger, w) {
        return false;
    }
    let mut j = 0;
    loop {
        if j == w.entries.len() {
            return i == ledger.len() || ledger[i].effective >= w.end;
        }
        if i >= ledger.len() {
            return false;
        }
        let e = &ledger[i];
        if e.effective < w.start || e.effective >= w.end || !same(e, &w.entries[j]) {
            return false;
        }
        i += 1;
        j += 1;
    }
}

/// O(ledger + windows + reported entries) time, constant auxiliary storage.
/// Only coverage is established. A nonempty range with no postings still
/// requires an explicit complete witness. Return the covered attestation
/// for check_attestation_binding, never the date of the last receipt.
pub fn check_history_partition(
    r: &Request,
    ledger: &[Entry],
    by_occurrence: &[usize],
    windows: &[Window],
) -> Verdict<u64> {
    if r.start >= r.end || r.attested >= r.through {
        return Verdict::Rejected {
            reason: RejectReason::IncompleteHistory,
        };
    }
    if !valid_ledger(r, ledger, by_occurrence) {
        return Verdict::Rejected {
            reason: RejectReason::AccountConflict,
        };
    }
    let mut cursor = r.start;
    let mut i = 0;
    loop {
        if i == windows.len() {
            if cursor != r.end {
                return Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                };
            }
            return Verdict::Established {
                checked: r.attested,
            };
        }
        let w = &windows[i];
        if !valid_window(r, w, cursor) {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        }
        if !matches_window(ledger, w) {
            return Verdict::Rejected {
                reason: RejectReason::AccountConflict,
            };
        }
        if cursor < w.end {
            cursor = w.end;
        }
        i += 1;
    }
}
