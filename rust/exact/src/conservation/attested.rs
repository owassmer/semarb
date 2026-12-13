//! Cash conservation at one keeper attestation, placed on the keeper's own clock.
//!
//! A balance is compared with the postings it includes, and which postings those are is a fact
//! of the venue's clock and order, never of the order our replies arrived in. A balance stated
//! `as_of` an instant includes exactly the postings booked at or before one point inside that
//! instant's interval: a posting booked wholly before the interval is in it, one booked wholly
//! after is not, and one whose booking interval meets the balance's is *tied*. When the tied
//! postings are totally ordered (by their own instants, or by their stream's stated sequence),
//! the balance can only include a prefix of that order, so it is compared with each prefix; when
//! they are not, nothing decides which of them it holds and the attestation stays pending. A
//! balance that names the last posting it includes is placed by that name alone.
//!
//! Every reading of a balance is checked from inception: the sum of the postings it includes,
//! from zero, against the stated amount, once every declared stream is covered through the
//! attestation. An earlier attestation that held is not needed to check a later one; a later one
//! that is still pending does not undo an earlier one that held.

use alloc::vec::Vec;

use crate::certificate::{RejectReason, Verdict, WitnessKind, WitnessLoc};
use crate::instant::UtcInstant;
use crate::num::{Cmp, Mag, Q};
use crate::opt::Opt;

use super::{check_inception_coverage, CoverageRequirement, HistoryCoverage};

/// A record's place in a stream whose keeper numbers its records: the stream, as the caller's
/// interner names it, and the keeper's number for the record.
#[derive(Clone, PartialEq, Eq)]
pub struct StreamOrder {
    pub stream: u64,
    pub sequence: Mag,
}

/// One cash posting: its signed amount, the instant its record changed the balance on the
/// keeper's clock (the field its stream's declaration cites), and its place in its stream where
/// the keeper states one. A stream that states neither leaves both absent; nothing is supplied.
#[derive(Clone, PartialEq, Eq)]
pub struct BookedPosting {
    pub amount: Q,
    pub booked: Opt<UtcInstant>,
    pub order: Opt<StreamOrder>,
}

/// A keeper's statement of an account's cash and of which postings it includes: by the instant
/// it is stated at on the keeper's clock, or by the last posting it includes (an index into the
/// postings it is checked against), or both.
#[derive(Clone, PartialEq, Eq)]
pub struct CashAttestation {
    pub amount: Q,
    pub as_of: Opt<UtcInstant>,
    pub last_included: Opt<usize>,
}

/// Two instants on one clock, the first wholly before the second begins.
fn wholly_before(first: &UtcInstant, second: &UtcInstant) -> bool {
    if first.clock() == second.clock() {
        first.strictly_before(second)
    } else {
        false
    }
}

/// Both booked on one clock, the first's interval wholly before the second's.
fn booked_before(first: &BookedPosting, second: &BookedPosting) -> bool {
    match &first.booked {
        Opt::None => false,
        Opt::Some { value: a } => match &second.booked {
            Opt::None => false,
            Opt::Some { value: b } => wholly_before(a, b),
        },
    }
}

/// Two places in one stream, the first numbered lower.
fn numbered_before(first: &StreamOrder, second: &StreamOrder) -> bool {
    if first.stream == second.stream {
        match first.sequence.compare(&second.sequence) {
            Cmp::Less => true,
            Cmp::Equal | Cmp::Greater => false,
        }
    } else {
        false
    }
}

/// Both in one numbered stream, the first numbered lower.
fn sequenced_before(first: &BookedPosting, second: &BookedPosting) -> bool {
    match &first.order {
        Opt::None => false,
        Opt::Some { value: a } => match &second.order {
            Opt::None => false,
            Opt::Some { value: b } => numbered_before(a, b),
        },
    }
}

/// The keeper's own statement that `first` was booked before `second`: by instants on one clock
/// whose intervals do not meet, or by their places in one numbered stream.
fn stated_before(first: &BookedPosting, second: &BookedPosting) -> bool {
    if booked_before(first, second) {
        return true;
    }
    sequenced_before(first, second)
}

/// Exactly one of the two is stated to come first. Two statements that contradict each other
/// order nothing.
fn ordered(first: &BookedPosting, second: &BookedPosting) -> bool {
    let forward = stated_before(first, second);
    let backward = stated_before(second, first);
    if forward {
        !backward
    } else {
        backward
    }
}

/// Where a posting stands against the instant a balance is stated at.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Placement {
    /// Booked wholly before the balance's instant: the balance includes it.
    Included,
    /// Booked wholly after it: the balance does not.
    Excluded,
    /// Its booking meets the balance's instant, or the keeper states no booking instant for it.
    Tied,
}

pub fn place(posting: &BookedPosting, as_of: &UtcInstant) -> Placement {
    match &posting.booked {
        Opt::None => Placement::Tied,
        Opt::Some { value } => {
            if wholly_before(value, as_of) {
                Placement::Included
            } else if wholly_before(as_of, value) {
                Placement::Excluded
            } else {
                Placement::Tied
            }
        }
    }
}

fn cash_residual(violation: Q) -> Verdict<Q> {
    Verdict::Refuted {
        kind: WitnessKind::CashResidual,
        loc: WitnessLoc::Index { index: 0 },
        violation,
    }
}

fn pending() -> Verdict<Q> {
    Verdict::Rejected {
        reason: RejectReason::IncompleteHistory,
    }
}

/// Where a posting stands against the one a balance names as the last it includes: that one
/// and every one stated before it are in the balance, every one stated after it is not, and one
/// stated neither way (or both ways) is tied.
fn place_by_name(postings: &[BookedPosting], i: usize, last: usize) -> Placement {
    if i == last {
        return Placement::Included;
    }
    let before = stated_before(&postings[i], &postings[last]);
    let after = stated_before(&postings[last], &postings[i]);
    if before {
        if after {
            Placement::Tied
        } else {
            Placement::Included
        }
    } else if after {
        Placement::Excluded
    } else {
        Placement::Tied
    }
}

/// The balance names its last posting: it includes that posting and every posting stated to
/// come before it, and no other. A posting stated neither before nor after it leaves the
/// attestation pending.
fn check_named(postings: &[BookedPosting], last: usize, amount: &Q) -> Verdict<Q> {
    if last >= postings.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut included = Q::zero();
    let mut i = 0;
    while i < postings.len() {
        match place_by_name(postings, i, last) {
            Placement::Included => included = included.add(&postings[i].amount),
            Placement::Excluded => {}
            Placement::Tied => return pending(),
        }
        i += 1;
    }
    let residual = included.sub(amount);
    if residual.is_zero() {
        Verdict::Established { checked: included }
    } else {
        cash_residual(residual.abs())
    }
}

/// The sum of the postings booked wholly before the instant.
fn sum_included(postings: &[BookedPosting], as_of: &UtcInstant) -> Q {
    let mut included = Q::zero();
    let mut i = 0;
    while i < postings.len() {
        match place(&postings[i], as_of) {
            Placement::Included => included = included.add(&postings[i].amount),
            Placement::Excluded | Placement::Tied => {}
        }
        i += 1;
    }
    included
}

/// The postings tied with the instant, by index.
fn tied_with(postings: &[BookedPosting], as_of: &UtcInstant) -> Vec<usize> {
    let mut tied: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < postings.len() {
        match place(&postings[i], as_of) {
            Placement::Tied => tied.push(i),
            Placement::Included | Placement::Excluded => {}
        }
        i += 1;
    }
    tied
}

/// The tied posting at `a` is ordered against every tied posting after it in the list.
fn ordered_against_rest(postings: &[BookedPosting], tied: &[usize], a: usize) -> bool {
    let mut b = a + 1;
    while b < tied.len() {
        if !ordered(&postings[tied[a]], &postings[tied[b]]) {
            return false;
        }
        b += 1;
    }
    true
}

/// Every two tied postings are ordered.
fn totally_ordered(postings: &[BookedPosting], tied: &[usize]) -> bool {
    let mut a = 0;
    while a < tied.len() {
        if !ordered_against_rest(postings, tied, a) {
            return false;
        }
        a += 1;
    }
    true
}

/// The tied posting at `t` is in the prefix that ends at the one at `k`.
fn in_prefix(postings: &[BookedPosting], tied: &[usize], t: usize, k: usize) -> bool {
    if t == k {
        return true;
    }
    stated_before(&postings[tied[t]], &postings[tied[k]])
}

/// The included sum with the prefix that ends at the tied posting at `k`: it and every tied
/// posting stated before it.
fn with_prefix(postings: &[BookedPosting], tied: &[usize], k: usize, included: &Q) -> Q {
    let mut prefix = included.clone();
    let mut t = 0;
    while t < tied.len() {
        if in_prefix(postings, tied, t, k) {
            prefix = prefix.add(&postings[tied[t]].amount);
        }
        t += 1;
    }
    prefix
}

/// Each nonempty prefix of the totally ordered tied postings in turn: the first whose sum equals
/// the amount establishes it; otherwise the least residual among them and `least`.
fn search_prefixes(
    postings: &[BookedPosting],
    tied: &[usize],
    included: &Q,
    amount: &Q,
    least: Q,
) -> Verdict<Q> {
    let mut least = least;
    let mut k = 0;
    while k < tied.len() {
        let prefix = with_prefix(postings, tied, k, included);
        let residual = prefix.sub(amount);
        if residual.is_zero() {
            return Verdict::Established { checked: prefix };
        }
        least = match residual.abs().compare(&least) {
            Cmp::Less => residual.abs(),
            Cmp::Equal | Cmp::Greater => least,
        };
        k += 1;
    }
    cash_residual(least)
}

/// The balance is stated at an instant: every posting wholly before it is included, every one
/// wholly after it is not, and of the tied ones some prefix of their order is. With no tied
/// posting there is one candidate; with tied postings that are totally ordered there is one per
/// prefix, and the balance holds if any of them equals it. Tied postings that are not totally
/// ordered leave it pending. When no candidate equals it, the residual reported is the least of
/// theirs, which every possible inclusion leaves unexplained.
fn check_at(postings: &[BookedPosting], as_of: &UtcInstant, amount: &Q) -> Verdict<Q> {
    let included = sum_included(postings, as_of);
    let tied = tied_with(postings, as_of);
    if !totally_ordered(postings, &tied) {
        return pending();
    }
    let none = included.sub(amount);
    if none.is_zero() {
        return Verdict::Established { checked: included };
    }
    search_prefixes(postings, &tied, &included, amount, none.abs())
}

/// Cash at one attestation, from inception. A conflict among the account's facts, a declared
/// stream not covered through the attestation, or a balance that states neither its instant nor
/// its last posting is a structural rejection; a balance that no possible inclusion explains is
/// refuted by the least residual; otherwise it holds, and the checked figure is the sum of the
/// postings it includes.
pub fn check_attested_cash(
    required: &[CoverageRequirement],
    coverage: &[HistoryCoverage],
    postings: &[BookedPosting],
    attestation: &CashAttestation,
    has_conflict: bool,
) -> Verdict<Q> {
    if has_conflict {
        return Verdict::Rejected {
            reason: RejectReason::AccountConflict,
        };
    }
    match check_inception_coverage(required, coverage) {
        Verdict::Established { checked: _ } => {}
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            };
        }
    }
    match &attestation.last_included {
        Opt::Some { value: last } => check_named(postings, *last, &attestation.amount),
        Opt::None => match &attestation.as_of {
            Opt::Some { value: as_of } => check_at(postings, as_of, &attestation.amount),
            Opt::None => pending(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instant::Precision;
    use crate::name::{Clock, Scoped};
    use crate::num::{Int, Mag, PosMag, Sign};

    const SECOND: u64 = 1_000_000_000;
    const MICROSECOND: u64 = 1_000;

    fn on(clock: &[u8], ticks_ns: u64, step_ns: u64) -> UtcInstant {
        UtcInstant::on(
            Clock::of(Scoped::of(b"clock", clock)),
            Int::of(Sign::Pos, Mag::from_u64(ticks_ns)),
            Precision::of(PosMag::from_u64(step_ns).expect("a step is not zero")),
        )
    }

    fn cents(n: i64) -> Q {
        let sign = if n < 0 { Sign::Neg } else { Sign::Pos };
        let hundred = PosMag::from_u64(100).expect("a hundred is not zero");
        Q::from_u64_ratio(sign, n.unsigned_abs(), hundred)
    }

    fn booked(amount: i64, ticks_ns: u64, step_ns: u64) -> BookedPosting {
        BookedPosting {
            amount: cents(amount),
            booked: Opt::Some {
                value: on(b"venue", ticks_ns, step_ns),
            },
            order: Opt::None,
        }
    }

    fn at(amount: i64, ticks_ns: u64, step_ns: u64) -> CashAttestation {
        CashAttestation {
            amount: cents(amount),
            as_of: Opt::Some {
                value: on(b"venue", ticks_ns, step_ns),
            },
            last_included: Opt::None,
        }
    }

    fn covered() -> (Vec<CoverageRequirement>, Vec<HistoryCoverage>) {
        (
            alloc::vec![CoverageRequirement {
                stream: 1,
                through: 9
            }],
            alloc::vec![HistoryCoverage {
                stream: 1,
                from_inception: true,
                through: 9
            }],
        )
    }

    fn check(postings: &[BookedPosting], attestation: &CashAttestation) -> Verdict<Q> {
        let (required, coverage) = covered();
        check_attested_cash(&required, &coverage, postings, attestation, false)
    }

    /// A deposit, then a fill the stream recorded after the first balance was read: a later
    /// balance that includes the fill holds, and so does the first, which does not.
    #[test]
    fn a_balance_after_a_recorded_fill_holds_and_so_does_the_one_before_it() {
        let postings = [
            booked(2500, 10 * SECOND, MICROSECOND),
            booked(-37, 20 * SECOND + 5, MICROSECOND),
        ];
        assert!(matches!(
            check(&postings, &at(2500, 15 * SECOND, SECOND)),
            Verdict::Established { .. }
        ));
        assert!(matches!(
            check(&postings, &at(2463, 25 * SECOND, SECOND)),
            Verdict::Established { .. }
        ));
    }

    /// The same later balance with the fill missing from the stream: the residual is the fill.
    #[test]
    fn a_fill_missing_from_the_stream_is_its_own_residual() {
        let postings = [booked(2500, 10 * SECOND, MICROSECOND)];
        match check(&postings, &at(2463, 25 * SECOND, SECOND)) {
            Verdict::Refuted {
                kind: WitnessKind::CashResidual,
                violation,
                ..
            } => {
                assert!(violation == cents(37));
            }
            Verdict::Established { .. } | Verdict::Refuted { .. } | Verdict::Rejected { .. } => {
                panic!("a missing fill must refute the balance by exactly its amount")
            }
        }
    }

    /// A balance stated to the whole second of its last change, which is a posting stamped in
    /// microseconds inside that second: the posting is tied, the prefix that includes it holds.
    /// Left pending, a quiet account would never establish.
    #[test]
    fn the_last_change_inside_the_balance_second_is_resolved_by_its_prefix() {
        let postings = [
            booked(2500, 10 * SECOND, MICROSECOND),
            booked(-37, 20 * SECOND + 400_000, MICROSECOND),
        ];
        assert!(matches!(
            check(&postings, &at(2463, 20 * SECOND, SECOND)),
            Verdict::Established { .. }
        ));
        // And the same second read before that change: the empty prefix holds.
        assert!(matches!(
            check(&postings, &at(2500, 20 * SECOND, SECOND)),
            Verdict::Established { .. }
        ));
        // No prefix explains a third figure; the least residual is reported.
        match check(&postings, &at(2400, 20 * SECOND, SECOND)) {
            Verdict::Refuted { violation, .. } => assert!(violation == cents(63)),
            Verdict::Established { .. } | Verdict::Rejected { .. } => {
                panic!("no inclusion explains it")
            }
        }
    }

    /// Two tied postings whose order nothing states: the balance stays pending, never refuted.
    #[test]
    fn unordered_tied_postings_leave_it_pending() {
        let postings = [
            booked(2500, 10 * SECOND, MICROSECOND),
            booked(-37, 20 * SECOND, SECOND),
            booked(-12, 20 * SECOND, SECOND),
        ];
        assert!(matches!(
            check(&postings, &at(2400, 20 * SECOND, SECOND)),
            Verdict::Rejected {
                reason: RejectReason::IncompleteHistory
            }
        ));
        // The stream's own sequence orders them, and a prefix is then decided.
        let mut sequenced = postings.clone();
        sequenced[1].order = Opt::Some {
            value: StreamOrder {
                stream: 4,
                sequence: Mag::from_u64(1),
            },
        };
        sequenced[2].order = Opt::Some {
            value: StreamOrder {
                stream: 4,
                sequence: Mag::from_u64(2),
            },
        };
        assert!(matches!(
            check(&sequenced, &at(2463, 20 * SECOND, SECOND)),
            Verdict::Established { .. }
        ));
        assert!(matches!(
            check(&sequenced, &at(2451, 20 * SECOND, SECOND)),
            Verdict::Established { .. }
        ));
        // The second without the first is not a prefix.
        assert!(matches!(
            check(&sequenced, &at(2488, 20 * SECOND, SECOND)),
            Verdict::Refuted { .. }
        ));
    }

    /// Instants on another clock place nothing.
    #[test]
    fn another_clock_places_nothing() {
        let mut postings = [booked(2500, 10 * SECOND, MICROSECOND)];
        postings[0].booked = Opt::Some {
            value: on(b"our host", 10 * SECOND, MICROSECOND),
        };
        assert!(matches!(
            check(&postings, &at(2500, 25 * SECOND, SECOND)),
            Verdict::Established { .. }
        ));
        let two = [postings[0].clone(), postings[0].clone()];
        assert!(matches!(
            check(&two, &at(5000, 25 * SECOND, SECOND)),
            Verdict::Rejected {
                reason: RejectReason::IncompleteHistory
            }
        ));
    }

    /// A balance that names its last posting (a change that states the balance after it).
    #[test]
    fn a_named_last_posting_cuts_exactly() {
        let mut postings = [
            booked(2500, 10 * SECOND, SECOND),
            booked(-37, 20 * SECOND, SECOND),
            booked(-12, 20 * SECOND, SECOND),
        ];
        for (sequence, posting) in (0u64..).zip(postings.iter_mut()) {
            posting.order = Opt::Some {
                value: StreamOrder {
                    stream: 4,
                    sequence: Mag::from_u64(sequence),
                },
            };
        }
        let named = |amount, last| CashAttestation {
            amount: cents(amount),
            as_of: Opt::None,
            last_included: Opt::Some { value: last },
        };
        assert!(matches!(
            check(&postings, &named(2463, 1)),
            Verdict::Established { .. }
        ));
        match check(&postings, &named(2463, 2)) {
            Verdict::Refuted { violation, .. } => assert!(violation == cents(12)),
            Verdict::Established { .. } | Verdict::Rejected { .. } => {
                panic!("the change after the named one is not in the balance")
            }
        }
        assert!(matches!(
            check(&postings, &named(2463, 3)),
            Verdict::Rejected {
                reason: RejectReason::DimensionMismatch
            }
        ));
    }

    /// Coverage short of the attestation, and a conflict, reject before any arithmetic.
    #[test]
    fn coverage_and_conflict_come_first() {
        let postings = [booked(2500, 10 * SECOND, MICROSECOND)];
        let short = [HistoryCoverage {
            stream: 1,
            from_inception: true,
            through: 8,
        }];
        let required = [CoverageRequirement {
            stream: 1,
            through: 9,
        }];
        assert!(matches!(
            check_attested_cash(
                &required,
                &short,
                &postings,
                &at(2500, 25 * SECOND, SECOND),
                false
            ),
            Verdict::Rejected {
                reason: RejectReason::IncompleteHistory
            }
        ));
        let (required, coverage) = covered();
        assert!(matches!(
            check_attested_cash(
                &required,
                &coverage,
                &postings,
                &at(2500, 25 * SECOND, SECOND),
                true
            ),
            Verdict::Rejected {
                reason: RejectReason::AccountConflict
            }
        ));
    }
}
