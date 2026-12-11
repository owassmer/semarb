//! Exact account conservation, occurrence-bound posting terms, and continuation funding.
//!
//! A keeper attestation is compared with the sum of the *recorded signed postings*, from zero
//! only when every declared history stream supplies inception coverage. A term check evaluates
//! the published expression on the causing occurrence; a caller cannot supply an expected amount
//! in place of that evaluation. Cash and instrument positions use the same additive law, in
//! separate coordinates. No account, currency, or instrument is netted with another.
//!
//! A terminal order status is not evidence that every cash posting has arrived. A continuation
//! can release capacity only after its signed debit and remaining requirement satisfy the
//! Bellman inequality. The shell records facts and enforces these verdicts; it does not reproduce
//! these calculations.

use alloc::vec::Vec;

use crate::amount::{Inputs, ScalarExpr};
use crate::certificate::{RejectReason, Verdict, WitnessKind, WitnessLoc};
use crate::num::{Cmp, Q};
use crate::opt::Opt;

/// The accounting coordinate being checked. All arithmetic stays in that coordinate's unit.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Coordinate {
    Cash,
    Position,
}

/// One required source stream and the comparable source cut through which it must be complete.
/// Identifiers are local names supplied by the canonical interner, never fungible cash pools.
#[derive(Clone, PartialEq, Eq)]
pub struct CoverageRequirement {
    pub stream: u64,
    pub through: u64,
}

/// Evidence that a declared stream covers inception through a source cut. Reaching the end of a
/// recent-history endpoint does not establish `from_inception`; the source's archive boundary
/// must be discharged by the acquisition layer before it may supply this fact.
#[derive(Clone, PartialEq, Eq)]
pub struct HistoryCoverage {
    pub stream: u64,
    pub from_inception: bool,
    pub through: u64,
}

/// Values read from one causing occurrence, independent of the keeper's posted amount.
#[derive(Clone, PartialEq, Eq)]
pub struct Occurrence {
    pub id: u64,
    pub inputs: Vec<Q>,
}

/// A published term, bound by its source identity outside the evaluator. Its input arity and
/// expression are explicit; missing inputs never acquire an invented zero value.
#[derive(Clone, PartialEq, Eq)]
pub struct PostingTerm {
    pub id: u64,
    pub input_count: usize,
    pub expression: ScalarExpr<usize>,
}

/// A keeper posting and its declared cause and applicable published term.
#[derive(Clone, PartialEq, Eq)]
pub struct TermPosting {
    pub occurrence_id: u64,
    pub term_id: u64,
    pub amount: Q,
}

/// One application of a term to a cause in a single cash or instrument coordinate.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PostingKey {
    pub occurrence_id: u64,
    pub term_id: u64,
}

fn posting_key_is_new(keys: &[PostingKey], index: usize) -> bool {
    let mut i = 0;
    while i < index {
        if keys[i].occurrence_id == keys[index].occurrence_id
            && keys[i].term_id == keys[index].term_id
        {
            return false;
        }
        i += 1;
    }
    true
}

/// Two different keeper IDs cannot charge the same term on the same occurrence twice. Principal
/// and fee components remain distinct through their different applicable term identities.
pub fn check_posting_uniqueness(keys: &[PostingKey]) -> Verdict<usize> {
    let mut i = 0;
    while i < keys.len() {
        if !posting_key_is_new(keys, i) {
            return Verdict::Rejected {
                reason: RejectReason::DuplicatePosting,
            };
        }
        i += 1;
    }
    Verdict::Established {
        checked: keys.len(),
    }
}

/// An exact posted position change. Corporate actions, assignments, exercises, transfers, and
/// ordinary fills all enter as signed changes to the same instrument coordinate.
#[derive(Clone, PartialEq, Eq)]
pub struct PositionChange {
    pub quantity: Q,
}

/// Bind the coverage witness to the actual keeper attestation being used for admission. A
/// previously reconciled cut cannot authorize a later attestation without renewed coverage.
pub fn check_attestation_binding(covered_cut: &Opt<u64>, attested_cut: &Opt<u64>) -> Verdict<u64> {
    match covered_cut {
        Opt::None => Verdict::Rejected {
            reason: RejectReason::IncompleteHistory,
        },
        Opt::Some { value: covered } => match attested_cut {
            Opt::None => Verdict::Rejected {
                reason: RejectReason::AttestationMissing,
            },
            Opt::Some { value: attested } => {
                if covered == attested {
                    Verdict::Established { checked: *attested }
                } else {
                    Verdict::Rejected {
                        reason: RejectReason::IncompleteHistory,
                    }
                }
            }
        },
    }
}

fn residual_kind(coordinate: Coordinate) -> WitnessKind {
    match coordinate {
        Coordinate::Cash => WitnessKind::CashResidual,
        Coordinate::Position => WitnessKind::PositionResidual,
    }
}

/// A nonzero residual is a failure in *either* direction. The witness magnitude is positive,
/// while the original signed operands remain available to the caller for explanation.
pub fn compare_amounts(coordinate: Coordinate, computed: &Q, attested: &Q) -> Verdict<Q> {
    let residual = computed.sub(attested);
    if residual.is_zero() {
        Verdict::Established {
            checked: computed.clone(),
        }
    } else {
        Verdict::Refuted {
            kind: residual_kind(coordinate),
            loc: WitnessLoc::Index { index: 0 },
            violation: residual.abs(),
        }
    }
}

fn stream_unique_before(required: &[CoverageRequirement], index: usize) -> bool {
    let mut earlier = 0;
    while earlier < index {
        if required[earlier].stream == required[index].stream {
            return false;
        }
        earlier += 1;
    }
    true
}

fn observed_covers(required: &CoverageRequirement, observed: &[HistoryCoverage]) -> bool {
    let mut covered = false;
    let mut j = 0;
    while j < observed.len() {
        if observed[j].stream == required.stream {
            if !observed[j].from_inception || observed[j].through < required.through {
                return false;
            }
            covered = true;
        }
        j += 1;
    }
    covered
}

/// Validate the entire declared coverage inventory, not a count whose zero can hide an empty
/// universe. Repeated source facts are harmless only when they agree; conflicting facts reject.
pub fn check_inception_coverage(
    required: &[CoverageRequirement],
    observed: &[HistoryCoverage],
) -> Verdict<usize> {
    if required.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::IncompleteHistory,
        };
    }
    let mut i = 0;
    while i < required.len() {
        if !stream_unique_before(required, i) {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        }
        if !observed_covers(&required[i], observed) {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        }
        i += 1;
    }
    Verdict::Established {
        checked: required.len(),
    }
}

/// The single zero-opening additive fold used for both cash and position conservation.
pub fn sum_postings(postings: &[Q]) -> Q {
    let mut total = Q::zero();
    let mut i = 0;
    while i < postings.len() {
        total = total.add(&postings[i]);
        i += 1;
    }
    total
}

fn execution_quantities_nonnegative(quantities: &[Q]) -> bool {
    let mut i = 0;
    while i < quantities.len() {
        if quantities[i].is_negative() {
            return false;
        }
        i += 1;
    }
    true
}

/// Bind a keeper's final cumulative executed quantity to the complete active execution
/// inventory. Native fill identities and source-supported corrections determine that inventory;
/// canceled remaining quantity is not a substitute for the final cumulative quantity.
pub fn check_execution_quantity(final_executed: &Q, quantities: &[Q]) -> Verdict<Q> {
    if final_executed.is_negative() || !execution_quantities_nonnegative(quantities) {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    compare_amounts(
        Coordinate::Position,
        &sum_postings(quantities),
        final_executed,
    )
}

/// Reconstruct one coordinate from inception and compare it with its keeper attestation.
/// Incomplete coverage, conflicts, and missing attestations are structural rejection, never an
/// admitted zero opening or an equality obtained by omitting the missing coordinate.
pub fn check_conservation(
    coordinate: Coordinate,
    required: &[CoverageRequirement],
    coverage: &[HistoryCoverage],
    postings: &[Q],
    attested: &Opt<Q>,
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
    match attested {
        Opt::None => Verdict::Rejected {
            reason: RejectReason::AttestationMissing,
        },
        Opt::Some { value } => compare_amounts(coordinate, &sum_postings(postings), value),
    }
}

fn inputs_covered(expression: &ScalarExpr<usize>, count: usize) -> bool {
    match expression {
        ScalarExpr::Const { value: _ } => true,
        ScalarExpr::Input { name } => *name < count,
        ScalarExpr::Add { a, b }
        | ScalarExpr::Mul { a, b }
        | ScalarExpr::Least { a, b }
        | ScalarExpr::Greatest { a, b } => inputs_covered(a, count) && inputs_covered(b, count),
        ScalarExpr::Neg { a }
        | ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => inputs_covered(a, count),
        ScalarExpr::DivOr { a, b, otherwise } => {
            inputs_covered(a, count) && inputs_covered(b, count) && inputs_covered(otherwise, count)
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            inputs_covered(a, count)
                && inputs_covered(b, count)
                && inputs_covered(when_le, count)
                && inputs_covered(otherwise, count)
        }
    }
}

impl Inputs<usize> for Occurrence {
    fn value(&self, input: &usize) -> Q {
        self.inputs[*input].clone()
    }
}

/// Evaluate a published term on its identified causing occurrence and compare it with the
/// actual keeper posting. IDs must agree before evaluation; a numerically equal unrelated
/// occurrence or term cannot discharge the obligation.
pub fn check_posting_term(
    posting: &TermPosting,
    occurrence: &Occurrence,
    term: &PostingTerm,
) -> Verdict<Q> {
    if posting.occurrence_id != occurrence.id || posting.term_id != term.id {
        return Verdict::Rejected {
            reason: RejectReason::PostingTermMissing,
        };
    }
    if occurrence.inputs.len() != term.input_count
        || !inputs_covered(&term.expression, term.input_count)
    {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let evaluated = term.expression.eval(occurrence);
    let residual = posting.amount.sub(&evaluated);
    if residual.is_zero() {
        Verdict::Established { checked: evaluated }
    } else {
        Verdict::Refuted {
            kind: WitnessKind::PostingTermMismatch,
            loc: WitnessLoc::Index { index: 0 },
            violation: residual.abs(),
        }
    }
}

/// Check one declared continuation edge. A positive `signed_debit` consumes cash and a negative
/// value is a credit. Nonnegative successor reserve and the Bellman inequality are both checked;
/// success returns precisely the slack that may be released on this edge.
pub fn check_continuation_transition(before: &Q, signed_debit: &Q, after: &Q) -> Verdict<Q> {
    if before.is_negative() || after.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::InvalidContinuation,
        };
    }
    let slack = before.sub(&signed_debit.add(after));
    if slack.is_negative() {
        Verdict::Refuted {
            kind: WitnessKind::ReserveTransition,
            loc: WitnessLoc::Index { index: 0 },
            violation: slack.neg(),
        }
    } else {
        Verdict::Established { checked: slack }
    }
}

/// Exact signed cash evolution, checking cash and maintenance after *every* posting prefix.
/// `maintenance[0]` applies before the first posting. Every later entry applies immediately after
/// its corresponding posting. No favorable terminal receipt can fund an earlier cash shortfall.
pub fn check_cash_path(opening: &Q, signed_postings: &[Q], maintenance: &[Q]) -> Verdict<Q> {
    if maintenance.is_empty() || maintenance.len() - 1 != signed_postings.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut cash = opening.clone();
    let mut i = 0;
    loop {
        if maintenance[i].is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::InvalidContinuation,
            };
        }
        let margin = cash.sub(&maintenance[i]);
        if margin.is_negative() {
            return Verdict::Refuted {
                kind: WitnessKind::PoolShortfall,
                loc: WitnessLoc::Index { index: i },
                violation: margin.neg(),
            };
        }
        if i == signed_postings.len() {
            return Verdict::Established { checked: cash };
        }
        cash = cash.add(&signed_postings[i]);
        i += 1;
    }
}

/// Release needs affirmative coverage of all remaining posting obligations and a reconciled
/// keeper balance. A later wall-clock receipt or terminal order status alone supplies neither.
pub fn releasable_after_reconciliation(
    reserved: &Q,
    posted_debit: &Q,
    remaining: &Q,
    postings_complete: bool,
    reconciled: bool,
) -> Verdict<Q> {
    if !postings_complete || !reconciled {
        return Verdict::Rejected {
            reason: RejectReason::IncompleteHistory,
        };
    }
    check_continuation_transition(reserved, posted_debit, remaining)
}

/// A funding request may use reconciled accounts only. An independently proved risk-reducing
/// cancellation uses its separate exact cancellation certificate and never passes this gate.
pub fn conservation_admits(check: &Verdict<Q>) -> bool {
    match check {
        Verdict::Established { checked: _ } => true,
        Verdict::Refuted {
            kind: _,
            loc: _,
            violation: _,
        }
        | Verdict::Rejected { reason: _ } => false,
    }
}

/// Position changes are signed; the term decides whether an occurrence increases or decreases
/// the position. This helper also keeps zero-quantity and short-position arithmetic exact.
pub fn position_after(current: &Q, change: &PositionChange) -> Q {
    current.add(&change.quantity)
}

/// Whether a proposed remaining continuation requirement is no larger than the one it replaces.
pub fn nonincreasing_requirement(before: &Q, after: &Q) -> bool {
    if before.is_negative() || after.is_negative() {
        return false;
    }
    match after.compare(before) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}
