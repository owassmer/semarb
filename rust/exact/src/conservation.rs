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

pub mod attested;
pub mod partition;

use alloc::vec::Vec;

use crate::amount::{Inputs, Rounding, ScalarExpr};
use crate::certificate::{RejectReason, Verdict, WitnessKind, WitnessLoc};
use crate::fees::{eval_cumulative_cap_order_fees, FillTerm};
use crate::num::{Cmp, PosQ, Q};
use crate::opt::Opt;
use crate::schema::Side;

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

/// The published quadratic fee and cumulative order cap. This is the literal per-fill rule:
/// each rounded fill fee may be reduced to respect the rounded cumulative exact fee. Empirical
/// price-level accumulation is not a second way to establish this published posting law.
#[derive(Clone, PartialEq, Eq)]
pub struct CumulativeFeeTerm {
    pub id: u64,
    pub rate: Q,
    pub rounding: Rounding,
    pub quantum: PosQ,
    pub full_payout: Q,
}

/// One native execution and signed keeper fee posting in an order's execution prefix. Native
/// cumulative quantities order the prefix; equal timestamps and history-page order do not.
/// Cumulative commission is an independently stated keeper total, never the expected fee.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderFeeOccurrence {
    pub id: u64,
    pub fill: FillTerm,
    pub cumulative_quantity: Q,
    pub cumulative_fee: Q,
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

/// A position in a declared unit payoff, together with its fixed cash entitlement.
///
/// The entitlement is part of the contract claim, not settled cash or acquisition cost. For
/// example, a prepaid complementary claim can have negative `quantity` and a positive fixed
/// entitlement. Equal and opposite quantities do not erase that entitlement. Both coordinates
/// must come from the governing position law and its recorded occurrences.
#[derive(Clone, PartialEq, Eq)]
pub struct ClaimPosition {
    pub quantity: Q,
    pub cash_entitlement: Q,
}

/// Evaluate the position at a source-defined unit payoff or mark. There is no independently
/// stored marked-value coordinate which can disagree with the position being valued. The unit
/// payoff may itself be nonlinear, signed, path dependent, or a graded settlement amount.
pub fn claim_value(position: &ClaimPosition, unit_payoff: &Q) -> Q {
    position
        .quantity
        .mul(unit_payoff)
        .add(&position.cash_entitlement)
}

/// Apply a source-defined change to the same claim coordinates. In particular, a zero net
/// quantity does not silently dispose of the position's fixed cash entitlement.
pub fn claim_after(position: &ClaimPosition, change: &ClaimPosition) -> ClaimPosition {
    ClaimPosition {
        quantity: position.quantity.add(&change.quantity),
        cash_entitlement: position.cash_entitlement.add(&change.cash_entitlement),
    }
}

/// A paid-in-full long owns the stated number of awards. The quotation
/// multiplier belongs in the premium and award formula, never a second
/// time in the number of contracts.
pub fn long_claim(quantity: &Q) -> Verdict<ClaimPosition> {
    if quantity.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    Verdict::Established {
        checked: ClaimPosition {
            quantity: quantity.clone(),
            cash_entitlement: Q::zero(),
        },
    }
}

/// The claim purchased by a fully collateralized binary order. This is the same contract
/// convention as `funding::binary_unit_outlay`: a sell pays for the complementary claim.
/// Its fixed entitlement must accompany the negative unit-payoff quantity. It is not a cash
/// credit available to fund another order before the governing release permits that credit.
pub fn funded_binary_claim(side: Side, quantity: &Q, full_payout: &Q) -> Verdict<ClaimPosition> {
    if quantity.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    if !full_payout.is_positive() {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let checked = match side {
        Side::Buy => return long_claim(quantity),
        Side::Sell => ClaimPosition {
            quantity: quantity.neg(),
            cash_entitlement: quantity.mul(full_payout),
        },
    };
    Verdict::Established { checked }
}

/// Interpret the original execution's declared YES/NO rights independently of its cash cost.
/// `cash_direction` is -1 for acquisition and +1 for disposal. `position_direction` is the
/// keeper's signed change in YES units; `no_contract` is the declared complementary-contract
/// indicator. These are semantic fields bound to the original native intent, not values
/// inferred from a posted amount or a current signed position.
///
/// The source compiler must establish the fully funded binary convention and payout unit.
/// A commission or other acquisition charge never appears in this entitlement construction.
pub fn binary_execution_claim(
    native_quantity: &Q,
    cash_direction: &Q,
    position_direction: &Q,
    no_contract: &Q,
    full_payout: &Q,
) -> Verdict<ClaimPosition> {
    let one = Q::one();
    if !matches!(cash_direction.abs().compare(&one), Cmp::Equal)
        || !matches!(position_direction.abs().compare(&one), Cmp::Equal)
        || (!no_contract.is_zero() && !matches!(no_contract.compare(&one), Cmp::Equal))
    {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let complement = !no_contract.is_zero();
    let expected_direction = if complement {
        cash_direction.clone()
    } else {
        cash_direction.neg()
    };
    if !matches!(position_direction.compare(&expected_direction), Cmp::Equal) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let side = if complement { Side::Sell } else { Side::Buy };
    match funded_binary_claim(side, native_quantity, full_payout) {
        Verdict::Established { checked } => {
            if cash_direction.is_negative() {
                Verdict::Established { checked }
            } else {
                Verdict::Established {
                    checked: ClaimPosition {
                        quantity: checked.quantity.neg(),
                        cash_entitlement: checked.cash_entitlement.neg(),
                    },
                }
            }
        }
        Verdict::Rejected { reason } => Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => Verdict::Refuted {
            kind,
            loc,
            violation,
        },
    }
}

/// The part of a source-defined cash entitlement which has not reached the cash ledger.
/// Applications are signed cash credits, not market values. The caller supplies the unique,
/// source-bound applications to this entitlement; their identity and posting-law checks are
/// the same checks used for account conservation. Paying a claim moves value from this result
/// to cash, rather than making or destroying another asset.
pub fn unsettled_cash(entitlement: &Q, applications: &[Q]) -> Q {
    entitlement.sub(&sum_postings(applications))
}

/// Derive the remaining liability from a checked cumulative debit cap and the actual signed
/// debit already posted. The cap must cover every admissible cash-posting prefix under the
/// source terms; a terminal net cost or a caller's desired reserve does not supply that fact.
///
/// Executions whose cash has not posted remain inside the cap. Credits decrease the signed
/// posted debit and therefore do not prematurely discharge later liabilities. Source-confirmed
/// reductions of the cumulative cap are checked by `check_continuation_transition` before any
/// resulting slack is released.
pub fn remaining_commitment(cumulative_debit_cap: &Q, posted_signed_debit: &Q) -> Verdict<Q> {
    if cumulative_debit_cap.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::InvalidContinuation,
        };
    }
    let remaining = cumulative_debit_cap.sub(posted_signed_debit);
    if remaining.is_negative() {
        Verdict::Refuted {
            kind: WitnessKind::ReserveTransition,
            loc: WitnessLoc::Index { index: 0 },
            violation: remaining.neg(),
        }
    } else {
        Verdict::Established { checked: remaining }
    }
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

/// A later statement of a coordinate is explained by an established one when the established
/// figure plus every posting received since equals it. Unexplained, the later statement says
/// something moved that no received posting states: the established figure no longer describes
/// the account until history explains the difference.
pub fn check_explained(
    coordinate: Coordinate,
    established: &Q,
    since: &[Q],
    stated: &Q,
) -> Verdict<Q> {
    compare_amounts(coordinate, &established.add(&sum_postings(since)), stated)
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

fn eq_q(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Equal => true,
        Cmp::Less | Cmp::Greater => false,
    }
}

fn order_fee_occurrence_is_new(prefix: &[OrderFeeOccurrence], index: usize) -> bool {
    let mut i = 0;
    while i < index {
        if prefix[i].id == prefix[index].id {
            return false;
        }
        i += 1;
    }
    true
}

fn check_order_fee_prefix(prefix: &[OrderFeeOccurrence]) -> Verdict<Vec<FillTerm>> {
    let mut quantity = Q::zero();
    let mut commission = Q::zero();
    let mut fills = Vec::new();
    let mut i = 0;
    while i < prefix.len() {
        if !order_fee_occurrence_is_new(prefix, i) {
            return Verdict::Rejected {
                reason: RejectReason::DuplicatePosting,
            };
        }
        let occurrence = &prefix[i];
        if !occurrence.fill.qty.is_positive() {
            return Verdict::Rejected {
                reason: RejectReason::NegativeQuantity,
            };
        }
        quantity = quantity.add(&occurrence.fill.qty);
        if !eq_q(&quantity, &occurrence.cumulative_quantity) {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        }
        commission = commission.sub(&occurrence.amount);
        let residual = occurrence.cumulative_fee.sub(&commission);
        if !residual.is_zero() {
            return Verdict::Refuted {
                kind: WitnessKind::CashResidual,
                loc: WitnessLoc::Index { index: i },
                violation: residual.abs(),
            };
        }
        fills.push(occurrence.fill.clone());
        i += 1;
    }
    Verdict::Established { checked: fills }
}

/// Check the last fee posting in a complete native execution prefix against its published
/// cumulative fee law. Every prefix quantity must equal the sum of its positive fills, and
/// every native cumulative commission must equal the independently recorded signed charges.
/// Missing earlier fills cannot be concealed by supplying only a later execution.
///
/// Fee evaluation delegates to the existing exact evaluator with its literal per-fill mode.
/// Earlier fee-law applications are checked separately: an arithmetic match for this posting
/// does not establish the other postings or the account's history coverage.
pub fn check_cumulative_fee_posting(
    posting: &TermPosting,
    prefix: &[OrderFeeOccurrence],
    term: &CumulativeFeeTerm,
) -> Verdict<Q> {
    if posting.term_id != term.id || prefix.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::PostingTermMissing,
        };
    }
    let last = prefix.len() - 1;
    if posting.occurrence_id != prefix[last].id || !eq_q(&posting.amount, &prefix[last].amount) {
        return Verdict::Rejected {
            reason: RejectReason::AccountConflict,
        };
    }
    let fills = match check_order_fee_prefix(prefix) {
        Verdict::Established { checked } => checked,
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
            }
        }
    };
    let fees = match eval_cumulative_cap_order_fees(
        &term.rate,
        term.rounding,
        &term.quantum,
        false,
        &fills,
        &term.full_payout,
    ) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidFeeSchedule,
            }
        }
    };
    if fees.len() != prefix.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let evaluated = fees[last].neg();
    let residual = posting.amount.sub(&evaluated);
    if residual.is_zero() {
        Verdict::Established { checked: evaluated }
    } else {
        Verdict::Refuted {
            kind: WitnessKind::PostingTermMismatch,
            loc: WitnessLoc::Index { index: last },
            violation: residual.abs(),
        }
    }
}

/// The same check where the declaration states the venue's observed accumulation for this order:
/// fills of the order at one price accumulate their raw fee before rounding, under the same
/// order-wide cap (PMUS buys, `empirical_buy_per_price_level`). Every other step is the literal
/// check's.
pub fn check_cumulative_fee_posting_per_price(
    posting: &TermPosting,
    prefix: &[OrderFeeOccurrence],
    term: &CumulativeFeeTerm,
) -> Verdict<Q> {
    if posting.term_id != term.id || prefix.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::PostingTermMissing,
        };
    }
    let last = prefix.len() - 1;
    if posting.occurrence_id != prefix[last].id || !eq_q(&posting.amount, &prefix[last].amount) {
        return Verdict::Rejected {
            reason: RejectReason::AccountConflict,
        };
    }
    let fills = match check_order_fee_prefix(prefix) {
        Verdict::Established { checked } => checked,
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
            }
        }
    };
    let fees = match eval_cumulative_cap_order_fees(
        &term.rate,
        term.rounding,
        &term.quantum,
        true,
        &fills,
        &term.full_payout,
    ) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidFeeSchedule,
            }
        }
    };
    if fees.len() != prefix.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let evaluated = fees[last].neg();
    let residual = posting.amount.sub(&evaluated);
    if residual.is_zero() {
        Verdict::Established { checked: evaluated }
    } else {
        Verdict::Refuted {
            kind: WitnessKind::PostingTermMismatch,
            loc: WitnessLoc::Index { index: last },
            violation: residual.abs(),
        }
    }
}

fn price_independent(expression: &ScalarExpr<usize>, price_input: usize) -> bool {
    match expression {
        ScalarExpr::Const { value: _ } => true,
        ScalarExpr::Input { name } => *name != price_input,
        ScalarExpr::Neg { a }
        | ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => price_independent(a, price_input),
        ScalarExpr::Add { a, b }
        | ScalarExpr::Mul { a, b }
        | ScalarExpr::Least { a, b }
        | ScalarExpr::Greatest { a, b } => {
            price_independent(a, price_input) && price_independent(b, price_input)
        }
        ScalarExpr::DivOr { a, b, otherwise } => {
            price_independent(a, price_input)
                && price_independent(b, price_input)
                && price_independent(otherwise, price_input)
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            price_independent(a, price_input)
                && price_independent(b, price_input)
                && price_independent(when_le, price_input)
                && price_independent(otherwise, price_input)
        }
    }
}

/// A structural affine fragment of the already declared posting-expression language. No
/// observed price samples establish membership: price-dependent rounding, extrema, divisors
/// and branch conditions are refused. Source input values other than price remain fixed.
fn price_affine(expression: &ScalarExpr<usize>, price_input: usize) -> bool {
    match expression {
        ScalarExpr::Const { value: _ } | ScalarExpr::Input { name: _ } => true,
        ScalarExpr::Neg { a } => price_affine(a, price_input),
        ScalarExpr::Add { a, b } => price_affine(a, price_input) && price_affine(b, price_input),
        ScalarExpr::Mul { a, b } => {
            (price_independent(a, price_input) && price_affine(b, price_input))
                || (price_affine(a, price_input) && price_independent(b, price_input))
        }
        ScalarExpr::DivOr { a, b, otherwise } => {
            price_independent(b, price_input)
                && price_affine(a, price_input)
                && price_affine(otherwise, price_input)
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            price_independent(a, price_input)
                && price_independent(b, price_input)
                && price_affine(when_le, price_input)
                && price_affine(otherwise, price_input)
        }
        ScalarExpr::Least { .. } | ScalarExpr::Greatest { .. } | ScalarExpr::Round { .. } => {
            price_independent(expression, price_input)
        }
    }
}

struct QuotedOccurrence<'a> {
    occurrence: &'a Occurrence,
    price_input: usize,
    price: &'a Q,
}

impl Inputs<usize> for QuotedOccurrence<'_> {
    fn value(&self, input: &usize) -> Q {
        if *input == self.price_input {
            self.price.clone()
        } else {
            self.occurrence.inputs[*input].clone()
        }
    }
}

/// Check a governing principal law against an independently established position claim.
/// The source compiler must establish that the declared quote input prices this unit payoff,
/// and bind the claim and principal posting to the same native occurrence and asset. The
/// expected entitlement comes from the governing claim rights, never from the debit's constant
/// term: a nonrefundable acquisition charge is not an asset.
///
/// Structural affinity establishes the identity for every rational quote. Evaluations at zero
/// and one then extract its coefficients; they are not empirical evidence of that identity.
/// Both coefficients must match: principal cash is `-quantity * price - cash_entitlement`.
/// A zero-principal futures posting with a nonzero position, a wrong position quantity,
/// a fee mixed into principal, or a nonlinear principal cannot masquerade as this funded claim.
pub fn check_principal_claim(
    posting: &TermPosting,
    occurrence: &Occurrence,
    term: &PostingTerm,
    price_input: usize,
    expected: &ClaimPosition,
) -> Verdict<ClaimPosition> {
    match check_posting_term(posting, occurrence, term) {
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
    if price_input >= term.input_count {
        return Verdict::Rejected {
            reason: RejectReason::InvalidIndex,
        };
    }
    if !price_affine(&term.expression, price_input) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let zero = Q::zero();
    let one = Q::one();
    let at_zero = term.expression.eval(&QuotedOccurrence {
        occurrence,
        price_input,
        price: &zero,
    });
    let at_one = term.expression.eval(&QuotedOccurrence {
        occurrence,
        price_input,
        price: &one,
    });
    let mismatch = at_one.sub(&at_zero).add(&expected.quantity);
    if !mismatch.is_zero() {
        return Verdict::Refuted {
            kind: WitnessKind::PostingTermMismatch,
            loc: WitnessLoc::Pair {
                primary: price_input,
                secondary: 0,
            },
            violation: mismatch.abs(),
        };
    }
    let mismatch = at_zero.add(&expected.cash_entitlement);
    if !mismatch.is_zero() {
        return Verdict::Refuted {
            kind: WitnessKind::PostingTermMismatch,
            loc: WitnessLoc::Pair {
                primary: price_input,
                secondary: 1,
            },
            violation: mismatch.abs(),
        };
    }
    Verdict::Established {
        checked: expected.clone(),
    }
}

/// Check one declared continuation edge. A positive `signed_debit` consumes cash and a negative
/// value is a credit. Nonnegative successor reserve and the Bellman inequality are both checked;
/// success returns precisely the slack that may be released on this edge.
pub fn check_continuation_transition(before: &Q, signed_debit: &Q, after: &Q) -> Verdict<Q> {
    if after.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::InvalidContinuation,
        };
    }
    remaining_commitment(before, &signed_debit.add(after))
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

/// Maximum additional spendable cash at a reconciled partial boundary.
/// The caller binds all four amounts to one keeper, unit and interval.
/// `after` covers every still possible debit including fees and late fills.
/// `confirmed_free_increase` is the incremental keeper credit attributable
/// to this reserve, net of amounts already released. An unposted reduction
/// in risk cannot finance another order.
pub fn confirmed_release(
    before: &Q,
    posted_debit: &Q,
    after: &Q,
    confirmed_free_increase: &Q,
) -> Verdict<Q> {
    if confirmed_free_increase.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::InvalidContinuation,
        };
    }
    match check_continuation_transition(before, posted_debit, after) {
        Verdict::Established { checked } => Verdict::Established {
            checked: checked.min(confirmed_free_increase),
        },
        Verdict::Refuted { kind, loc, violation } => Verdict::Refuted { kind, loc, violation },
        Verdict::Rejected { reason } => Verdict::Rejected { reason },
    }
}

/// Recourse from an included pool to another pool whose unpaid obligation
/// can consume that pool's cash. The direction matters for asymmetric
/// guarantees. Both indices refer to the same authenticated account roster.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LiabilityEdge {
    pub pool: usize,
    pub liable: usize,
}

fn covered_pools(included: &[bool], covered: &[bool]) -> bool {
    if included.len() != covered.len() {
        return false;
    }
    let mut i = 0;
    while i < included.len() {
        if included[i] && !covered[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Check a proposed funding component against the complete recourse graph.
/// `covered` means that current evidence bounds all debits of that vertex.
/// Unproved segregation supplies a possible edge, never a proof of absence.
/// Local closure implies closure along every finite path, including cycles.
pub fn liability_closed(included: &[bool], covered: &[bool], edges: &[LiabilityEdge]) -> bool {
    if !covered_pools(included, covered) {
        return false;
    }
    let mut j = 0;
    while j < edges.len() {
        let edge = edges[j];
        if edge.pool >= included.len() || edge.liable >= included.len() {
            return false;
        }
        if included[edge.pool] && !included[edge.liable] {
            return false;
        }
        j += 1;
    }
    true
}

#[test]
fn recourse_closure_follows_directed_cycles_without_importing_unrelated_cash() {
    let edges = [
        LiabilityEdge { pool: 0, liable: 1 },
        LiabilityEdge { pool: 1, liable: 2 },
        LiabilityEdge { pool: 2, liable: 0 },
        LiabilityEdge { pool: 3, liable: 0 },
    ];
    let funded = [true, true, true, false];
    let missing = [true, true, false, false];
    assert!(liability_closed(&funded, &funded, &edges));
    assert!(!liability_closed(&missing, &funded, &edges));
    assert!(!liability_closed(&funded, &missing, &edges));
    assert!(!liability_closed(&funded, &funded[..3], &edges));
    assert!(!liability_closed(&funded[..3], &funded[..3], &edges));
    assert!(!liability_closed(&[true;4], &funded, &edges));
}

#[test]
fn release_requires_both_posted_slack_and_attributed_available_cash() {
    let before = Q::from_u64(10);
    let posted = Q::from_u64(3);
    let after = Q::from_u64(4);
    let recovered = |confirmed: &Q| confirmed_release(&before, &posted, &after, confirmed);
    for (confirmed, amount) in [(0, 0), (1, 1), (3, 3), (10, 3)] {
        assert!(matches!(recovered(&Q::from_u64(confirmed)),
            Verdict::Established { checked } if checked == Q::from_u64(amount)));
    }
    assert!(matches!(recovered(&posted.neg()), Verdict::Rejected { .. }));
    assert!(matches!(confirmed_release(&before, &posted, &before, &before),
        Verdict::Refuted { violation, .. } if violation == posted));
    assert!(matches!(confirmed_release(&before, &posted.neg(), &after, &before),
        Verdict::Established { checked } if checked == Q::from_u64(9)));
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

/// Realized loss of one *discharged* economic position. The caller must
/// establish the complete partition (principal, fees, financing and all
/// redemptions), not just a terminal order count. An overlapping position's
/// net payment occurs once. Profit never replenishes unrelated loss room.
pub fn closed_shortfall(signed_postings: &[Q]) -> Q {
    sum_postings(signed_postings).neg().max(&Q::zero())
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
