//! LCF exact-rational certificate verifier (`#![no_std]`, zero external dependencies).
//!
//! Every untrusted proposal from `proposer`, `reading`, or `latent` enters the kernel here and is
//! verified in `O(witness)` exact rational arithmetic (`exact::num::Q`), returning one of three
//! positive MECE outcomes:
//! - [`Verdict::Established`]: every invariant holds over all admissible worlds and pools;
//! - [`Verdict::Refuted`]: an explicit admissible witness (`witness_index`, `violation`) refutes
//!   the claim (driving proposer CEGIS refinement and `latent` supervision);
//! - [`Verdict::Rejected`]: malformed structure, dimension mismatch, or violated precondition.
//!
//! Covers all Track C1 formal verification obligations:
//! 1. Tier-1 primal-dual `[L, U]` brackets with finite-depth L2 books, non-convex flat ticket
//!    fees, right-tail cones, and worst-case loss budgets;
//! 2. Universal `PiecewiseAffinePayoff` global infimum verification over all `S in Q_{>= 0}`;
//! 3. Tier-2 credal KR / outward-Pinsker certificates with `law_never_shrinks_admitted` hard
//!    worst-case solvency over `Gamma`;
//! 4. Multi-pool segregated collateral, clearing portfolio margin (`mutually_exclusive_margin`,
//!    `directional_ladder_margin`), `O(n)` partial-fill proper-subset minimums, Phase-2 confirmed
//!    prefix release, CFTC-safe disjoint RFQ/passive-exit partitions, anti-Martingale treasury
//!    transfer conservation, and funded Value-of-Information (`VoI <= U - L`) claims.

use alloc::vec::Vec;

use crate::num::{Cmp, Q};
use crate::opt::Opt;

/// Positive MECE reason a certificate submission was structurally rejected.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RejectReason {
    EmptyWorldSet,
    EmptyInput,
    DimensionMismatch,
    InvalidIndex,
    NegativeQuantity,
    NonPositiveWeight,
    DepthExceeded,
    WeightMismatch,
    CostMismatch,
    LowerBoundMismatch,
    DualWeightSumInvalid,
    ShadowPriceMismatch,
    BudgetMultiplierInvalid,
    BudgetExceeded,
    UpperBoundMismatch,
    WeakDualityViolated,
    KnotsNotOrdered,
    ConditioningUncovered,
    InvalidProbabilityLaw,
    OutwardPinskerViolated,
    PayoffRangeViolated,
    DownsideRangeViolated,
    TransportedBoundMismatch,
    ExpectedFloorBelowTarget,
    DownsideExceedsBudget,
    DuplicatePool,
    PoolShortfall,
    PoolMissing,
    SameTransferPool,
    NonPositiveTransfer,
    MigrationUnavailable,
    EquityFloorViolated,
    VoiExceedsGap,
    TooFewLegs,
}

/// Exact kernel verdict for any submitted economic claim.
#[derive(Clone, PartialEq, Eq)]
pub enum Verdict<T> {
    /// Claim established in exact rational arithmetic.
    Established { checked: T },
    /// Claim refuted by an explicit admissible witness (world, tail ray, knot, or anchor index)
    /// and the exact positive magnitude of the violation.
    Refuted { witness_index: usize, violation: Q },
    /// Claim malformed or fails a structural/funding precondition.
    Rejected { reason: RejectReason },
}

fn eq_q(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Equal => true,
        Cmp::Less | Cmp::Greater => false,
    }
}

fn lt_q(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Less => true,
        Cmp::Equal | Cmp::Greater => false,
    }
}

fn le_q(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}

fn gt_q(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Greater => true,
        Cmp::Less | Cmp::Equal => false,
    }
}

fn is_nonneg(x: &Q) -> bool {
    !x.is_negative()
}

fn zero_vec(n: usize) -> Vec<Q> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < n {
        out.push(Q::zero());
        i += 1;
    }
    out
}

fn dot_q(a: &[Q], b: &[Q]) -> Opt<Q> {
    if a.len() != b.len() {
        return Opt::None;
    }
    let mut acc = Q::zero();
    let mut i: usize = 0;
    while i < a.len() {
        acc = acc.add(&a[i].mul(&b[i]));
        i += 1;
    }
    Opt::Some { value: acc }
}

fn eq_q_slice(a: &[Q], b: &[Q]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len() {
        if !eq_q(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

// =================================================================================================
// 1. Tier-1 Primal-Dual `[L, U]` Bracket Verifier
// =================================================================================================

/// One L2 book level with exact worst-case per-contract fee (`price`, `qty >= 0`, `fee >= 0`).
#[derive(Clone, PartialEq, Eq)]
pub struct CertBookLevel {
    pub price: Q,
    pub qty: Q,
    pub max_fee_per_ct: Q,
}

impl CertBookLevel {
    pub fn effective_buy_cost(&self) -> Q {
        self.price.add(&self.max_fee_per_ct)
    }

    pub fn effective_sell_receipt(&self) -> Q {
        self.price.sub(&self.max_fee_per_ct)
    }
}

/// Finite-depth L2 book for one instrument with optional non-convex flat ticket fee (`>= 0`).
#[derive(Clone, PartialEq, Eq)]
pub struct CertInstrumentBook {
    pub asks: Vec<CertBookLevel>,
    pub bids: Vec<CertBookLevel>,
    pub flat_ticket_fee: Q,
}

fn sum_ask_conjugate(asks: &[CertBookLevel], p: &Q, lambda: &Q) -> Q {
    let mut acc = Q::zero();
    let mut i: usize = 0;
    while i < asks.len() {
        let cost = asks[i].effective_buy_cost();
        let margin = p.sub(&cost).sub(&lambda.mul(&cost));
        if margin.is_positive() {
            acc = acc.add(&asks[i].qty.mul(&margin));
        }
        i += 1;
    }
    acc
}

fn sum_bid_conjugate(bids: &[CertBookLevel], p: &Q, lambda: &Q, cap: &Q) -> Q {
    let mut acc = Q::zero();
    let mut j: usize = 0;
    while j < bids.len() {
        let receipt = bids[j].effective_sell_receipt();
        let margin = receipt.sub(p).sub(&lambda.mul(&cap.sub(&receipt)));
        if margin.is_positive() {
            acc = acc.add(&bids[j].qty.mul(&margin));
        }
        j += 1;
    }
    acc
}

impl CertInstrumentBook {
    /// Convex conjugate `C_B^*(p; lambda, cap)` matching `proposer::bracket::InstrumentBook`.
    pub fn conjugate_at(&self, p: &Q, lambda: &Q, cap: &Q) -> Q {
        let asks_acc = sum_ask_conjugate(&self.asks, p, lambda);
        let bids_acc = sum_bid_conjugate(&self.bids, p, lambda, cap);
        let total = asks_acc.add(&bids_acc);
        Q::zero().max(&total.sub(&self.flat_ticket_fee))
    }
}

/// One canonical level-by-level fill on instrument `instrument`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertFill {
    pub instrument: usize,
    pub is_buy: bool,
    pub level_index: usize,
    pub qty: Q,
}

/// Worst-case loss budget across all worlds where instrument `k` pays in `[0, payout_caps[k]]`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertBudget {
    pub loss: Q,
    pub payout_caps: Vec<Q>,
}

/// Primal executable plan submitted for verification.
#[derive(Clone, PartialEq, Eq)]
pub struct CertPrimal {
    pub weights: Vec<Q>,
    pub fills: Vec<CertFill>,
    pub execution_cost: Q,
    pub worst_world_payoff: Q,
    pub lower_bound: Q,
}

/// One sparse dual weight `(index, weight)`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertDualEntry {
    pub index: usize,
    pub weight: Q,
}

/// Dual world-mixture and shadow-price witness submitted for verification.
#[derive(Clone, PartialEq, Eq)]
pub struct CertDual {
    pub support: Vec<CertDualEntry>,
    pub tail_multipliers: Vec<CertDualEntry>,
    pub shadow_prices: Vec<Q>,
    pub budget_multiplier: Q,
    pub upper_bound: Q,
}

/// Complete Tier-1 primal-dual bracket submission.
#[derive(Clone, PartialEq, Eq)]
pub struct CertTier1Bracket {
    pub primal: CertPrimal,
    pub dual: CertDual,
}

/// Checked Tier-1 bracket values established by [`check_tier1_bracket`].
#[derive(Clone, PartialEq, Eq)]
pub struct CheckedBracket {
    pub lower_bound: Q,
    pub upper_bound: Q,
    pub execution_cost: Q,
    pub worst_world_payoff: Q,
    pub certified_surplus: bool,
    pub provably_dead: bool,
}

fn validate_levels(levels: &[CertBookLevel]) -> bool {
    let mut i: usize = 0;
    while i < levels.len() {
        if levels[i].qty.is_negative() || levels[i].max_fee_per_ct.is_negative() {
            return false;
        }
        i += 1;
    }
    true
}

fn validate_books(books: &[CertInstrumentBook]) -> bool {
    let mut k: usize = 0;
    while k < books.len() {
        if books[k].flat_ticket_fee.is_negative()
            || !validate_levels(&books[k].asks)
            || !validate_levels(&books[k].bids)
        {
            return false;
        }
        k += 1;
    }
    true
}

#[allow(clippy::ptr_arg)]
fn add_scaled_row(acc: &mut Vec<Q>, weight: &Q, row: &[Q]) {
    let mut c: usize = 0;
    while c < acc.len() {
        let term = weight.mul(&row[c]);
        acc[c] = acc[c].add(&term);
        c += 1;
    }
}

fn init_used_asks(books: &[CertInstrumentBook]) -> Vec<Vec<Q>> {
    let mut out = Vec::new();
    let mut k: usize = 0;
    while k < books.len() {
        out.push(zero_vec(books[k].asks.len()));
        k += 1;
    }
    out
}

fn init_used_bids(books: &[CertInstrumentBook]) -> Vec<Vec<Q>> {
    let mut out = Vec::new();
    let mut k: usize = 0;
    while k < books.len() {
        out.push(zero_vec(books[k].bids.len()));
        k += 1;
    }
    out
}

struct FillTotals {
    net_weights: Vec<Q>,
    cost_before_tickets: Q,
}

fn accumulate_fills(books: &[CertInstrumentBook], fills: &[CertFill]) -> Verdict<FillTotals> {
    let n = books.len();
    let mut net_weights = zero_vec(n);
    let mut cost_before_tickets = Q::zero();
    let mut used_ask = init_used_asks(books);
    let mut used_bid = init_used_bids(books);

    let mut fi: usize = 0;
    while fi < fills.len() {
        let f = &fills[fi];
        if f.instrument >= n {
            return Verdict::Rejected {
                reason: RejectReason::InvalidIndex,
            };
        }
        if f.qty.is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::NegativeQuantity,
            };
        }
        if f.is_buy {
            if f.level_index >= books[f.instrument].asks.len() {
                return Verdict::Rejected {
                    reason: RejectReason::InvalidIndex,
                };
            }
            let next_used = used_ask[f.instrument][f.level_index].add(&f.qty);
            if gt_q(&next_used, &books[f.instrument].asks[f.level_index].qty) {
                return Verdict::Rejected {
                    reason: RejectReason::DepthExceeded,
                };
            }
            used_ask[f.instrument][f.level_index] = next_used;
            net_weights[f.instrument] = net_weights[f.instrument].add(&f.qty);
            let unit_cost = books[f.instrument].asks[f.level_index].effective_buy_cost();
            cost_before_tickets = cost_before_tickets.add(&f.qty.mul(&unit_cost));
        } else {
            if f.level_index >= books[f.instrument].bids.len() {
                return Verdict::Rejected {
                    reason: RejectReason::InvalidIndex,
                };
            }
            let next_used = used_bid[f.instrument][f.level_index].add(&f.qty);
            if gt_q(&next_used, &books[f.instrument].bids[f.level_index].qty) {
                return Verdict::Rejected {
                    reason: RejectReason::DepthExceeded,
                };
            }
            used_bid[f.instrument][f.level_index] = next_used;
            net_weights[f.instrument] = net_weights[f.instrument].sub(&f.qty);
            let unit_receipt = books[f.instrument].bids[f.level_index].effective_sell_receipt();
            cost_before_tickets = cost_before_tickets.sub(&f.qty.mul(&unit_receipt));
        }
        fi += 1;
    }

    Verdict::Established {
        checked: FillTotals {
            net_weights,
            cost_before_tickets,
        },
    }
}

fn sum_ticket_fees(books: &[CertInstrumentBook], weights: &[Q]) -> Q {
    let mut fees = Q::zero();
    let mut k: usize = 0;
    while k < books.len() {
        if !weights[k].is_zero() {
            fees = fees.add(&books[k].flat_ticket_fee);
        }
        k += 1;
    }
    fees
}

fn check_world_payoffs(
    world_payoffs: &[Vec<Q>],
    weights: &[Q],
    worst_world_payoff: &Q,
) -> Verdict<bool> {
    let mut wi: usize = 0;
    while wi < world_payoffs.len() {
        let pay = match dot_q(&world_payoffs[wi], weights) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                };
            }
        };
        if lt_q(&pay, worst_world_payoff) {
            return Verdict::Refuted {
                witness_index: wi,
                violation: worst_world_payoff.sub(&pay),
            };
        }
        wi += 1;
    }
    Verdict::Established { checked: true }
}

fn check_tail_slopes(tail_slope_constraints: &[Vec<Q>], weights: &[Q]) -> Verdict<bool> {
    let mut ti: usize = 0;
    while ti < tail_slope_constraints.len() {
        let slope = match dot_q(&tail_slope_constraints[ti], weights) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                };
            }
        };
        if slope.is_negative() {
            return Verdict::Refuted {
                witness_index: ti,
                violation: slope.neg(),
            };
        }
        ti += 1;
    }
    Verdict::Established { checked: true }
}

fn build_dual_world_shadow(
    n: usize,
    world_payoffs: &[Vec<Q>],
    support: &[CertDualEntry],
) -> Verdict<Vec<Q>> {
    let mut prob_sum = Q::zero();
    let mut shadow = zero_vec(n);
    let mut si: usize = 0;
    while si < support.len() {
        let entry = &support[si];
        if entry.index >= world_payoffs.len() {
            return Verdict::Rejected {
                reason: RejectReason::InvalidIndex,
            };
        }
        if !entry.weight.is_positive() {
            return Verdict::Rejected {
                reason: RejectReason::NonPositiveWeight,
            };
        }
        if world_payoffs[entry.index].len() != n {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        }
        prob_sum = prob_sum.add(&entry.weight);
        add_scaled_row(&mut shadow, &entry.weight, &world_payoffs[entry.index]);
        si += 1;
    }
    if !eq_q(&prob_sum, &Q::one()) {
        return Verdict::Rejected {
            reason: RejectReason::DualWeightSumInvalid,
        };
    }
    Verdict::Established { checked: shadow }
}

fn add_dual_tail_shadow(
    mut shadow: Vec<Q>,
    tail_slope_constraints: &[Vec<Q>],
    tail_multipliers: &[CertDualEntry],
) -> Verdict<Vec<Q>> {
    let n = shadow.len();
    let mut eti: usize = 0;
    while eti < tail_multipliers.len() {
        let entry = &tail_multipliers[eti];
        if entry.index >= tail_slope_constraints.len() {
            return Verdict::Rejected {
                reason: RejectReason::InvalidIndex,
            };
        }
        if !entry.weight.is_positive() {
            return Verdict::Rejected {
                reason: RejectReason::NonPositiveWeight,
            };
        }
        if tail_slope_constraints[entry.index].len() != n {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        }
        add_scaled_row(
            &mut shadow,
            &entry.weight,
            &tail_slope_constraints[entry.index],
        );
        eti += 1;
    }
    Verdict::Established { checked: shadow }
}

fn budget_risk_of(books: &[CertInstrumentBook], payout_caps: &[Q], fills: &[CertFill]) -> Q {
    let mut risk = Q::zero();
    let mut i: usize = 0;
    while i < fills.len() {
        let f = &fills[i];
        let per = if f.is_buy {
            books[f.instrument].asks[f.level_index].effective_buy_cost()
        } else {
            payout_caps[f.instrument]
                .sub(&books[f.instrument].bids[f.level_index].effective_sell_receipt())
        };
        risk = risk.add(&f.qty.mul(&per));
        i += 1;
    }
    risk
}

fn sum_book_conjugates(
    books: &[CertInstrumentBook],
    shadow_prices: &[Q],
    lambda: &Q,
    budget: &Opt<CertBudget>,
) -> Q {
    let mut acc = Q::zero();
    let mut bk: usize = 0;
    while bk < books.len() {
        let cap = match budget {
            Opt::Some { value: b } => b.payout_caps[bk].clone(),
            Opt::None => Q::zero(),
        };
        let c_star = books[bk].conjugate_at(&shadow_prices[bk], lambda, &cap);
        acc = acc.add(&c_star);
        bk += 1;
    }
    acc
}

/// Verify a Tier-1 primal-dual `[L, U]` bracket in `O(witness)` exact rational arithmetic.
pub fn check_tier1_bracket(
    books: &[CertInstrumentBook],
    world_payoffs: &[Vec<Q>],
    tail_slope_constraints: &[Vec<Q>],
    budget: &Opt<CertBudget>,
    bracket: &CertTier1Bracket,
) -> Verdict<CheckedBracket> {
    let n = books.len();
    if world_payoffs.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyWorldSet,
        };
    }
    if !validate_books(books) {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    if bracket.primal.weights.len() != n || bracket.dual.shadow_prices.len() != n {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }

    let totals = match accumulate_fills(books, &bracket.primal.fills) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            witness_index,
            violation,
        } => {
            return Verdict::Refuted {
                witness_index,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    };

    if !eq_q_slice(&totals.net_weights, &bracket.primal.weights) {
        return Verdict::Rejected {
            reason: RejectReason::WeightMismatch,
        };
    }
    let total_cost = totals
        .cost_before_tickets
        .add(&sum_ticket_fees(books, &totals.net_weights));
    if !eq_q(&total_cost, &bracket.primal.execution_cost) {
        return Verdict::Rejected {
            reason: RejectReason::CostMismatch,
        };
    }

    match check_world_payoffs(
        world_payoffs,
        &bracket.primal.weights,
        &bracket.primal.worst_world_payoff,
    ) {
        Verdict::Established { .. } => {}
        Verdict::Refuted {
            witness_index,
            violation,
        } => {
            return Verdict::Refuted {
                witness_index,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }

    match check_tail_slopes(tail_slope_constraints, &bracket.primal.weights) {
        Verdict::Established { .. } => {}
        Verdict::Refuted {
            witness_index,
            violation,
        } => {
            return Verdict::Refuted {
                witness_index,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }

    let expected_lb = bracket
        .primal
        .worst_world_payoff
        .sub(&bracket.primal.execution_cost);
    if !eq_q(&bracket.primal.lower_bound, &expected_lb) {
        return Verdict::Rejected {
            reason: RejectReason::LowerBoundMismatch,
        };
    }

    let world_shadow = match build_dual_world_shadow(n, world_payoffs, &bracket.dual.support) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            witness_index,
            violation,
        } => {
            return Verdict::Refuted {
                witness_index,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    };
    let expected_shadow = match add_dual_tail_shadow(
        world_shadow,
        tail_slope_constraints,
        &bracket.dual.tail_multipliers,
    ) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            witness_index,
            violation,
        } => {
            return Verdict::Refuted {
                witness_index,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    };
    if !eq_q_slice(&expected_shadow, &bracket.dual.shadow_prices) {
        return Verdict::Rejected {
            reason: RejectReason::ShadowPriceMismatch,
        };
    }

    let lambda = &bracket.dual.budget_multiplier;
    let budget_term = match budget {
        Opt::Some { value: b } => {
            if b.payout_caps.len() != n {
                return Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                };
            }
            if b.loss.is_negative() {
                return Verdict::Rejected {
                    reason: RejectReason::NegativeQuantity,
                };
            }
            if lambda.is_negative() {
                return Verdict::Rejected {
                    reason: RejectReason::BudgetMultiplierInvalid,
                };
            }
            let risk = budget_risk_of(books, &b.payout_caps, &bracket.primal.fills);
            if gt_q(&risk, &b.loss) {
                return Verdict::Rejected {
                    reason: RejectReason::BudgetExceeded,
                };
            }
            lambda.mul(&b.loss)
        }
        Opt::None => {
            if !lambda.is_zero() {
                return Verdict::Rejected {
                    reason: RejectReason::BudgetMultiplierInvalid,
                };
            }
            Q::zero()
        }
    };

    let conj_sum = budget_term.add(&sum_book_conjugates(
        books,
        &bracket.dual.shadow_prices,
        lambda,
        budget,
    ));
    if !eq_q(&conj_sum, &bracket.dual.upper_bound) {
        return Verdict::Rejected {
            reason: RejectReason::UpperBoundMismatch,
        };
    }
    if !le_q(&bracket.primal.lower_bound, &bracket.dual.upper_bound) {
        return Verdict::Rejected {
            reason: RejectReason::WeakDualityViolated,
        };
    }

    let certified_surplus = bracket.primal.lower_bound.is_positive();
    let provably_dead = !bracket.dual.upper_bound.is_positive();
    Verdict::Established {
        checked: CheckedBracket {
            lower_bound: bracket.primal.lower_bound.clone(),
            upper_bound: bracket.dual.upper_bound.clone(),
            execution_cost: bracket.primal.execution_cost.clone(),
            worst_world_payoff: bracket.primal.worst_world_payoff.clone(),
            certified_surplus,
            provably_dead,
        },
    }
}

// =================================================================================================
// 2. Universal `PiecewiseAffinePayoff` Global Infimum Verifier Over All `S in Q_{>= 0}`
// =================================================================================================

/// One affine piece over `[start_knot, next_knot)` with independent point value at `start_knot`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertAffinePiece {
    pub start_knot: Q,
    pub at_knot: Q,
    pub right_limit: Q,
    pub slope: Q,
}

fn knots_strictly_increasing(pieces: &[CertAffinePiece]) -> bool {
    let mut i: usize = 1;
    while i < pieces.len() {
        if !lt_q(&pieces[i - 1].start_knot, &pieces[i].start_knot) {
            return false;
        }
        i += 1;
    }
    true
}

fn min_over_knots(pieces: &[CertAffinePiece]) -> Q {
    let mut best = pieces[0].at_knot.min(&pieces[0].right_limit);
    let mut k: usize = 1;
    while k < pieces.len() {
        let prev = &pieces[k - 1];
        let cur = &pieces[k];
        let dx = cur.start_knot.sub(&prev.start_knot);
        let left_lim = prev.right_limit.add(&prev.slope.mul(&dx));
        best = best.min(&left_lim).min(&cur.at_knot).min(&cur.right_limit);
        k += 1;
    }
    best
}

/// Verify piece ordering (`start_knot[0] == 0`, strictly increasing knots), verify non-negative
/// right-tail slope (`S -> +infty`), and compute the exact global infimum over ALL `S in Q_{>= 0}`
/// in `O(knots)`.
pub fn check_piecewise_infimum(pieces: &[CertAffinePiece]) -> Verdict<Q> {
    if pieces.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    if !pieces[0].start_knot.is_zero() || !knots_strictly_increasing(pieces) {
        return Verdict::Rejected {
            reason: RejectReason::KnotsNotOrdered,
        };
    }
    let last_idx = pieces.len() - 1;
    if pieces[last_idx].slope.is_negative() {
        return Verdict::Refuted {
            witness_index: last_idx,
            violation: pieces[last_idx].slope.neg(),
        };
    }
    Verdict::Established {
        checked: min_over_knots(pieces),
    }
}

// =================================================================================================
// 3. Tier-2 Credal KR / Outward-Pinsker Verifier (`law_never_shrinks_admitted`)
// =================================================================================================

/// Submitted Tier-2 credal trajectory transport certificate.
#[derive(Clone, PartialEq, Eq)]
pub struct CertTier2Credal {
    pub anchors: Vec<Vec<Q>>,
    pub kl_budget_rho: Q,
    pub outward_tv_radius_d: Q,
    pub payoff_vec: Vec<Q>,
    pub downside_vec: Vec<Q>,
    pub pay_lo: Q,
    pub pay_hi: Q,
    pub down_lo: Q,
    pub down_hi: Q,
    pub min_anchor_pay: Q,
    pub max_anchor_down: Q,
    pub transported_pay_floor: Q,
    pub transported_downside_ceil: Q,
    pub conditioning_covered: bool,
}

/// Checked Tier-2 credal bounds established by [`check_tier2_credal`].
#[derive(Clone, PartialEq, Eq)]
pub struct CheckedCredal {
    pub transported_pay_floor: Q,
    pub transported_downside_ceil: Q,
    pub worst_world_downside: Q,
}

fn check_probability_law(probs: &[Q], expected_len: usize) -> bool {
    if probs.len() != expected_len || expected_len == 0 {
        return false;
    }
    let mut sum = Q::zero();
    let mut i: usize = 0;
    while i < probs.len() {
        if probs[i].is_negative() {
            return false;
        }
        sum = sum.add(&probs[i]);
        i += 1;
    }
    eq_q(&sum, &Q::one())
}

fn check_credal_worlds(cert: &CertTier2Credal, hard_solvency_cap: &Opt<Q>) -> Verdict<Q> {
    let n = cert.payoff_vec.len();
    let mut worst_down = cert.downside_vec[0].clone();
    let mut i: usize = 0;
    while i < n {
        if !le_q(&cert.pay_lo, &cert.payoff_vec[i]) || !le_q(&cert.payoff_vec[i], &cert.pay_hi) {
            return Verdict::Rejected {
                reason: RejectReason::PayoffRangeViolated,
            };
        }
        if !le_q(&cert.down_lo, &cert.downside_vec[i])
            || !le_q(&cert.downside_vec[i], &cert.down_hi)
        {
            return Verdict::Rejected {
                reason: RejectReason::DownsideRangeViolated,
            };
        }
        if gt_q(&cert.downside_vec[i], &worst_down) {
            worst_down = cert.downside_vec[i].clone();
        }
        if let Opt::Some { value: cap } = hard_solvency_cap {
            if gt_q(&cert.downside_vec[i], cap) {
                return Verdict::Refuted {
                    witness_index: i,
                    violation: cert.downside_vec[i].sub(cap),
                };
            }
        }
        i += 1;
    }
    Verdict::Established {
        checked: worst_down,
    }
}

fn check_credal_anchors(cert: &CertTier2Credal) -> Verdict<bool> {
    let n = cert.payoff_vec.len();
    let mut ai: usize = 0;
    while ai < cert.anchors.len() {
        if !check_probability_law(&cert.anchors[ai], n) {
            return Verdict::Rejected {
                reason: RejectReason::InvalidProbabilityLaw,
            };
        }
        let ep = match dot_q(&cert.anchors[ai], &cert.payoff_vec) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                };
            }
        };
        let ed = match dot_q(&cert.anchors[ai], &cert.downside_vec) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                };
            }
        };
        if lt_q(&ep, &cert.min_anchor_pay) {
            return Verdict::Refuted {
                witness_index: ai,
                violation: cert.min_anchor_pay.sub(&ep),
            };
        }
        if gt_q(&ed, &cert.max_anchor_down) {
            return Verdict::Refuted {
                witness_index: ai,
                violation: ed.sub(&cert.max_anchor_down),
            };
        }
        ai += 1;
    }
    Verdict::Established { checked: true }
}

/// Verify a Tier-2 credal KR certificate with outward Pinsker (`rho <= 2 * d^2`) and optional
/// hard worst-case solvency cap over ALL admissible worlds `Gamma` (`law_never_shrinks_admitted`).
pub fn check_tier2_credal(
    cert: &CertTier2Credal,
    min_expected: &Q,
    loss_budget: &Q,
    hard_solvency_cap: &Opt<Q>,
) -> Verdict<CheckedCredal> {
    if !cert.conditioning_covered {
        return Verdict::Rejected {
            reason: RejectReason::ConditioningUncovered,
        };
    }
    if cert.anchors.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    let n = cert.payoff_vec.len();
    if n == 0 || cert.downside_vec.len() != n {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if cert.kl_budget_rho.is_negative() || cert.outward_tv_radius_d.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let two_d_sq = Q::from_u64(2)
        .mul(&cert.outward_tv_radius_d)
        .mul(&cert.outward_tv_radius_d);
    if !le_q(&cert.kl_budget_rho, &two_d_sq) {
        return Verdict::Rejected {
            reason: RejectReason::OutwardPinskerViolated,
        };
    }

    let worst_down = match check_credal_worlds(cert, hard_solvency_cap) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            witness_index,
            violation,
        } => {
            return Verdict::Refuted {
                witness_index,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    };

    match check_credal_anchors(cert) {
        Verdict::Established { .. } => {}
        Verdict::Refuted {
            witness_index,
            violation,
        } => {
            return Verdict::Refuted {
                witness_index,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }

    let pay_span = cert.pay_hi.sub(&cert.pay_lo);
    let down_span = cert.down_hi.sub(&cert.down_lo);
    let expected_floor = cert
        .min_anchor_pay
        .sub(&pay_span.mul(&cert.outward_tv_radius_d));
    let expected_ceil = cert
        .max_anchor_down
        .add(&down_span.mul(&cert.outward_tv_radius_d));
    if !eq_q(&cert.transported_pay_floor, &expected_floor)
        || !eq_q(&cert.transported_downside_ceil, &expected_ceil)
    {
        return Verdict::Rejected {
            reason: RejectReason::TransportedBoundMismatch,
        };
    }
    if !le_q(min_expected, &cert.transported_pay_floor) {
        return Verdict::Rejected {
            reason: RejectReason::ExpectedFloorBelowTarget,
        };
    }
    if !le_q(&cert.transported_downside_ceil, loss_budget) {
        return Verdict::Rejected {
            reason: RejectReason::DownsideExceedsBudget,
        };
    }

    Verdict::Established {
        checked: CheckedCredal {
            transported_pay_floor: cert.transported_pay_floor.clone(),
            transported_downside_ceil: cert.transported_downside_ceil.clone(),
            worst_world_downside: worst_down,
        },
    }
}

// =================================================================================================
// 4. Multi-Pool Collateral, Clearing Margin, Partial-Fill Prefix, Treasury & VoI Verifiers
// =================================================================================================

/// Exact clearing margin on mutually exclusive shorts (`M_excl(-n) = max_i n_i`).
pub fn mutually_exclusive_margin(short_sizes: &[Q]) -> Verdict<Q> {
    let mut m = Q::zero();
    let mut i: usize = 0;
    while i < short_sizes.len() {
        if short_sizes[i].is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::NegativeQuantity,
            };
        }
        if gt_q(&short_sizes[i], &m) {
            m = short_sizes[i].clone();
        }
        i += 1;
    }
    Verdict::Established { checked: m }
}

/// Exact directional threshold-ladder margin (`M_dir(q) = max_j max(0, -sum_{i < j} q_i)`).
pub fn directional_ladder_margin(signed_positions: &[Q]) -> Q {
    let mut prefix = Q::zero();
    let mut worst = Q::zero();
    let mut i: usize = 0;
    while i < signed_positions.len() {
        prefix = prefix.add(&signed_positions[i]);
        let deficit = prefix.neg();
        if gt_q(&deficit, &worst) {
            worst = deficit;
        }
        i += 1;
    }
    worst
}

/// Exact `O(n)` minimum over all `2^n - 2` nonempty proper subsets of `leg_returns` (`n >= 2`).
pub fn proper_subset_partial_fill_min(leg_returns: &[Q]) -> Verdict<Q> {
    if leg_returns.len() < 2 {
        return Verdict::Rejected {
            reason: RejectReason::TooFewLegs,
        };
    }
    let mut neg_sum = Q::zero();
    let mut neg_count: usize = 0;
    let mut max_val = leg_returns[0].clone();
    let mut min_val = leg_returns[0].clone();
    let mut i: usize = 0;
    while i < leg_returns.len() {
        if leg_returns[i].is_negative() {
            neg_sum = neg_sum.add(&leg_returns[i]);
            neg_count += 1;
        }
        if gt_q(&leg_returns[i], &max_val) {
            max_val = leg_returns[i].clone();
        }
        if lt_q(&leg_returns[i], &min_val) {
            min_val = leg_returns[i].clone();
        }
        i += 1;
    }
    let result = if neg_count == 0 {
        min_val
    } else if neg_count == leg_returns.len() {
        neg_sum.sub(&max_val)
    } else {
        neg_sum
    };
    Verdict::Established { checked: result }
}

/// Phase-2 prefix cash feasibility gate strictly conditioned on confirmed Phase-1 release.
pub fn check_phase2_prefix_release(
    initial_free_bp: &Q,
    confirmed_phase1_release: &Q,
    phase2_cost: &Q,
) -> Verdict<Q> {
    if !is_nonneg(initial_free_bp)
        || !is_nonneg(confirmed_phase1_release)
        || !is_nonneg(phase2_cost)
    {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let available = initial_free_bp.add(confirmed_phase1_release);
    if !le_q(phase2_cost, &available) {
        return Verdict::Rejected {
            reason: RejectReason::PoolShortfall,
        };
    }
    Verdict::Established {
        checked: available.sub(phase2_cost),
    }
}

/// CFTC-safe disjoint RFQ vs passive-exit inventory partition check (`q_rfq + q_exit <= owned`).
pub fn check_disjoint_rfq_exit(
    owned_parent_qty: &Q,
    q_rfq_cover: &Q,
    q_passive_exit: &Q,
) -> Verdict<Q> {
    if !is_nonneg(owned_parent_qty) || !is_nonneg(q_rfq_cover) || !is_nonneg(q_passive_exit) {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let total = q_rfq_cover.add(q_passive_exit);
    if !le_q(&total, owned_parent_qty) {
        return Verdict::Rejected {
            reason: RejectReason::DepthExceeded,
        };
    }
    Verdict::Established {
        checked: owned_parent_qty.sub(&total),
    }
}

/// Authenticated segregated pool state keyed by dense integer `pool_id`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertPoolBalance {
    pub pool_id: u64,
    pub cash: Q,
    pub existing_encumbrance: Q,
}

/// Per-pool reserve or post-cancel encumbrance entry keyed by `pool_id`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertPoolEntry {
    pub pool_id: u64,
    pub amount: Q,
}

fn find_pool_index(pools: &[CertPoolBalance], pool_id: u64) -> Opt<usize> {
    let mut i: usize = 0;
    while i < pools.len() {
        if pools[i].pool_id == pool_id {
            return Opt::Some { value: i };
        }
        i += 1;
    }
    Opt::None
}

fn has_pool_id_from(pools: &[CertPoolBalance], start: usize, target_id: u64) -> bool {
    let mut j = start;
    while j < pools.len() {
        if pools[j].pool_id == target_id {
            return true;
        }
        j += 1;
    }
    false
}

fn check_pools_unique_and_solvent(pools: &[CertPoolBalance]) -> Verdict<bool> {
    let mut i: usize = 0;
    while i < pools.len() {
        if pools[i].existing_encumbrance.is_negative()
            || !le_q(&pools[i].existing_encumbrance, &pools[i].cash)
        {
            return Verdict::Rejected {
                reason: RejectReason::PoolShortfall,
            };
        }
        if has_pool_id_from(pools, i + 1, pools[i].pool_id) {
            return Verdict::Rejected {
                reason: RejectReason::DuplicatePool,
            };
        }
        i += 1;
    }
    Verdict::Established { checked: true }
}

fn accumulate_pool_reserves(
    pools: &[CertPoolBalance],
    additional_reserves: &[CertPoolEntry],
) -> Verdict<Vec<Q>> {
    let mut added = zero_vec(pools.len());
    let mut ri: usize = 0;
    while ri < additional_reserves.len() {
        let entry = &additional_reserves[ri];
        if entry.amount.is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::NegativeQuantity,
            };
        }
        let idx = match find_pool_index(pools, entry.pool_id) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::PoolMissing,
                };
            }
        };
        added[idx] = added[idx].add(&entry.amount);
        ri += 1;
    }
    Verdict::Established { checked: added }
}

fn check_pool_headroom(pools: &[CertPoolBalance], added: &[Q]) -> Verdict<Q> {
    let mut total_headroom = Q::zero();
    let mut pi: usize = 0;
    while pi < pools.len() {
        let needed = pools[pi].existing_encumbrance.add(&added[pi]);
        if !le_q(&needed, &pools[pi].cash) {
            return Verdict::Rejected {
                reason: RejectReason::PoolShortfall,
            };
        }
        total_headroom = total_headroom.add(&pools[pi].cash.sub(&needed));
        pi += 1;
    }
    Verdict::Established {
        checked: total_headroom,
    }
}

fn check_post_cancel_floors(
    pools: &[CertPoolBalance],
    post_cancel_floors: &[CertPoolEntry],
) -> Verdict<bool> {
    let mut ci: usize = 0;
    while ci < post_cancel_floors.len() {
        let entry = &post_cancel_floors[ci];
        if entry.amount.is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::NegativeQuantity,
            };
        }
        let idx = match find_pool_index(pools, entry.pool_id) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::PoolMissing,
                };
            }
        };
        if !le_q(&entry.amount, &pools[idx].cash) {
            return Verdict::Rejected {
                reason: RejectReason::PoolShortfall,
            };
        }
        ci += 1;
    }
    Verdict::Established { checked: true }
}

/// Segregated multi-pool funding verification (`Query.lean` §6):
/// - Rejects duplicate pools or any pool already in maintenance shortfall (`encumbrance > cash`);
/// - Accumulates all `additional_reserves` per pool (preventing split-entry bypass) and verifies
///   `existing_encumbrance + total_additional <= cash` on every segregated pool;
/// - Verifies every `post_cancel_floors` entry has `0 <= floor <= cash` on its pool;
/// - Returns aggregate post-reserve free headroom across all pools.
pub fn check_pool_funding(
    pools: &[CertPoolBalance],
    additional_reserves: &[CertPoolEntry],
    post_cancel_floors: &[CertPoolEntry],
) -> Verdict<Q> {
    match check_pools_unique_and_solvent(pools) {
        Verdict::Established { .. } => {}
        Verdict::Refuted {
            witness_index,
            violation,
        } => {
            return Verdict::Refuted {
                witness_index,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    let added = match accumulate_pool_reserves(pools, additional_reserves) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            witness_index,
            violation,
        } => {
            return Verdict::Refuted {
                witness_index,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    };
    let total_headroom = match check_pool_headroom(pools, &added) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            witness_index,
            violation,
        } => {
            return Verdict::Refuted {
                witness_index,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    };
    match check_post_cancel_floors(pools, post_cancel_floors) {
        Verdict::Established { .. } => Verdict::Established {
            checked: total_headroom,
        },
        Verdict::Refuted {
            witness_index,
            violation,
        } => Verdict::Refuted {
            witness_index,
            violation,
        },
        Verdict::Rejected { reason } => Verdict::Rejected { reason },
    }
}

/// Anti-Martingale provenance-gated cross-pool transfer check (`CollateralNetwork.lean`).
#[allow(clippy::too_many_arguments)]
pub fn check_treasury_transfer(
    from_pool_id: u64,
    to_pool_id: u64,
    from_cash: &Q,
    mig_avail: &Q,
    total_equity: &Q,
    equity_floor: &Q,
    amount: &Q,
    fee: &Q,
) -> Verdict<Q> {
    if from_pool_id == to_pool_id {
        return Verdict::Rejected {
            reason: RejectReason::SameTransferPool,
        };
    }
    if !amount.is_positive() {
        return Verdict::Rejected {
            reason: RejectReason::NonPositiveTransfer,
        };
    }
    if fee.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    if !le_q(amount, mig_avail) {
        return Verdict::Rejected {
            reason: RejectReason::MigrationUnavailable,
        };
    }
    let outlay = amount.add(fee);
    if !le_q(&outlay, from_cash) {
        return Verdict::Rejected {
            reason: RejectReason::PoolShortfall,
        };
    }
    let post_equity = total_equity.sub(fee);
    if lt_q(&post_equity, equity_floor) {
        return Verdict::Rejected {
            reason: RejectReason::EquityFloorViolated,
        };
    }
    Verdict::Established {
        checked: post_equity,
    }
}

/// Funded Value-of-Information (`DeskWork`) certificate verifier (`VoI <= U - L` and funded).
pub fn check_voi_claim(
    lower_bound: &Q,
    upper_bound: &Q,
    claimed_voi: &Q,
    inquiry_cost: &Q,
    pool_headroom: &Q,
) -> Verdict<Q> {
    if !le_q(lower_bound, upper_bound) {
        return Verdict::Rejected {
            reason: RejectReason::WeakDualityViolated,
        };
    }
    if claimed_voi.is_negative() || inquiry_cost.is_negative() || pool_headroom.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let gap = upper_bound.sub(lower_bound);
    if gt_q(claimed_voi, &gap) {
        return Verdict::Rejected {
            reason: RejectReason::VoiExceedsGap,
        };
    }
    if gt_q(inquiry_cost, pool_headroom) {
        return Verdict::Rejected {
            reason: RejectReason::PoolShortfall,
        };
    }
    Verdict::Established {
        checked: claimed_voi.sub(inquiry_cost),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::num::{PosMag, Sign};

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nz"))
    }

    fn neg_ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Neg, numer, PosMag::from_u64(denom).expect("nz"))
    }

    #[test]
    fn tier1_bracket_establishes_valid_arb_and_refutes_overstated_world_payoff() {
        let books = vec![
            CertInstrumentBook {
                asks: vec![CertBookLevel {
                    price: ratio(45, 100),
                    qty: Q::from_u64(10),
                    max_fee_per_ct: ratio(1, 100),
                }],
                bids: vec![],
                flat_ticket_fee: Q::zero(),
            },
            CertInstrumentBook {
                asks: vec![CertBookLevel {
                    price: ratio(45, 100),
                    qty: Q::from_u64(10),
                    max_fee_per_ct: ratio(1, 100),
                }],
                bids: vec![],
                flat_ticket_fee: Q::zero(),
            },
        ];
        let worlds = vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]];
        let bracket = CertTier1Bracket {
            primal: CertPrimal {
                weights: vec![Q::from_u64(10), Q::from_u64(10)],
                fills: vec![
                    CertFill {
                        instrument: 0,
                        is_buy: true,
                        level_index: 0,
                        qty: Q::from_u64(10),
                    },
                    CertFill {
                        instrument: 1,
                        is_buy: true,
                        level_index: 0,
                        qty: Q::from_u64(10),
                    },
                ],
                execution_cost: ratio(92, 10),
                worst_world_payoff: Q::from_u64(10),
                lower_bound: ratio(8, 10),
            },
            dual: CertDual {
                support: vec![
                    CertDualEntry {
                        index: 0,
                        weight: ratio(1, 2),
                    },
                    CertDualEntry {
                        index: 1,
                        weight: ratio(1, 2),
                    },
                ],
                tail_multipliers: vec![],
                shadow_prices: vec![ratio(1, 2), ratio(1, 2)],
                budget_multiplier: Q::zero(),
                upper_bound: ratio(8, 10),
            },
        };
        let v = check_tier1_bracket(&books, &worlds, &[], &Opt::None, &bracket);
        assert!(matches!(
            v,
            Verdict::Established {
                checked: CheckedBracket {
                    certified_surplus: true,
                    provably_dead: false,
                    ..
                }
            }
        ));

        let mut non_exhaustive = worlds.clone();
        non_exhaustive.push(vec![Q::zero(), Q::zero()]);
        let refuted = check_tier1_bracket(&books, &non_exhaustive, &[], &Opt::None, &bracket);
        assert!(matches!(
            refuted,
            Verdict::Refuted {
                witness_index: 2,
                ..
            }
        ));
    }

    #[test]
    fn piecewise_infimum_verifies_bounded_and_refutes_negative_tail() {
        let bounded = vec![
            CertAffinePiece {
                start_knot: Q::zero(),
                at_knot: Q::from_u64(2),
                right_limit: Q::from_u64(2),
                slope: neg_ratio(1, 1),
            },
            CertAffinePiece {
                start_knot: Q::from_u64(5),
                at_knot: neg_ratio(3, 1),
                right_limit: neg_ratio(3, 1),
                slope: Q::zero(),
            },
        ];
        assert!(matches!(
            check_piecewise_infimum(&bounded),
            Verdict::Established { checked } if eq_q(&checked, &neg_ratio(3, 1))
        ));

        let unbounded = vec![CertAffinePiece {
            start_knot: Q::zero(),
            at_knot: Q::zero(),
            right_limit: Q::zero(),
            slope: neg_ratio(1, 2),
        }];
        assert!(matches!(
            check_piecewise_infimum(&unbounded),
            Verdict::Refuted { witness_index: 0, .. }
        ));
    }

    #[test]
    fn tier2_credal_enforces_pinsker_and_hard_solvency_over_all_worlds() {
        let cert = CertTier2Credal {
            anchors: vec![vec![ratio(9, 10), ratio(1, 10)]],
            kl_budget_rho: ratio(1, 200),
            outward_tv_radius_d: ratio(1, 20),
            payoff_vec: vec![ratio(1, 10), neg_ratio(1, 1)],
            downside_vec: vec![Q::zero(), Q::one()],
            pay_lo: neg_ratio(1, 1),
            pay_hi: ratio(1, 10),
            down_lo: Q::zero(),
            down_hi: Q::one(),
            min_anchor_pay: neg_ratio(1, 100),
            max_anchor_down: ratio(1, 10),
            transported_pay_floor: neg_ratio(13, 200),
            transported_downside_ceil: ratio(3, 20),
            conditioning_covered: true,
        };
        assert!(matches!(
            check_tier2_credal(
                &cert,
                &neg_ratio(1, 10),
                &ratio(2, 10),
                &Opt::Some { value: Q::one() }
            ),
            Verdict::Established { .. }
        ));
        assert!(matches!(
            check_tier2_credal(
                &cert,
                &neg_ratio(1, 10),
                &ratio(2, 10),
                &Opt::Some {
                    value: ratio(1, 2)
                }
            ),
            Verdict::Refuted {
                witness_index: 1,
                ..
            }
        ));
    }

    #[test]
    fn pool_funding_margin_partial_fill_transfer_and_voi_checks_hold() {
        let pools = vec![
            CertPoolBalance {
                pool_id: 1,
                cash: Q::from_u64(100),
                existing_encumbrance: Q::from_u64(40),
            },
            CertPoolBalance {
                pool_id: 2,
                cash: Q::from_u64(50),
                existing_encumbrance: Q::from_u64(10),
            },
        ];
        let adds = vec![
            CertPoolEntry {
                pool_id: 1,
                amount: Q::from_u64(35),
            },
            CertPoolEntry {
                pool_id: 1,
                amount: Q::from_u64(30),
            },
        ];
        assert!(matches!(
            check_pool_funding(&pools, &adds, &[]),
            Verdict::Rejected {
                reason: RejectReason::PoolShortfall
            }
        ));

        let legs = vec![
            neg_ratio(1, 10),
            neg_ratio(2, 10),
            neg_ratio(3, 10),
            ratio(5, 10),
            ratio(1, 10),
            ratio(1, 10),
            ratio(1, 10),
        ];
        assert!(matches!(
            proper_subset_partial_fill_min(&legs),
            Verdict::Established { checked } if eq_q(&checked, &neg_ratio(6, 10))
        ));

        assert!(matches!(
            check_treasury_transfer(
                1,
                2,
                &Q::from_u64(100),
                &Q::zero(),
                &Q::from_u64(150),
                &Q::from_u64(100),
                &Q::from_u64(10),
                &Q::zero()
            ),
            Verdict::Rejected {
                reason: RejectReason::MigrationUnavailable
            }
        ));

        assert!(matches!(
            check_voi_claim(
                &Q::zero(),
                &ratio(5, 10),
                &ratio(6, 10),
                &ratio(1, 10),
                &Q::from_u64(10)
            ),
            Verdict::Rejected {
                reason: RejectReason::VoiExceedsGap
            }
        ));
    }
}
