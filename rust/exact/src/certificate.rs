//! LCF exact-rational certificate verifier (`#![no_std]`, zero external dependencies).
//!
//! Every untrusted economic, payoff, funding, collateral, margin, treasury, Value-of-Information,
//! credal, GROW, and LP claim enters the kernel here and is verified in exact rational arithmetic
//! (`exact::num::Q`), returning one of three positive, exhaustive, non-colliding MECE verdicts:
//! - [`Verdict::Established`]: every invariant holds over all admissible worlds, paths, and pools;
//! - [`Verdict::Refuted`]: an explicit typed counterexample `(kind, loc, violation)` identifying
//!   the exact failing world, trajectory/step pair, basis/piece pair, tail ray, pool, or LP row/col;
//! - [`Verdict::Rejected`]: malformed structure, dimension mismatch, or violated precondition.

use alloc::vec::Vec;

use crate::fees::{worst_fill_fee, FeeSchedule};
use crate::num::{Cmp, Part, PosQ, Sign, Q};
use crate::opt::Opt;

/// Non-colliding structured counterexample location (eliminates flattened 1D index collisions).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WitnessLoc {
    Index { index: usize },
    Pair { primary: usize, secondary: usize },
    Pool { pool_id: u64 },
}

/// Positive MECE non-colliding classification of an admissible counterexample witness.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WitnessKind {
    WorldPayoff,
    RightTailRay,
    LeftTailRay,
    PayoutCap,
    PayoutFloor,
    BudgetExceeded,
    GridQty,
    GridPrice,
    FeeUnderstated,
    PathStep,
    PartialFillExposure,
    PoolShortfall,
    DownsideUncoupled,
    HardSolvencyWorld,
    ConditioningSupport,
    AnchorPayoff,
    AnchorDownside,
    GrowMartingale,
    GrowNegativeWealth,
    LpPrimalNegative,
    LpPrimalEquality,
    LpDualInfeasible,
    LpDualityGap,
    LpFarkasDual,
    LpFarkasObjective,
    LpUnboundedPointNegative,
    LpUnboundedPointEquality,
    LpUnboundedRayNegative,
    LpUnboundedRayEquality,
    LpUnboundedObjective,
}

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
    UpperBoundMismatch,
    WeakDualityViolated,
    KnotsNotOrdered,
    InvalidBasis,
    ConditioningUncovered,
    ConditioningCausalLeak,
    InvalidProbabilityLaw,
    OutwardPinskerViolated,
    PayoffRangeViolated,
    DownsideRangeViolated,
    TransportedBoundMismatch,
    ExpectedFloorBelowTarget,
    DownsideExceedsBudget,
    PayoffWorldMismatch,
    InvalidGrowAlpha,
    GrowWealthMismatch,
    DuplicatePool,
    DuplicateAsset,
    InvalidHaircut,
    InvalidFxBounds,
    PoolMissing,
    CancelIncreasesExposure,
    InvalidClearingRule,
    SameTransferPool,
    NonPositiveTransfer,
    MigrationUnavailable,
    EquityFloorViolated,
    InvalidEscrowTransition,
    ConservationViolated,
    VoiExceedsGap,
    VoiNotExceedingCost,
    InvalidFeeSchedule,
}

/// Exact kernel verdict for any submitted economic claim.
#[derive(Clone, PartialEq, Eq)]
pub enum Verdict<T> {
    /// Claim established in exact rational arithmetic.
    Established { checked: T },
    /// Claim refuted by an explicit typed non-colliding counterexample and positive violation.
    Refuted {
        kind: WitnessKind,
        loc: WitnessLoc,
        violation: Q,
    },
    /// Claim malformed or fails a structural precondition.
    Rejected { reason: RejectReason },
}

/// Internal structural check helper.
enum Check<T> {
    Ok { value: T },
    Err { reason: RejectReason },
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

fn on_whole(part: Part) -> bool {
    match part {
        Part::Whole => true,
        Part::UnderHalf | Part::Half | Part::OverHalf => false,
    }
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

fn zero_flags(n: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < n {
        out.push(0u8);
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

fn flag_if_positive(flag: u8, qty: &Q) -> u8 {
    if qty.is_positive() {
        1u8
    } else {
        flag
    }
}

fn min_opt_q(cur: Opt<Q>, next: Q) -> Opt<Q> {
    match cur {
        Opt::None => Opt::Some { value: next },
        Opt::Some { value } => Opt::Some {
            value: value.min(&next),
        },
    }
}

fn unwrap_opt_q_or_zero(v: Opt<Q>) -> Q {
    match v {
        Opt::Some { value } => value,
        Opt::None => Q::zero(),
    }
}

fn idx_loc(index: usize) -> WitnessLoc {
    WitnessLoc::Index { index }
}

fn pair_loc(primary: usize, secondary: usize) -> WitnessLoc {
    WitnessLoc::Pair { primary, secondary }
}

fn pool_loc(pool_id: u64) -> WitnessLoc {
    WitnessLoc::Pool { pool_id }
}

// =================================================================================================
// 1. Tier-1 Primal-Dual `[L, U]` Bracket, Declarative Fee & Post-Grid Verifiers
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

/// Finite-depth L2 book for one instrument with optional non-convex per-order flat ticket fee.
#[derive(Clone, PartialEq, Eq)]
pub struct CertInstrumentBook {
    pub asks: Vec<CertBookLevel>,
    pub bids: Vec<CertBookLevel>,
    pub flat_ticket_fee: Q,
}

fn buy_unit_risk(level: &CertBookLevel, floor: &Q) -> Q {
    let raw = level.effective_buy_cost().sub(floor);
    Q::zero().max(&raw)
}

fn sell_unit_risk(level: &CertBookLevel, cap: &Q) -> Q {
    let raw = cap.sub(&level.effective_sell_receipt());
    Q::zero().max(&raw)
}

fn sum_ask_conjugate(asks: &[CertBookLevel], p: &Q, lambda: &Q, floor: &Q) -> Q {
    let mut acc = Q::zero();
    let mut i: usize = 0;
    while i < asks.len() {
        let cost = asks[i].effective_buy_cost();
        let unit_risk = buy_unit_risk(&asks[i], floor);
        let margin = p.sub(&cost).sub(&lambda.mul(&unit_risk));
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
        let unit_risk = sell_unit_risk(&bids[j], cap);
        let margin = receipt.sub(p).sub(&lambda.mul(&unit_risk));
        if margin.is_positive() {
            acc = acc.add(&bids[j].qty.mul(&margin));
        }
        j += 1;
    }
    acc
}

impl CertInstrumentBook {
    /// Exact convex conjugate `C_B^*(p; lambda, floor, cap)` coupling per-order `flat_ticket_fee`
    /// independently for the buy side and sell side (matching separate buy/sell orders so a wash
    /// fill pays `2 * flat_ticket_fee`):
    /// `max(0, asks - (1 + lambda) * flat_ticket_fee) + max(0, bids - (1 + lambda) * flat_ticket_fee)`.
    pub fn conjugate_at_bounds(&self, p: &Q, lambda: &Q, floor: &Q, cap: &Q) -> Q {
        let asks_acc = sum_ask_conjugate(&self.asks, p, lambda, floor);
        let bids_acc = sum_bid_conjugate(&self.bids, p, lambda, cap);
        let ticket_weight = Q::one().add(lambda).mul(&self.flat_ticket_fee);
        let buy_part = Q::zero().max(&asks_acc.sub(&ticket_weight));
        let sell_part = Q::zero().max(&bids_acc.sub(&ticket_weight));
        buy_part.add(&sell_part)
    }

    /// Convenience conjugate when `payout_floor == 0` (binaries and non-negative options).
    pub fn conjugate_at(&self, p: &Q, lambda: &Q, cap: &Q) -> Q {
        self.conjugate_at_bounds(p, lambda, &Q::zero(), cap)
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

/// Worst-case loss budget across all worlds where instrument `k` pays in
/// `[payout_floors[k], payout_caps[k]]` (admitting negative payoffs for futures/perps/swaps).
#[derive(Clone, PartialEq, Eq)]
pub struct CertBudget {
    pub loss: Q,
    pub payout_floors: Vec<Q>,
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
    touched_buy: Vec<u8>,
    touched_sell: Vec<u8>,
    cost_before_tickets: Q,
}

fn accumulate_fills(books: &[CertInstrumentBook], fills: &[CertFill]) -> Check<FillTotals> {
    let n = books.len();
    let mut net_weights = zero_vec(n);
    let mut touched_buy = zero_flags(n);
    let mut touched_sell = zero_flags(n);
    let mut cost_before_tickets = Q::zero();
    let mut used_ask = init_used_asks(books);
    let mut used_bid = init_used_bids(books);

    let mut fi: usize = 0;
    while fi < fills.len() {
        let f = &fills[fi];
        if f.instrument >= n {
            return Check::Err {
                reason: RejectReason::InvalidIndex,
            };
        }
        if f.qty.is_negative() {
            return Check::Err {
                reason: RejectReason::NegativeQuantity,
            };
        }
        if f.is_buy {
            if f.level_index >= books[f.instrument].asks.len() {
                return Check::Err {
                    reason: RejectReason::InvalidIndex,
                };
            }
            let next_used = used_ask[f.instrument][f.level_index].add(&f.qty);
            if gt_q(&next_used, &books[f.instrument].asks[f.level_index].qty) {
                return Check::Err {
                    reason: RejectReason::DepthExceeded,
                };
            }
            used_ask[f.instrument][f.level_index] = next_used;
            touched_buy[f.instrument] = flag_if_positive(touched_buy[f.instrument], &f.qty);
            net_weights[f.instrument] = net_weights[f.instrument].add(&f.qty);
            let unit_cost = books[f.instrument].asks[f.level_index].effective_buy_cost();
            cost_before_tickets = cost_before_tickets.add(&f.qty.mul(&unit_cost));
        } else {
            if f.level_index >= books[f.instrument].bids.len() {
                return Check::Err {
                    reason: RejectReason::InvalidIndex,
                };
            }
            let next_used = used_bid[f.instrument][f.level_index].add(&f.qty);
            if gt_q(&next_used, &books[f.instrument].bids[f.level_index].qty) {
                return Check::Err {
                    reason: RejectReason::DepthExceeded,
                };
            }
            used_bid[f.instrument][f.level_index] = next_used;
            touched_sell[f.instrument] = flag_if_positive(touched_sell[f.instrument], &f.qty);
            net_weights[f.instrument] = net_weights[f.instrument].sub(&f.qty);
            let unit_receipt = books[f.instrument].bids[f.level_index].effective_sell_receipt();
            cost_before_tickets = cost_before_tickets.sub(&f.qty.mul(&unit_receipt));
        }
        fi += 1;
    }

    Check::Ok {
        value: FillTotals {
            net_weights,
            touched_buy,
            touched_sell,
            cost_before_tickets,
        },
    }
}

fn sum_order_side_ticket_fees(
    books: &[CertInstrumentBook],
    touched_buy: &[u8],
    touched_sell: &[u8],
) -> Q {
    let mut fees = Q::zero();
    let mut k: usize = 0;
    while k < books.len() {
        if touched_buy[k] != 0u8 {
            fees = fees.add(&books[k].flat_ticket_fee);
        }
        if touched_sell[k] != 0u8 {
            fees = fees.add(&books[k].flat_ticket_fee);
        }
        k += 1;
    }
    fees
}

fn fill_unit_risk(
    book: &CertInstrumentBook,
    floor: &Q,
    cap: &Q,
    is_buy: bool,
    level_index: usize,
) -> Q {
    if is_buy {
        buy_unit_risk(&book.asks[level_index], floor)
    } else {
        sell_unit_risk(&book.bids[level_index], cap)
    }
}

/// Exact worst-case loss risk across all fills PLUS per-order-side `flat_ticket_fee` for every
/// active buy or sell side (`f.qty > 0`), admitting both non-negative and negative `payout_floors`.
pub fn budget_risk_of_bounds(
    books: &[CertInstrumentBook],
    payout_floors: &[Q],
    payout_caps: &[Q],
    fills: &[CertFill],
) -> Q {
    let mut risk = Q::zero();
    let mut touched_buy = zero_flags(books.len());
    let mut touched_sell = zero_flags(books.len());
    let mut i: usize = 0;
    while i < fills.len() {
        let f = &fills[i];
        if f.is_buy {
            touched_buy[f.instrument] = flag_if_positive(touched_buy[f.instrument], &f.qty);
        } else {
            touched_sell[f.instrument] = flag_if_positive(touched_sell[f.instrument], &f.qty);
        }
        let per = fill_unit_risk(
            &books[f.instrument],
            &payout_floors[f.instrument],
            &payout_caps[f.instrument],
            f.is_buy,
            f.level_index,
        );
        risk = risk.add(&f.qty.mul(&per));
        i += 1;
    }
    risk.add(&sum_order_side_ticket_fees(books, &touched_buy, &touched_sell))
}

/// Convenience budget risk when `payout_floors == [0, ..., 0]`.
pub fn budget_risk_of(books: &[CertInstrumentBook], payout_caps: &[Q], fills: &[CertFill]) -> Q {
    let floors = zero_vec(books.len());
    budget_risk_of_bounds(books, &floors, payout_caps, fills)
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
                kind: WitnessKind::WorldPayoff,
                loc: idx_loc(wi),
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
                kind: WitnessKind::RightTailRay,
                loc: idx_loc(ti),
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
) -> Check<Vec<Q>> {
    let mut prob_sum = Q::zero();
    let mut shadow = zero_vec(n);
    let mut si: usize = 0;
    while si < support.len() {
        let entry = &support[si];
        if entry.index >= world_payoffs.len() {
            return Check::Err {
                reason: RejectReason::InvalidIndex,
            };
        }
        if !entry.weight.is_positive() {
            return Check::Err {
                reason: RejectReason::NonPositiveWeight,
            };
        }
        if world_payoffs[entry.index].len() != n {
            return Check::Err {
                reason: RejectReason::DimensionMismatch,
            };
        }
        prob_sum = prob_sum.add(&entry.weight);
        add_scaled_row(&mut shadow, &entry.weight, &world_payoffs[entry.index]);
        si += 1;
    }
    if !eq_q(&prob_sum, &Q::one()) {
        return Check::Err {
            reason: RejectReason::DualWeightSumInvalid,
        };
    }
    Check::Ok { value: shadow }
}

fn add_dual_tail_shadow(
    mut shadow: Vec<Q>,
    tail_slope_constraints: &[Vec<Q>],
    tail_multipliers: &[CertDualEntry],
) -> Check<Vec<Q>> {
    let n = shadow.len();
    let mut eti: usize = 0;
    while eti < tail_multipliers.len() {
        let entry = &tail_multipliers[eti];
        if entry.index >= tail_slope_constraints.len() {
            return Check::Err {
                reason: RejectReason::InvalidIndex,
            };
        }
        if !entry.weight.is_positive() {
            return Check::Err {
                reason: RejectReason::NonPositiveWeight,
            };
        }
        if tail_slope_constraints[entry.index].len() != n {
            return Check::Err {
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
    Check::Ok { value: shadow }
}

fn check_budget_floor_le_cap(payout_floors: &[Q], payout_caps: &[Q]) -> Verdict<bool> {
    let mut k: usize = 0;
    while k < payout_caps.len() {
        if gt_q(&payout_floors[k], &payout_caps[k]) {
            return Verdict::Refuted {
                kind: WitnessKind::PayoutCap,
                loc: idx_loc(k),
                violation: payout_floors[k].sub(&payout_caps[k]),
            };
        }
        k += 1;
    }
    Verdict::Established { checked: true }
}

fn check_world_row_bounds(
    wi: usize,
    row: &[Q],
    payout_floors: &[Q],
    payout_caps: &[Q],
) -> Verdict<bool> {
    if row.len() != payout_caps.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut c: usize = 0;
    while c < payout_caps.len() {
        if lt_q(&row[c], &payout_floors[c]) {
            return Verdict::Refuted {
                kind: WitnessKind::PayoutFloor,
                loc: pair_loc(wi, c),
                violation: payout_floors[c].sub(&row[c]),
            };
        }
        if gt_q(&row[c], &payout_caps[c]) {
            return Verdict::Refuted {
                kind: WitnessKind::PayoutCap,
                loc: pair_loc(wi, c),
                violation: row[c].sub(&payout_caps[c]),
            };
        }
        c += 1;
    }
    Verdict::Established { checked: true }
}

fn check_worlds_within_bounds(
    world_payoffs: &[Vec<Q>],
    payout_floors: &[Q],
    payout_caps: &[Q],
) -> Verdict<bool> {
    let mut wi: usize = 0;
    while wi < world_payoffs.len() {
        let v = check_world_row_bounds(wi, &world_payoffs[wi], payout_floors, payout_caps);
        match v {
            Verdict::Established { .. } => {
                wi += 1;
            }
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
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        }
    }
    Verdict::Established { checked: true }
}

fn check_tail_ray_budget_row(
    ri: usize,
    ray: &[Q],
    touched_buy: &[u8],
    touched_sell: &[u8],
) -> Verdict<bool> {
    if ray.len() != touched_buy.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut c: usize = 0;
    while c < ray.len() {
        // An unbounded positive tail ray on column `c` implies unbounded standalone short liability!
        if ray[c].is_positive() && touched_sell[c] != 0u8 {
            return Verdict::Refuted {
                kind: WitnessKind::PayoutCap,
                loc: pair_loc(ri, c),
                violation: ray[c].clone(),
            };
        }
        // An unbounded negative tail ray on column `c` implies unbounded standalone long liability!
        if ray[c].is_negative() && touched_buy[c] != 0u8 {
            return Verdict::Refuted {
                kind: WitnessKind::PayoutFloor,
                loc: pair_loc(ri, c),
                violation: ray[c].neg(),
            };
        }
        c += 1;
    }
    Verdict::Established { checked: true }
}

fn check_tail_rays_against_budget(
    tail_slope_constraints: &[Vec<Q>],
    touched_buy: &[u8],
    touched_sell: &[u8],
) -> Verdict<bool> {
    let mut ri: usize = 0;
    while ri < tail_slope_constraints.len() {
        let v = check_tail_ray_budget_row(
            ri,
            &tail_slope_constraints[ri],
            touched_buy,
            touched_sell,
        );
        match v {
            Verdict::Established { .. } => {
                ri += 1;
            }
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
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        }
    }
    Verdict::Established { checked: true }
}

#[allow(clippy::too_many_arguments)]
fn validate_budget_bounds_and_risk(
    books: &[CertInstrumentBook],
    world_payoffs: &[Vec<Q>],
    tail_slope_constraints: &[Vec<Q>],
    fills: &[CertFill],
    touched_buy: &[u8],
    touched_sell: &[u8],
    b: &CertBudget,
    lambda: &Q,
) -> Verdict<Q> {
    let n = books.len();
    if b.payout_floors.len() != n || b.payout_caps.len() != n {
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
    match check_budget_floor_le_cap(&b.payout_floors, &b.payout_caps) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    match check_worlds_within_bounds(world_payoffs, &b.payout_floors, &b.payout_caps) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    match check_tail_rays_against_budget(tail_slope_constraints, touched_buy, touched_sell) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    let risk = budget_risk_of_bounds(books, &b.payout_floors, &b.payout_caps, fills);
    if gt_q(&risk, &b.loss) {
        return Verdict::Refuted {
            kind: WitnessKind::BudgetExceeded,
            loc: idx_loc(0),
            violation: risk.sub(&b.loss),
        };
    }
    Verdict::Established {
        checked: lambda.mul(&b.loss),
    }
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
        let floor = match budget {
            Opt::Some { value: b } => b.payout_floors[bk].clone(),
            Opt::None => Q::zero(),
        };
        let cap = match budget {
            Opt::Some { value: b } => b.payout_caps[bk].clone(),
            Opt::None => Q::zero(),
        };
        let c_star = books[bk].conjugate_at_bounds(&shadow_prices[bk], lambda, &floor, &cap);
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
        Check::Ok { value } => value,
        Check::Err { reason } => return Verdict::Rejected { reason },
    };

    if !eq_q_slice(&totals.net_weights, &bracket.primal.weights) {
        return Verdict::Rejected {
            reason: RejectReason::WeightMismatch,
        };
    }
    let ticket_fees =
        sum_order_side_ticket_fees(books, &totals.touched_buy, &totals.touched_sell);
    let total_cost = totals.cost_before_tickets.add(&ticket_fees);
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }

    match check_tail_slopes(tail_slope_constraints, &bracket.primal.weights) {
        Verdict::Established { .. } => {}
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
        Check::Ok { value } => value,
        Check::Err { reason } => return Verdict::Rejected { reason },
    };
    let expected_shadow = match add_dual_tail_shadow(
        world_shadow,
        tail_slope_constraints,
        &bracket.dual.tail_multipliers,
    ) {
        Check::Ok { value } => value,
        Check::Err { reason } => return Verdict::Rejected { reason },
    };
    if !eq_q_slice(&expected_shadow, &bracket.dual.shadow_prices) {
        return Verdict::Rejected {
            reason: RejectReason::ShadowPriceMismatch,
        };
    }

    let lambda = &bracket.dual.budget_multiplier;
    let budget_term = match budget {
        Opt::Some { value: b } => match validate_budget_bounds_and_risk(
            books,
            world_payoffs,
            tail_slope_constraints,
            &bracket.primal.fills,
            &totals.touched_buy,
            &totals.touched_sell,
            b,
            lambda,
        ) {
            Verdict::Established { checked } => checked,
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
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        },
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

fn fill_level_price(books: &[CertInstrumentBook], f: &CertFill) -> Opt<Q> {
    if f.instrument >= books.len() {
        return Opt::None;
    }
    if f.is_buy {
        if f.level_index >= books[f.instrument].asks.len() {
            Opt::None
        } else {
            Opt::Some {
                value: books[f.instrument].asks[f.level_index].price.clone(),
            }
        }
    } else if f.level_index >= books[f.instrument].bids.len() {
        Opt::None
    } else {
        Opt::Some {
            value: books[f.instrument].bids[f.level_index].price.clone(),
        }
    }
}

fn fill_level_fee_per_ct(books: &[CertInstrumentBook], f: &CertFill) -> Opt<Q> {
    if f.instrument >= books.len() {
        return Opt::None;
    }
    if f.is_buy {
        if f.level_index >= books[f.instrument].asks.len() {
            Opt::None
        } else {
            Opt::Some {
                value: books[f.instrument].asks[f.level_index]
                    .max_fee_per_ct
                    .clone(),
            }
        }
    } else if f.level_index >= books[f.instrument].bids.len() {
        Opt::None
    } else {
        Opt::Some {
            value: books[f.instrument].bids[f.level_index]
                .max_fee_per_ct
                .clone(),
        }
    }
}

fn check_one_fill_grid(
    books: &[CertInstrumentBook],
    f: &CertFill,
    fi: usize,
    least_fills: &[PosQ],
    price_ticks: &[PosQ],
) -> Verdict<bool> {
    if f.instrument >= books.len() {
        return Verdict::Rejected {
            reason: RejectReason::InvalidIndex,
        };
    }
    if f.qty.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let qty_ratio = f.qty.over(Sign::Pos, &least_fills[f.instrument]);
    let qty_fl = qty_ratio.floored();
    if !on_whole(qty_fl.part) {
        let rem = qty_ratio
            .sub(&qty_fl.floor.to_q())
            .mul(&least_fills[f.instrument].to_q());
        return Verdict::Refuted {
            kind: WitnessKind::GridQty,
            loc: idx_loc(fi),
            violation: rem,
        };
    }
    let px = match fill_level_price(books, f) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidIndex,
            };
        }
    };
    let px_ratio = px.over(Sign::Pos, &price_ticks[f.instrument]);
    let px_fl = px_ratio.floored();
    if !on_whole(px_fl.part) {
        let rem = px_ratio
            .sub(&px_fl.floor.to_q())
            .mul(&price_ticks[f.instrument].to_q());
        return Verdict::Refuted {
            kind: WitnessKind::GridPrice,
            loc: idx_loc(fi),
            violation: rem,
        };
    }
    Verdict::Established { checked: true }
}

fn check_fills_grid_loop(
    books: &[CertInstrumentBook],
    fills: &[CertFill],
    least_fills: &[PosQ],
    price_ticks: &[PosQ],
) -> Verdict<bool> {
    let mut fi: usize = 0;
    while fi < fills.len() {
        let v = check_one_fill_grid(books, &fills[fi], fi, least_fills, price_ticks);
        match v {
            Verdict::Established { .. } => {
                fi += 1;
            }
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
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        }
    }
    Verdict::Established { checked: true }
}

/// Exact post-grid executable plan verification inside `#![no_std]` `exact`:
/// checks that every fill quantity is an exact non-negative whole multiple of `least_fills[i]`
/// and every fill price stands exactly on `price_ticks[i]`.
pub fn check_executable_grid(
    books: &[CertInstrumentBook],
    fills: &[CertFill],
    least_fills: &[PosQ],
    price_ticks: &[PosQ],
) -> Verdict<bool> {
    let n = books.len();
    if least_fills.len() != n || price_ticks.len() != n {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    check_fills_grid_loop(books, fills, least_fills, price_ticks)
}

fn check_one_fill_fee(
    books: &[CertInstrumentBook],
    f: &CertFill,
    fi: usize,
    full_payouts: &[Q],
    schedules: &[Vec<FeeSchedule>],
) -> Verdict<bool> {
    if f.instrument >= books.len() {
        return Verdict::Rejected {
            reason: RejectReason::InvalidIndex,
        };
    }
    if f.qty.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    if !f.qty.is_positive() {
        return Verdict::Established { checked: true };
    }
    let px = match fill_level_price(books, f) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidIndex,
            };
        }
    };
    let per_ct = match fill_level_fee_per_ct(books, f) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidIndex,
            };
        }
    };
    let req = match worst_fill_fee(
        &schedules[f.instrument],
        &f.qty,
        &px,
        &full_payouts[f.instrument],
    ) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidFeeSchedule,
            };
        }
    };
    let booked = f
        .qty
        .mul(&per_ct)
        .add(&books[f.instrument].flat_ticket_fee);
    if lt_q(&booked, &req) {
        return Verdict::Refuted {
            kind: WitnessKind::FeeUnderstated,
            loc: idx_loc(fi),
            violation: req.sub(&booked),
        };
    }
    Verdict::Established { checked: true }
}

fn check_fills_fee_loop(
    books: &[CertInstrumentBook],
    fills: &[CertFill],
    full_payouts: &[Q],
    schedules: &[Vec<FeeSchedule>],
) -> Verdict<bool> {
    let mut fi: usize = 0;
    while fi < fills.len() {
        let v = check_one_fill_fee(books, &fills[fi], fi, full_payouts, schedules);
        match v {
            Verdict::Established { .. } => {
                fi += 1;
            }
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
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        }
    }
    Verdict::Established { checked: true }
}

/// Independently verify every fill's booked fee (`qty * max_fee_per_ct + flat_ticket_fee`)
/// directly against declarative `#![no_std]` `FeeSchedule`s (`exact::fees::worst_fill_fee`).
pub fn check_fills_against_fee_schedules(
    books: &[CertInstrumentBook],
    fills: &[CertFill],
    full_payouts: &[Q],
    schedules: &[Vec<FeeSchedule>],
) -> Verdict<bool> {
    let n = books.len();
    if full_payouts.len() != n || schedules.len() != n {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    check_fills_fee_loop(books, fills, full_payouts, schedules)
}

// =================================================================================================
// 2. Universal Piecewise-Affine, Barrier & Multi-Basis Payoff Infimum Verifier (`Q_{>=0}` & `Q`)
// =================================================================================================

/// Admissible underlying domain of a contract payoff.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UnderlyingDomain {
    /// Non-negative underlying domain `S in Q_{>= 0}` (`start_knot[0] == 0`).
    NonNegative,
    /// Full rational line `S in Q` (negative CPI, GDP, temperatures, spreads, etc.).
    FullLine,
}

/// One affine piece over `[start_knot, next_knot)` with independent point value at `start_knot`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertAffinePiece {
    pub start_knot: Q,
    pub at_knot: Q,
    pub right_limit: Q,
    pub slope: Q,
}

/// One governing rule basis completion (nominal, fallback, review/discretion, void, barrier,
/// or joint discrete multi-underlying worlds).
#[derive(Clone, PartialEq, Eq)]
pub enum CertPayoffBasis {
    /// Set-valued / graded completion band `[low, high]` (exchange review, discretion, void).
    Interval { low: Q, high: Q },
    /// Formula-driven piecewise-affine payoff over `domain`.
    Piecewise {
        domain: UnderlyingDomain,
        left_tail_slope: Opt<Q>,
        left_limit_at_first_knot: Opt<Q>,
        pieces: Vec<CertAffinePiece>,
    },
    /// Barrier / path-dependent payoff: on the non-triggered region `[active_lo, active_hi]`
    /// pays `pieces`, and whenever the barrier triggers pays `triggered_payoff`.
    BarrierPiecewise {
        active_lo: Opt<Q>,
        active_hi: Opt<Q>,
        triggered_payoff: Q,
        domain: UnderlyingDomain,
        left_tail_slope: Opt<Q>,
        left_limit_at_first_knot: Opt<Q>,
        pieces: Vec<CertAffinePiece>,
    },
    /// Multi-underlying discrete scenario payoff set (`min_w payoffs[w]`).
    DiscreteWorlds { payoffs: Vec<Q> },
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

/// Verify piece ordering and compute the exact global infimum over ALL `S in Q_{>= 0}`.
pub fn check_piecewise_infimum(pieces: &[CertAffinePiece]) -> Verdict<Q> {
    check_piecewise_infimum_on_domain(UnderlyingDomain::NonNegative, &Opt::None, &Opt::None, pieces)
}

/// Verify piece ordering and compute the exact global infimum over the contract's full admissible
/// underlying domain (`Q_{>= 0}` OR all of `Q` including negative trajectories `S -> -infty`).
pub fn check_piecewise_infimum_on_domain(
    domain: UnderlyingDomain,
    left_tail_slope: &Opt<Q>,
    left_limit_at_first_knot: &Opt<Q>,
    pieces: &[CertAffinePiece],
) -> Verdict<Q> {
    if pieces.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    if !knots_strictly_increasing(pieces) {
        return Verdict::Rejected {
            reason: RejectReason::KnotsNotOrdered,
        };
    }
    let mut best = min_over_knots(pieces);
    match domain {
        UnderlyingDomain::NonNegative => {
            if !pieces[0].start_knot.is_zero() {
                return Verdict::Rejected {
                    reason: RejectReason::KnotsNotOrdered,
                };
            }
        }
        UnderlyingDomain::FullLine => {
            let ls = match left_tail_slope {
                Opt::Some { value } => value,
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::InvalidBasis,
                    };
                }
            };
            let ll0 = match left_limit_at_first_knot {
                Opt::Some { value } => value,
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::InvalidBasis,
                    };
                }
            };
            if ls.is_positive() {
                return Verdict::Refuted {
                    kind: WitnessKind::LeftTailRay,
                    loc: idx_loc(0),
                    violation: ls.clone(),
                };
            }
            best = best.min(ll0);
        }
    }
    let last_idx = pieces.len() - 1;
    if pieces[last_idx].slope.is_negative() {
        return Verdict::Refuted {
            kind: WitnessKind::RightTailRay,
            loc: idx_loc(last_idx),
            violation: pieces[last_idx].slope.neg(),
        };
    }
    Verdict::Established { checked: best }
}

fn pick_usize(cond: bool, if_true: usize, if_false: usize) -> usize {
    if cond {
        if_true
    } else {
        if_false
    }
}

fn choose_piece_index(pieces: &[CertAffinePiece], s: &Q) -> usize {
    let mut idx: usize = 0;
    let mut k: usize = 1;
    while k < pieces.len() {
        idx = pick_usize(le_q(&pieces[k].start_knot, s), k, idx);
        k += 1;
    }
    idx
}

fn eval_piecewise_at(
    pieces: &[CertAffinePiece],
    left_tail_slope: &Opt<Q>,
    left_limit_at_first_knot: &Opt<Q>,
    s: &Q,
) -> Opt<Q> {
    if lt_q(s, &pieces[0].start_knot) {
        match (left_tail_slope, left_limit_at_first_knot) {
            (Opt::Some { value: ls }, Opt::Some { value: ll0 }) => {
                let dx = s.sub(&pieces[0].start_knot);
                Opt::Some {
                    value: ll0.add(&ls.mul(&dx)),
                }
            }
            _ => Opt::None,
        }
    } else {
        let idx = choose_piece_index(pieces, s);
        let p = &pieces[idx];
        if eq_q(s, &p.start_knot) {
            Opt::Some {
                value: p.at_knot.clone(),
            }
        } else {
            let dx = s.sub(&p.start_knot);
            Opt::Some {
                value: p.right_limit.add(&p.slope.mul(&dx)),
            }
        }
    }
}

fn opt_le_left(lo: &Opt<Q>, x: &Q) -> bool {
    match lo {
        Opt::Some { value } => le_q(value, x),
        Opt::None => true,
    }
}

fn opt_le_right(x: &Q, hi: &Opt<Q>) -> bool {
    match hi {
        Opt::Some { value } => le_q(x, value),
        Opt::None => true,
    }
}

fn opt_lt_right(x: &Q, hi: &Opt<Q>) -> bool {
    match hi {
        Opt::Some { value } => lt_q(x, value),
        Opt::None => true,
    }
}

fn opt_gt_left(x: &Q, lo: &Opt<Q>) -> bool {
    match lo {
        Opt::Some { value } => gt_q(x, value),
        Opt::None => true,
    }
}

fn maybe_min_opt(cur: Opt<Q>, take: bool, val: &Q) -> Opt<Q> {
    if take {
        min_opt_q(cur, val.clone())
    } else {
        cur
    }
}

fn knot_band_contribution(
    cur: Opt<Q>,
    pieces: &[CertAffinePiece],
    k: usize,
    lo: &Opt<Q>,
    hi: &Opt<Q>,
) -> Opt<Q> {
    let sk = &pieces[k].start_knot;
    if !opt_le_left(lo, sk) || !opt_le_right(sk, hi) {
        return cur;
    }
    let b1 = min_opt_q(cur, pieces[k].at_knot.clone());
    let b2 = maybe_min_opt(b1, opt_lt_right(sk, hi), &pieces[k].right_limit);
    if k > 0 && opt_gt_left(sk, lo) {
        let prev = &pieces[k - 1];
        let dx = sk.sub(&prev.start_knot);
        let left_lim = prev.right_limit.add(&prev.slope.mul(&dx));
        min_opt_q(b2, left_lim)
    } else {
        b2
    }
}

fn min_interior_knots_in_band(pieces: &[CertAffinePiece], lo: &Opt<Q>, hi: &Opt<Q>) -> Opt<Q> {
    let mut best: Opt<Q> = Opt::None;
    let mut k: usize = 0;
    while k < pieces.len() {
        best = knot_band_contribution(best, pieces, k, lo, hi);
        k += 1;
    }
    best
}

fn min_q_with_opt(base: Q, maybe: Opt<Q>) -> Q {
    match maybe {
        Opt::Some { value } => base.min(&value),
        Opt::None => base,
    }
}

fn check_barrier_lo_bound(
    best0: Q,
    active_lo: &Opt<Q>,
    domain: UnderlyingDomain,
    left_tail_slope: &Opt<Q>,
    left_limit_at_first_knot: &Opt<Q>,
    pieces: &[CertAffinePiece],
) -> Verdict<Q> {
    match active_lo {
        Opt::Some { value: lo } => {
            if matches!(domain, UnderlyingDomain::NonNegative) && lo.is_negative() {
                return Verdict::Rejected {
                    reason: RejectReason::InvalidBasis,
                };
            }
            match eval_piecewise_at(pieces, left_tail_slope, left_limit_at_first_knot, lo) {
                Opt::Some { value: v } => Verdict::Established {
                    checked: best0.min(&v),
                },
                Opt::None => Verdict::Rejected {
                    reason: RejectReason::InvalidBasis,
                },
            }
        }
        Opt::None => match domain {
            UnderlyingDomain::NonNegative => Verdict::Established { checked: best0 },
            UnderlyingDomain::FullLine => match (left_tail_slope, left_limit_at_first_knot) {
                (Opt::Some { value: ls }, Opt::Some { value: ll0 }) => {
                    if ls.is_positive() {
                        Verdict::Refuted {
                            kind: WitnessKind::LeftTailRay,
                            loc: idx_loc(0),
                            violation: ls.clone(),
                        }
                    } else {
                        Verdict::Established {
                            checked: best0.min(ll0),
                        }
                    }
                }
                _ => Verdict::Rejected {
                    reason: RejectReason::InvalidBasis,
                },
            },
        },
    }
}

fn check_barrier_hi_bound(
    best1: Q,
    active_hi: &Opt<Q>,
    left_tail_slope: &Opt<Q>,
    left_limit_at_first_knot: &Opt<Q>,
    pieces: &[CertAffinePiece],
) -> Verdict<Q> {
    match active_hi {
        Opt::Some { value: hi } => {
            match eval_piecewise_at(pieces, left_tail_slope, left_limit_at_first_knot, hi) {
                Opt::Some { value: v } => Verdict::Established {
                    checked: best1.min(&v),
                },
                Opt::None => Verdict::Rejected {
                    reason: RejectReason::InvalidBasis,
                },
            }
        }
        Opt::None => {
            let last_idx = pieces.len() - 1;
            if pieces[last_idx].slope.is_negative() {
                Verdict::Refuted {
                    kind: WitnessKind::RightTailRay,
                    loc: idx_loc(last_idx),
                    violation: pieces[last_idx].slope.neg(),
                }
            } else {
                Verdict::Established { checked: best1 }
            }
        }
    }
}

fn check_barrier_piecewise_infimum(
    active_lo: &Opt<Q>,
    active_hi: &Opt<Q>,
    triggered_payoff: &Q,
    domain: UnderlyingDomain,
    left_tail_slope: &Opt<Q>,
    left_limit_at_first_knot: &Opt<Q>,
    pieces: &[CertAffinePiece],
) -> Verdict<Q> {
    if pieces.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    if !knots_strictly_increasing(pieces) {
        return Verdict::Rejected {
            reason: RejectReason::KnotsNotOrdered,
        };
    }
    if matches!(domain, UnderlyingDomain::NonNegative) && !pieces[0].start_knot.is_zero() {
        return Verdict::Rejected {
            reason: RejectReason::KnotsNotOrdered,
        };
    }
    if let (Opt::Some { value: lo }, Opt::Some { value: hi }) = (active_lo, active_hi) {
        if gt_q(lo, hi) {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            };
        }
    }
    let best0 = min_q_with_opt(
        triggered_payoff.clone(),
        min_interior_knots_in_band(pieces, active_lo, active_hi),
    );
    let best1 = match check_barrier_lo_bound(
        best0,
        active_lo,
        domain,
        left_tail_slope,
        left_limit_at_first_knot,
        pieces,
    ) {
        Verdict::Established { checked } => checked,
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    };
    check_barrier_hi_bound(
        best1,
        active_hi,
        left_tail_slope,
        left_limit_at_first_knot,
        pieces,
    )
}

fn check_discrete_worlds_infimum(payoffs: &[Q]) -> Verdict<Q> {
    if payoffs.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyWorldSet,
        };
    }
    let mut best = payoffs[0].clone();
    let mut i: usize = 1;
    while i < payoffs.len() {
        best = best.min(&payoffs[i]);
        i += 1;
    }
    Verdict::Established { checked: best }
}

fn unwrap_witness_index(loc: WitnessLoc) -> usize {
    match loc {
        WitnessLoc::Index { index } => index,
        WitnessLoc::Pair { secondary, .. } => secondary,
        WitnessLoc::Pool { .. } => 0,
    }
}

fn eval_single_basis(basis: &CertPayoffBasis) -> Verdict<Q> {
    match basis {
        CertPayoffBasis::Interval { low, high } => {
            if gt_q(low, high) {
                return Verdict::Rejected {
                    reason: RejectReason::InvalidBasis,
                };
            }
            Verdict::Established {
                checked: low.clone(),
            }
        }
        CertPayoffBasis::Piecewise {
            domain,
            left_tail_slope,
            left_limit_at_first_knot,
            pieces,
        } => check_piecewise_infimum_on_domain(
            *domain,
            left_tail_slope,
            left_limit_at_first_knot,
            pieces,
        ),
        CertPayoffBasis::BarrierPiecewise {
            active_lo,
            active_hi,
            triggered_payoff,
            domain,
            left_tail_slope,
            left_limit_at_first_knot,
            pieces,
        } => check_barrier_piecewise_infimum(
            active_lo,
            active_hi,
            triggered_payoff,
            *domain,
            left_tail_slope,
            left_limit_at_first_knot,
            pieces,
        ),
        CertPayoffBasis::DiscreteWorlds { payoffs } => check_discrete_worlds_infimum(payoffs),
    }
}

/// Verify and compute the exact global worst-case payoff infimum across ALL governing rule bases
/// (nominal, fallback, review/discretion, void, barrier, multi-underlying discrete).
/// Preserves BOTH `(basis_idx, piece_idx)` in `WitnessLoc::Pair` on refutation.
pub fn check_multi_basis_payoff_infimum(bases: &[CertPayoffBasis]) -> Verdict<Q> {
    if bases.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    let mut best: Opt<Q> = Opt::None;
    let mut bi: usize = 0;
    while bi < bases.len() {
        let basis_inf = match eval_single_basis(&bases[bi]) {
            Verdict::Established { checked } => checked,
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                return Verdict::Refuted {
                    kind,
                    loc: pair_loc(bi, unwrap_witness_index(loc)),
                    violation,
                };
            }
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        };
        best = min_opt_q(best, basis_inf);
        bi += 1;
    }
    Verdict::Established {
        checked: unwrap_opt_q_or_zero(best),
    }
}

/// Exact additive infimum across a multi-underlying combination whose components depend on
/// distinct underlying coordinates (`inf_{S_1, ..., S_k} sum_j f_j(S_j) = sum_j inf f_j`).
pub fn check_multi_underlying_additive_infimum(components: &[Vec<CertPayoffBasis>]) -> Verdict<Q> {
    if components.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    let mut total = Q::zero();
    let mut ci: usize = 0;
    while ci < components.len() {
        let comp_inf = match check_multi_basis_payoff_infimum(&components[ci]) {
            Verdict::Established { checked } => checked,
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                return Verdict::Refuted {
                    kind,
                    loc: pair_loc(ci, unwrap_witness_index(loc)),
                    violation,
                };
            }
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        };
        total = total.add(&comp_inf);
        ci += 1;
    }
    Verdict::Established { checked: total }
}

// =================================================================================================
// 3. Tier-2 Credal KR & GROW / E-Process Verifiers (`law_never_shrinks_admitted`)
// =================================================================================================

/// Verifiable conditioning-event support and prospective causality witness (zero raw unverified bools):
/// - `conditioning_event_worlds`: non-empty, duplicate-free indices in `0..num_worlds`;
/// - `conditioning_mass_floor`: strictly positive rational; kernel verifies
///   `sum_{w in A} anchor[a][w] >= conditioning_mass_floor > 0` for EVERY anchor law `a`;
/// - `model_training_cut <= issued_cut < determination_cut`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertConditioningWitness {
    pub conditioning_event_worlds: Vec<usize>,
    pub conditioning_mass_floor: Q,
    pub model_training_cut: u64,
    pub issued_cut: u64,
    pub determination_cut: Opt<u64>,
}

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
    pub conditioning: CertConditioningWitness,
}

/// Checked Tier-2 credal bounds established by [`check_tier2_credal`].
#[derive(Clone, PartialEq, Eq)]
pub struct CheckedCredal {
    pub transported_pay_floor: Q,
    pub transported_downside_ceil: Q,
    pub worst_world_downside: Q,
}

/// Checked GROW e-value and wealth update established by [`check_grow_step`].
#[derive(Clone, PartialEq, Eq)]
pub struct CheckedGrowStep {
    pub realized_evalue: Q,
    pub next_wealth: Q,
    pub max_null_expectation: Q,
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

fn has_usize_from(items: &[usize], start: usize, target: usize) -> bool {
    let mut j = start;
    while j < items.len() {
        if items[j] == target {
            return true;
        }
        j += 1;
    }
    false
}

fn validate_conditioning_event_indices(indices: &[usize], num_worlds: usize) -> Check<bool> {
    if indices.is_empty() {
        return Check::Err {
            reason: RejectReason::ConditioningUncovered,
        };
    }
    let mut i: usize = 0;
    while i < indices.len() {
        if indices[i] >= num_worlds {
            return Check::Err {
                reason: RejectReason::InvalidIndex,
            };
        }
        if has_usize_from(indices, i + 1, indices[i]) {
            return Check::Err {
                reason: RejectReason::ConditioningUncovered,
            };
        }
        i += 1;
    }
    Check::Ok { value: true }
}

fn check_conditioning_witness_static(w: &CertConditioningWitness, num_worlds: usize) -> Check<bool> {
    if !w.conditioning_mass_floor.is_positive() {
        return Check::Err {
            reason: RejectReason::ConditioningUncovered,
        };
    }
    if w.model_training_cut > w.issued_cut {
        return Check::Err {
            reason: RejectReason::ConditioningCausalLeak,
        };
    }
    if let Opt::Some { value: det_cut } = w.determination_cut {
        if w.issued_cut >= det_cut {
            return Check::Err {
                reason: RejectReason::ConditioningCausalLeak,
            };
        }
    }
    validate_conditioning_event_indices(&w.conditioning_event_worlds, num_worlds)
}

fn anchor_conditioning_mass(anchor: &[Q], event_worlds: &[usize]) -> Q {
    let mut mass = Q::zero();
    let mut i: usize = 0;
    while i < event_worlds.len() {
        mass = mass.add(&anchor[event_worlds[i]]);
        i += 1;
    }
    mass
}

fn check_credal_worlds(cert: &CertTier2Credal, hard_solvency_cap: &Q) -> Verdict<Q> {
    if gt_q(&cert.pay_lo, &cert.pay_hi) {
        return Verdict::Rejected {
            reason: RejectReason::PayoffRangeViolated,
        };
    }
    if cert.down_lo.is_negative() || gt_q(&cert.down_lo, &cert.down_hi) {
        return Verdict::Rejected {
            reason: RejectReason::DownsideRangeViolated,
        };
    }
    let n = cert.payoff_vec.len();
    let mut worst_down = Q::zero();
    let mut i: usize = 0;
    while i < n {
        if !le_q(&cert.pay_lo, &cert.payoff_vec[i]) || !le_q(&cert.payoff_vec[i], &cert.pay_hi) {
            return Verdict::Rejected {
                reason: RejectReason::PayoffRangeViolated,
            };
        }
        // Mandatory coupling: downside_vec[i] >= max(0, -payoff_vec[i]) -> Refuted with world idx!
        let required_down = Q::zero().max(&cert.payoff_vec[i].neg());
        if lt_q(&cert.downside_vec[i], &required_down) {
            return Verdict::Refuted {
                kind: WitnessKind::DownsideUncoupled,
                loc: idx_loc(i),
                violation: required_down.sub(&cert.downside_vec[i]),
            };
        }
        if !le_q(&cert.down_lo, &cert.downside_vec[i])
            || !le_q(&cert.downside_vec[i], &cert.down_hi)
        {
            return Verdict::Rejected {
                reason: RejectReason::DownsideRangeViolated,
            };
        }
        worst_down = worst_down.max(&cert.downside_vec[i]);
        if gt_q(&cert.downside_vec[i], hard_solvency_cap) {
            return Verdict::Refuted {
                kind: WitnessKind::HardSolvencyWorld,
                loc: idx_loc(i),
                violation: cert.downside_vec[i].sub(hard_solvency_cap),
            };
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
        let cond_mass =
            anchor_conditioning_mass(&cert.anchors[ai], &cert.conditioning.conditioning_event_worlds);
        if lt_q(&cond_mass, &cert.conditioning.conditioning_mass_floor) {
            return Verdict::Refuted {
                kind: WitnessKind::ConditioningSupport,
                loc: idx_loc(ai),
                violation: cert.conditioning.conditioning_mass_floor.sub(&cond_mass),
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
                kind: WitnessKind::AnchorPayoff,
                loc: idx_loc(ai),
                violation: cert.min_anchor_pay.sub(&ep),
            };
        }
        if gt_q(&ed, &cert.max_anchor_down) {
            return Verdict::Refuted {
                kind: WitnessKind::AnchorDownside,
                loc: idx_loc(ai),
                violation: ed.sub(&cert.max_anchor_down),
            };
        }
        ai += 1;
    }
    Verdict::Established { checked: true }
}

/// Verify a Tier-2 credal KR certificate with checked conditioning-event support, causal cuts,
/// outward Pinsker (`rho <= 2 * d^2`), exact `downside_vec >= max(0, -payoff_vec)` coupling,
/// and MANDATORY hard worst-case solvency over ALL admissible worlds (`hard_solvency_cap >= 0`).
pub fn check_tier2_credal(
    cert: &CertTier2Credal,
    min_expected: &Q,
    loss_budget: &Q,
    hard_solvency_cap: &Q,
) -> Verdict<CheckedCredal> {
    let n = cert.payoff_vec.len();
    if n == 0 || cert.downside_vec.len() != n {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    match check_conditioning_witness_static(&cert.conditioning, n) {
        Check::Ok { .. } => {}
        Check::Err { reason } => return Verdict::Rejected { reason },
    }
    if cert.anchors.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    if cert.kl_budget_rho.is_negative()
        || cert.outward_tv_radius_d.is_negative()
        || loss_budget.is_negative()
        || hard_solvency_cap.is_negative()
    {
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    };

    match check_credal_anchors(cert) {
        Verdict::Established { .. } => {}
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

fn check_payoff_vec_matches_worlds(
    world_payoffs: &[Vec<Q>],
    weights: &[Q],
    execution_cost: &Q,
    claimed_payoffs: &[Q],
) -> Check<bool> {
    if world_payoffs.is_empty() {
        return Check::Err {
            reason: RejectReason::EmptyWorldSet,
        };
    }
    if claimed_payoffs.len() != world_payoffs.len() {
        return Check::Err {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut wi: usize = 0;
    while wi < world_payoffs.len() {
        let dot = match dot_q(&world_payoffs[wi], weights) {
            Opt::Some { value } => value,
            Opt::None => {
                return Check::Err {
                    reason: RejectReason::DimensionMismatch,
                };
            }
        };
        let net = dot.sub(execution_cost);
        if !eq_q(&net, &claimed_payoffs[wi]) {
            return Check::Err {
                reason: RejectReason::PayoffWorldMismatch,
            };
        }
        wi += 1;
    }
    Check::Ok { value: true }
}

/// Full-`Gamma` Tier-2 credal verifier: independently derives every world's payoff directly from
/// `(world_payoffs, weights, execution_cost)` inside `#![no_std]` `exact` so no caller can ever
/// shrink or collapse admissible worlds `Gamma` before calling `check_tier2_credal`.
pub fn check_tier2_credal_on_worlds(
    world_payoffs: &[Vec<Q>],
    weights: &[Q],
    execution_cost: &Q,
    cert: &CertTier2Credal,
    min_expected: &Q,
    loss_budget: &Q,
    hard_solvency_cap: &Q,
) -> Verdict<CheckedCredal> {
    match check_payoff_vec_matches_worlds(world_payoffs, weights, execution_cost, &cert.payoff_vec)
    {
        Check::Ok { .. } => {}
        Check::Err { reason } => return Verdict::Rejected { reason },
    }
    check_tier2_credal(cert, min_expected, loss_budget, hard_solvency_cap)
}

fn check_evalues_nonneg(evalues: &[Q]) -> Verdict<bool> {
    let mut i: usize = 0;
    while i < evalues.len() {
        if evalues[i].is_negative() {
            return Verdict::Refuted {
                kind: WitnessKind::GrowNegativeWealth,
                loc: idx_loc(i),
                violation: evalues[i].neg(),
            };
        }
        i += 1;
    }
    Verdict::Established { checked: true }
}

fn check_grow_null_anchors(null_anchors: &[Vec<Q>], evalues: &[Q]) -> Verdict<Q> {
    let n = evalues.len();
    let mut max_exp = Q::zero();
    let mut ai: usize = 0;
    while ai < null_anchors.len() {
        if !check_probability_law(&null_anchors[ai], n) {
            return Verdict::Rejected {
                reason: RejectReason::InvalidProbabilityLaw,
            };
        }
        let exp = match dot_q(&null_anchors[ai], evalues) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                };
            }
        };
        if gt_q(&exp, &Q::one()) {
            return Verdict::Refuted {
                kind: WitnessKind::GrowMartingale,
                loc: idx_loc(ai),
                violation: exp.sub(&Q::one()),
            };
        }
        max_exp = max_exp.max(&exp);
        ai += 1;
    }
    Verdict::Established { checked: max_exp }
}

/// Anytime-valid GROW / Kelly / E-SR e-process step verifier inside `#![no_std]` `exact`:
/// verifies `0 <= floor_alpha <= 1`, `evalues[w] >= 0` (wealth non-negativity across all worlds),
/// supermartingale validity `E_{p_a}[evalues] <= 1` across every null anchor `p_a`, and exact
/// wealth recursion `next_wealth = prior_wealth * ((1 - alpha) * evalues[w*] + alpha)`.
pub fn check_grow_step(
    null_anchors: &[Vec<Q>],
    evalues: &[Q],
    floor_alpha: &Q,
    realized_world: usize,
    prior_wealth: &Q,
    claimed_next_wealth: &Q,
) -> Verdict<CheckedGrowStep> {
    if null_anchors.is_empty() || evalues.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    if realized_world >= evalues.len() {
        return Verdict::Rejected {
            reason: RejectReason::InvalidIndex,
        };
    }
    if floor_alpha.is_negative() || gt_q(floor_alpha, &Q::one()) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidGrowAlpha,
        };
    }
    if !prior_wealth.is_positive() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    match check_evalues_nonneg(evalues) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    let max_null_exp = match check_grow_null_anchors(null_anchors, evalues) {
        Verdict::Established { checked } => checked,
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    };
    let one_minus_a = Q::one().sub(floor_alpha);
    let floored_e = one_minus_a.mul(&evalues[realized_world]).add(floor_alpha);
    let expected_next = prior_wealth.mul(&floored_e);
    if !eq_q(&expected_next, claimed_next_wealth) {
        return Verdict::Rejected {
            reason: RejectReason::GrowWealthMismatch,
        };
    }
    Verdict::Established {
        checked: CheckedGrowStep {
            realized_evalue: floored_e,
            next_wealth: expected_next,
            max_null_expectation: max_null_exp,
        },
    }
}

// =================================================================================================
// 4. Path-Wise Intermediate Solvency Verifier (Bound to Positions & Mark Prices)
// =================================================================================================

/// One intermediate mark-to-market / funding / variation-margin state along an admissible path.
/// `mtm_pnl` is computed strictly inside `exact` from `positions` and `(entry_prices, mark_prices)`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertPathStep {
    pub mark_prices: Vec<Q>,
    pub cumulative_funding_and_carry: Q,
    pub variation_margin_call: Q,
    pub maintenance_margin_req: Q,
    pub liquidation_buffer: Q,
}

/// One admissible path trajectory through intermediate states prior to settlement.
#[derive(Clone, PartialEq, Eq)]
pub struct CertPathTrajectory {
    pub steps: Vec<CertPathStep>,
}

fn compute_step_mtm(positions: &[Q], entry_prices: &[Q], mark_prices: &[Q]) -> Check<Q> {
    if mark_prices.len() != positions.len() {
        return Check::Err {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut acc = Q::zero();
    let mut i: usize = 0;
    while i < positions.len() {
        let dp = mark_prices[i].sub(&entry_prices[i]);
        acc = acc.add(&positions[i].mul(&dp));
        i += 1;
    }
    Check::Ok { value: acc }
}

fn check_trajectory_solvency(
    initial_equity: &Q,
    positions: &[Q],
    entry_prices: &[Q],
    steps: &[CertPathStep],
    traj_idx: usize,
) -> Verdict<Q> {
    if steps.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    let mut min_headroom: Opt<Q> = Opt::None;
    let mut si: usize = 0;
    while si < steps.len() {
        let st = &steps[si];
        if st.variation_margin_call.is_negative()
            || st.maintenance_margin_req.is_negative()
            || st.liquidation_buffer.is_negative()
        {
            return Verdict::Rejected {
                reason: RejectReason::NegativeQuantity,
            };
        }
        let mtm_pnl = match compute_step_mtm(positions, entry_prices, &st.mark_prices) {
            Check::Ok { value } => value,
            Check::Err { reason } => return Verdict::Rejected { reason },
        };
        let step_equity = initial_equity
            .add(&mtm_pnl)
            .add(&st.cumulative_funding_and_carry)
            .sub(&st.variation_margin_call);
        let req_floor = st.maintenance_margin_req.add(&st.liquidation_buffer);
        if lt_q(&step_equity, &req_floor) {
            return Verdict::Refuted {
                kind: WitnessKind::PathStep,
                loc: pair_loc(traj_idx, si),
                violation: req_floor.sub(&step_equity),
            };
        }
        let headroom = step_equity.sub(&req_floor);
        min_headroom = min_opt_q(min_headroom, headroom);
        si += 1;
    }
    Verdict::Established {
        checked: unwrap_opt_q_or_zero(min_headroom),
    }
}

/// Verify path-wise solvency across EVERY reachable intermediate MTM, funding-rate,
/// variation-margin, and maintenance/liquidation state directly from `(positions, entry_prices,
/// mark_prices)`. Returns minimum headroom or `Refuted(PathStep, Pair { traj, step }, violation)`.
pub fn check_pathwise_solvency(
    initial_equity: &Q,
    positions: &[Q],
    entry_prices: &[Q],
    trajectories: &[CertPathTrajectory],
) -> Verdict<Q> {
    if trajectories.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyWorldSet,
        };
    }
    if positions.len() != entry_prices.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if initial_equity.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let mut min_headroom: Opt<Q> = Opt::None;
    let mut ti: usize = 0;
    while ti < trajectories.len() {
        let traj = &trajectories[ti];
        let traj_headroom =
            match check_trajectory_solvency(initial_equity, positions, entry_prices, &traj.steps, ti)
            {
                Verdict::Established { checked } => checked,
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
                Verdict::Rejected { reason } => return Verdict::Rejected { reason },
            };
        min_headroom = min_opt_q(min_headroom, traj_headroom);
        ti += 1;
    }
    Verdict::Established {
        checked: unwrap_opt_q_or_zero(min_headroom),
    }
}

// =================================================================================================
// 5. Bound Clearing Margin, O(|Gamma|*M) Fractional Partial-Fill Exposure, Multi-Pool, Cancel,
//    Treasury Tombstones & Funded VoI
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

/// Declarative clearinghouse portfolio-margin rule computed directly from positions, strikes, and
/// world payoff matrices inside `#![no_std]` `exact` (zero untrusted caller-computed liabilities).
#[derive(Clone, PartialEq, Eq)]
pub enum CertClearingRule {
    /// Mutually exclusive shorts: `max_i short_sizes[i]`.
    MutuallyExclusiveShorts { short_sizes: Vec<Q> },
    /// Directional threshold ladder: `max_j max(0, -sum_{i < j} signed_positions[i])`.
    DirectionalLadder { signed_positions: Vec<Q> },
    /// Originating-event collateral return: each event's exposure is computed inside `exact` from
    /// `(event_positions[e], event_world_payoffs[e])`; verifies `0 <= returned_by_event[e] <=
    /// event_exposure[e]` and `sum(returned_by_event) <= gross_required`.
    OriginatingEventReturn {
        event_positions: Vec<Vec<Q>>,
        event_world_payoffs: Vec<Vec<Vec<Q>>>,
        returned_by_event: Vec<Q>,
        gross_required: Q,
    },
    /// Atomic multi-leg `BAG` vertical/combination debit or credit:
    /// `max_spread_loss = |short_strike - long_strike| * qty` is derived strictly inside `exact`.
    AtomicBagVertical {
        is_debit: bool,
        long_strike: Q,
        short_strike: Q,
        qty: Q,
        debit_cost_or_credit_proceeds: Q,
        credit_offsets_margin: bool,
    },
    /// Universal declarative clearinghouse rule: worst-case scenario liability computed inside
    /// `exact` from actual `positions` and clearing-recognized `world_payoffs`:
    /// `M = max(0, max_w (-dot(positions, world_payoffs[w])))`.
    DeclaredWorstScenario {
        positions: Vec<Q>,
        world_payoffs: Vec<Vec<Q>>,
    },
}

fn worst_scenario_liability(positions: &[Q], world_payoffs: &[Vec<Q>]) -> Check<Q> {
    if world_payoffs.is_empty() {
        return Check::Err {
            reason: RejectReason::EmptyWorldSet,
        };
    }
    let mut worst = Q::zero();
    let mut wi: usize = 0;
    while wi < world_payoffs.len() {
        let pay = match dot_q(&world_payoffs[wi], positions) {
            Opt::Some { value } => value,
            Opt::None => {
                return Check::Err {
                    reason: RejectReason::DimensionMismatch,
                };
            }
        };
        let liab = pay.neg();
        worst = worst.max(&liab);
        wi += 1;
    }
    Check::Ok { value: worst }
}

fn sum_originating_returns(
    event_positions: &[Vec<Q>],
    event_world_payoffs: &[Vec<Vec<Q>>],
    returned_by_event: &[Q],
) -> Check<Q> {
    let mut total_returned = Q::zero();
    let mut i: usize = 0;
    while i < event_positions.len() {
        if returned_by_event[i].is_negative() {
            return Check::Err {
                reason: RejectReason::NegativeQuantity,
            };
        }
        let exp = match worst_scenario_liability(&event_positions[i], &event_world_payoffs[i]) {
            Check::Ok { value } => value,
            Check::Err { reason } => return Check::Err { reason },
        };
        if gt_q(&returned_by_event[i], &exp) {
            return Check::Err {
                reason: RejectReason::InvalidClearingRule,
            };
        }
        total_returned = total_returned.add(&returned_by_event[i]);
        i += 1;
    }
    Check::Ok {
        value: total_returned,
    }
}

fn check_originating_event_return(
    event_positions: &[Vec<Q>],
    event_world_payoffs: &[Vec<Vec<Q>>],
    returned_by_event: &[Q],
    gross_required: &Q,
) -> Verdict<Q> {
    if event_positions.len() != event_world_payoffs.len()
        || event_positions.len() != returned_by_event.len()
    {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if gross_required.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let total_returned =
        match sum_originating_returns(event_positions, event_world_payoffs, returned_by_event) {
            Check::Ok { value } => value,
            Check::Err { reason } => return Verdict::Rejected { reason },
        };
    if gt_q(&total_returned, gross_required) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidClearingRule,
        };
    }
    Verdict::Established {
        checked: gross_required.sub(&total_returned),
    }
}

/// Exact clearinghouse portfolio-margin requirement under any declarative `CertClearingRule`.
pub fn check_clearing_margin(rule: &CertClearingRule) -> Verdict<Q> {
    match rule {
        CertClearingRule::MutuallyExclusiveShorts { short_sizes } => {
            mutually_exclusive_margin(short_sizes)
        }
        CertClearingRule::DirectionalLadder { signed_positions } => Verdict::Established {
            checked: directional_ladder_margin(signed_positions),
        },
        CertClearingRule::OriginatingEventReturn {
            event_positions,
            event_world_payoffs,
            returned_by_event,
            gross_required,
        } => check_originating_event_return(
            event_positions,
            event_world_payoffs,
            returned_by_event,
            gross_required,
        ),
        CertClearingRule::AtomicBagVertical {
            is_debit,
            long_strike,
            short_strike,
            qty,
            debit_cost_or_credit_proceeds,
            credit_offsets_margin,
        } => {
            if debit_cost_or_credit_proceeds.is_negative() || qty.is_negative() {
                return Verdict::Rejected {
                    reason: RejectReason::NegativeQuantity,
                };
            }
            let max_spread_loss = short_strike.sub(long_strike).abs().mul(qty);
            if *is_debit {
                Verdict::Established {
                    checked: debit_cost_or_credit_proceeds.clone(),
                }
            } else if *credit_offsets_margin {
                Verdict::Established {
                    checked: Q::zero().max(&max_spread_loss.sub(debit_cost_or_credit_proceeds)),
                }
            } else {
                Verdict::Established {
                    checked: max_spread_loss,
                }
            }
        }
        CertClearingRule::DeclaredWorstScenario {
            positions,
            world_payoffs,
        } => match worst_scenario_liability(positions, world_payoffs) {
            Check::Ok { value } => Verdict::Established { checked: value },
            Check::Err { reason } => Verdict::Rejected { reason },
        },
    }
}

fn validate_nonneg_slice(xs: &[Q]) -> bool {
    let mut i: usize = 0;
    while i < xs.len() {
        if xs[i].is_negative() {
            return false;
        }
        i += 1;
    }
    true
}

struct WorstLeg {
    pnl: Q,
    leg: usize,
}

fn pick_worst_leg(cur: WorstLeg, cand_pnl: Q, cand_leg: usize) -> WorstLeg {
    if lt_q(&cand_pnl, &cur.pnl) {
        WorstLeg {
            pnl: cand_pnl,
            leg: cand_leg,
        }
    } else {
        cur
    }
}

struct WorstExposure {
    pnl: Q,
    world: usize,
    leg: usize,
}

fn pick_worst_exposure(
    cur: WorstExposure,
    cand_pnl: Q,
    cand_world: usize,
    cand_leg: usize,
) -> WorstExposure {
    if lt_q(&cand_pnl, &cur.pnl) {
        WorstExposure {
            pnl: cand_pnl,
            world: cand_world,
            leg: cand_leg,
        }
    } else {
        cur
    }
}

/// Exact `O(M)` worst fractional partial-fill net PnL in ONE world `world_row`:
/// `min_{theta in [0, 1]^M} sum_i (theta_i * (signed_qtys[i] * world_row[i] - leg_costs[i]) - I(theta_i > 0) * flat_fees[i])`
/// `= sum_i min(0, min(0, r_i) - flat_fees[i])`.
fn world_fractional_partial_fill_min(
    world_row: &[Q],
    signed_qtys: &[Q],
    leg_costs: &[Q],
    leg_flat_fees: &[Q],
) -> WorstLeg {
    let mut sum = Q::zero();
    let mut worst = WorstLeg {
        pnl: Q::zero(),
        leg: 0,
    };
    let mut i: usize = 0;
    while i < signed_qtys.len() {
        let r_i = signed_qtys[i].mul(&world_row[i]).sub(&leg_costs[i]);
        let neg_r = Q::zero().min(&r_i);
        let contrib = Q::zero().min(&neg_r.sub(&leg_flat_fees[i]));
        sum = sum.add(&contrib);
        worst = pick_worst_leg(worst, contrib, i);
        i += 1;
    }
    WorstLeg {
        pnl: sum,
        leg: worst.leg,
    }
}

fn scan_partial_fill_worlds(
    world_payoffs: &[Vec<Q>],
    signed_qtys: &[Q],
    leg_costs: &[Q],
    leg_flat_fees: &[Q],
) -> Check<WorstExposure> {
    let m = signed_qtys.len();
    let mut worst = WorstExposure {
        pnl: Q::zero(),
        world: 0,
        leg: 0,
    };
    let mut wi: usize = 0;
    while wi < world_payoffs.len() {
        if world_payoffs[wi].len() != m {
            return Check::Err {
                reason: RejectReason::DimensionMismatch,
            };
        }
        let w_res = world_fractional_partial_fill_min(
            &world_payoffs[wi],
            signed_qtys,
            leg_costs,
            leg_flat_fees,
        );
        worst = pick_worst_exposure(worst, w_res.pnl, wi, w_res.leg);
        wi += 1;
    }
    Check::Ok { value: worst }
}

/// Exact `O(|Gamma| * M)` global worst-case net PnL over ALL reachable fractional partial fills
/// `theta in [0, 1]^M` AND ALL admissible worlds `w in Gamma` (zero `2^M` enumeration, zero fixed
/// leg cutoff, exact multi-world payoff correlation + flat ticket fees).
pub fn check_partial_fill_exposure(
    world_payoffs: &[Vec<Q>],
    signed_qtys: &[Q],
    leg_costs: &[Q],
    leg_flat_fees: &[Q],
    max_loss_bound: &Opt<Q>,
) -> Verdict<Q> {
    let m = signed_qtys.len();
    if world_payoffs.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyWorldSet,
        };
    }
    if m == 0 || leg_costs.len() != m || leg_flat_fees.len() != m {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if !validate_nonneg_slice(leg_flat_fees) {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    if let Opt::Some { value: cap } = max_loss_bound {
        if cap.is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::NegativeQuantity,
            };
        }
    }
    let worst = match scan_partial_fill_worlds(world_payoffs, signed_qtys, leg_costs, leg_flat_fees)
    {
        Check::Ok { value } => value,
        Check::Err { reason } => return Verdict::Rejected { reason },
    };
    if let Opt::Some { value: cap } = max_loss_bound {
        let loss = Q::zero().max(&worst.pnl.neg());
        if gt_q(&loss, cap) {
            return Verdict::Refuted {
                kind: WitnessKind::PartialFillExposure,
                loc: pair_loc(worst.world, worst.leg),
                violation: loss.sub(cap),
            };
        }
    }
    Verdict::Established { checked: worst.pnl }
}

fn world_sequential_prefix_min(
    world_row: &[Q],
    signed_qtys: &[Q],
    leg_costs: &[Q],
    leg_flat_fees: &[Q],
) -> WorstLeg {
    let mut prefix = Q::zero();
    let mut worst = WorstLeg {
        pnl: Q::zero(),
        leg: 0,
    };
    let mut k: usize = 0;
    while k < signed_qtys.len() {
        let r_k = signed_qtys[k].mul(&world_row[k]).sub(&leg_costs[k]);
        let after_tiny = prefix.sub(&leg_flat_fees[k]);
        let after_full = prefix.add(&r_k).sub(&leg_flat_fees[k]);
        let step_min = prefix.min(&after_tiny).min(&after_full);
        worst = pick_worst_leg(worst, step_min, k);
        prefix = after_full;
        k += 1;
    }
    worst
}

fn scan_sequential_prefix_worlds(
    world_payoffs: &[Vec<Q>],
    signed_qtys: &[Q],
    leg_costs: &[Q],
    leg_flat_fees: &[Q],
) -> Check<WorstExposure> {
    let m = signed_qtys.len();
    let mut worst = WorstExposure {
        pnl: Q::zero(),
        world: 0,
        leg: 0,
    };
    let mut wi: usize = 0;
    while wi < world_payoffs.len() {
        if world_payoffs[wi].len() != m {
            return Check::Err {
                reason: RejectReason::DimensionMismatch,
            };
        }
        let w_res =
            world_sequential_prefix_min(&world_payoffs[wi], signed_qtys, leg_costs, leg_flat_fees);
        worst = pick_worst_exposure(worst, w_res.pnl, wi, w_res.leg);
        wi += 1;
    }
    Check::Ok { value: worst }
}

/// Exact `O(|Gamma| * M)` worst-case net PnL over all sequential execution prefixes
/// `(1, ..., 1, alpha, 0, ..., 0)` (`alpha in [0, 1]`) across all admissible worlds `Gamma`.
pub fn check_sequential_prefix_exposure(
    world_payoffs: &[Vec<Q>],
    signed_qtys: &[Q],
    leg_costs: &[Q],
    leg_flat_fees: &[Q],
    max_loss_bound: &Opt<Q>,
) -> Verdict<Q> {
    let m = signed_qtys.len();
    if world_payoffs.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyWorldSet,
        };
    }
    if m == 0 || leg_costs.len() != m || leg_flat_fees.len() != m {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if !validate_nonneg_slice(leg_flat_fees) {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    if let Opt::Some { value: cap } = max_loss_bound {
        if cap.is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::NegativeQuantity,
            };
        }
    }
    let worst =
        match scan_sequential_prefix_worlds(world_payoffs, signed_qtys, leg_costs, leg_flat_fees) {
            Check::Ok { value } => value,
            Check::Err { reason } => return Verdict::Rejected { reason },
        };
    if let Opt::Some { value: cap } = max_loss_bound {
        let loss = Q::zero().max(&worst.pnl.neg());
        if gt_q(&loss, cap) {
            return Verdict::Refuted {
                kind: WitnessKind::PartialFillExposure,
                loc: pair_loc(worst.world, worst.leg),
                violation: loss.sub(cap),
            };
        }
    }
    Verdict::Established { checked: worst.pnl }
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
        return Verdict::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: idx_loc(0),
            violation: phase2_cost.sub(&available),
        };
    }
    Verdict::Established {
        checked: available.sub(phase2_cost),
    }
}

/// Disjoint RFQ vs passive-exit inventory partition check (`q_rfq + q_exit <= owned`).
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

/// Authenticated segregated pool state keyed by integer `pool_id`.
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

/// One collateral asset held inside a multi-numeraire segregated pool with exact haircut and FX
/// conversion bounds (`0 <= haircut <= 1`, `0 < fx_lo <= fx_hi`).
#[derive(Clone, PartialEq, Eq)]
pub struct CertCollateralAsset {
    pub asset_id: u64,
    pub balance: Q,
    pub haircut: Q,
    pub fx_lo: Q,
    pub fx_hi: Q,
}

/// Multi-numeraire segregated pool whose conservative collateral value in base numeraire is
/// `sum_a (balance >= 0 ? balance * (1 - haircut) * fx_lo : balance * fx_hi)`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertMultiNumerairePool {
    pub pool_id: u64,
    pub assets: Vec<CertCollateralAsset>,
    pub existing_encumbrance: Q,
}

fn asset_contribution(a: &CertCollateralAsset) -> Q {
    if a.balance.is_negative() {
        a.balance.mul(&a.fx_hi)
    } else {
        let keep = Q::one().sub(&a.haircut);
        a.balance.mul(&keep).mul(&a.fx_lo)
    }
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
        if pools[i].existing_encumbrance.is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::NegativeQuantity,
            };
        }
        if gt_q(&pools[i].existing_encumbrance, &pools[i].cash) {
            return Verdict::Refuted {
                kind: WitnessKind::PoolShortfall,
                loc: pool_loc(pools[i].pool_id),
                violation: pools[i].existing_encumbrance.sub(&pools[i].cash),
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
) -> Check<Vec<Q>> {
    let mut added = zero_vec(pools.len());
    let mut ri: usize = 0;
    while ri < additional_reserves.len() {
        let entry = &additional_reserves[ri];
        if entry.amount.is_negative() {
            return Check::Err {
                reason: RejectReason::NegativeQuantity,
            };
        }
        let idx = match find_pool_index(pools, entry.pool_id) {
            Opt::Some { value } => value,
            Opt::None => {
                return Check::Err {
                    reason: RejectReason::PoolMissing,
                };
            }
        };
        added[idx] = added[idx].add(&entry.amount);
        ri += 1;
    }
    Check::Ok { value: added }
}

fn max_post_cancel_by_pool(
    pools: &[CertPoolBalance],
    post_cancel_floors: &[CertPoolEntry],
) -> Check<Vec<Q>> {
    let mut floors = zero_vec(pools.len());
    let mut ci: usize = 0;
    while ci < post_cancel_floors.len() {
        let entry = &post_cancel_floors[ci];
        if entry.amount.is_negative() {
            return Check::Err {
                reason: RejectReason::NegativeQuantity,
            };
        }
        let idx = match find_pool_index(pools, entry.pool_id) {
            Opt::Some { value } => value,
            Opt::None => {
                return Check::Err {
                    reason: RejectReason::PoolMissing,
                };
            }
        };
        floors[idx] = floors[idx].max(&entry.amount);
        ci += 1;
    }
    Check::Ok { value: floors }
}

fn check_coupled_pool_headroom(
    pools: &[CertPoolBalance],
    added: &[Q],
    floors: &[Q],
) -> Verdict<Q> {
    let mut total_headroom = Q::zero();
    let mut pi: usize = 0;
    while pi < pools.len() {
        let effective_base = pools[pi].existing_encumbrance.max(&floors[pi]);
        let needed = effective_base.add(&added[pi]);
        if gt_q(&needed, &pools[pi].cash) {
            return Verdict::Refuted {
                kind: WitnessKind::PoolShortfall,
                loc: pool_loc(pools[pi].pool_id),
                violation: needed.sub(&pools[pi].cash),
            };
        }
        total_headroom = total_headroom.add(&pools[pi].cash.sub(&needed));
        pi += 1;
    }
    Verdict::Established {
        checked: total_headroom,
    }
}

/// Segregated multi-pool funding verification (`Query.lean` §6):
/// returns `Refuted(PoolShortfall, Index { pool_id }, shortfall)` on any maintenance or headroom breach.
pub fn check_pool_funding(
    pools: &[CertPoolBalance],
    additional_reserves: &[CertPoolEntry],
    post_cancel_floors: &[CertPoolEntry],
) -> Verdict<Q> {
    match check_pools_unique_and_solvent(pools) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    let added = match accumulate_pool_reserves(pools, additional_reserves) {
        Check::Ok { value } => value,
        Check::Err { reason } => return Verdict::Rejected { reason },
    };
    let floors = match max_post_cancel_by_pool(pools, post_cancel_floors) {
        Check::Ok { value } => value,
        Check::Err { reason } => return Verdict::Rejected { reason },
    };
    check_coupled_pool_headroom(pools, &added, &floors)
}

/// Risk-reducing cancel relief gate: explicitly admits any cancel where
/// `0 <= post_cancel_encumbrance <= existing_encumbrance` even when free headroom is `$0`,
/// and rejects exposure-increasing cancels unless `post_cancel_encumbrance <= pool_cash`.
pub fn check_cancel_relief(
    pool_cash: &Q,
    existing_encumbrance: &Q,
    post_cancel_encumbrance: &Q,
) -> Verdict<Q> {
    if existing_encumbrance.is_negative() || post_cancel_encumbrance.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    if le_q(post_cancel_encumbrance, existing_encumbrance) {
        let diff = pool_cash.sub(post_cancel_encumbrance);
        return Verdict::Established {
            checked: Q::zero().max(&diff),
        };
    }
    if !le_q(post_cancel_encumbrance, pool_cash) {
        return Verdict::Rejected {
            reason: RejectReason::CancelIncreasesExposure,
        };
    }
    Verdict::Established {
        checked: pool_cash.sub(post_cancel_encumbrance),
    }
}

fn has_asset_id_from(assets: &[CertCollateralAsset], start: usize, target_id: u64) -> bool {
    let mut j = start;
    while j < assets.len() {
        if assets[j].asset_id == target_id {
            return true;
        }
        j += 1;
    }
    false
}

fn conservative_pool_collateral(assets: &[CertCollateralAsset]) -> Check<Q> {
    let mut total = Q::zero();
    let mut i: usize = 0;
    while i < assets.len() {
        let a = &assets[i];
        if has_asset_id_from(assets, i + 1, a.asset_id) {
            return Check::Err {
                reason: RejectReason::DuplicateAsset,
            };
        }
        if a.haircut.is_negative() || gt_q(&a.haircut, &Q::one()) {
            return Check::Err {
                reason: RejectReason::InvalidHaircut,
            };
        }
        if !a.fx_lo.is_positive() || gt_q(&a.fx_lo, &a.fx_hi) {
            return Check::Err {
                reason: RejectReason::InvalidFxBounds,
            };
        }
        let contribution = asset_contribution(a);
        total = total.add(&contribution);
        i += 1;
    }
    Check::Ok { value: total }
}

fn build_multi_numeraire_base_pools(
    pools: &[CertMultiNumerairePool],
) -> Check<Vec<CertPoolBalance>> {
    let mut base_pools = Vec::new();
    let mut i: usize = 0;
    while i < pools.len() {
        let p = &pools[i];
        let cons_cash = match conservative_pool_collateral(&p.assets) {
            Check::Ok { value } => value,
            Check::Err { reason } => return Check::Err { reason },
        };
        base_pools.push(CertPoolBalance {
            pool_id: p.pool_id,
            cash: cons_cash,
            existing_encumbrance: p.existing_encumbrance.clone(),
        });
        i += 1;
    }
    Check::Ok { value: base_pools }
}

/// Multi-numeraire segregated pool funding verification with exact collateral haircuts and FX bounds.
pub fn check_multi_numeraire_pool_funding(
    pools: &[CertMultiNumerairePool],
    additional_reserves: &[CertPoolEntry],
    post_cancel_floors: &[CertPoolEntry],
) -> Verdict<Q> {
    let base_pools = match build_multi_numeraire_base_pools(pools) {
        Check::Ok { value } => value,
        Check::Err { reason } => return Verdict::Rejected { reason },
    };
    check_pool_funding(&base_pools, additional_reserves, post_cancel_floors)
}

/// Crash-safe idempotent treasury escrow lifecycle status verified inside `#![no_std]` `exact`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CertEscrowStatus {
    Absent,
    InTransit,
    Settled,
    Refunded,
}

/// Treasury transfer state-machine operation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CertTreasuryOp {
    Initiate,
    Settle,
    Refund,
}

/// Exact post-transition pool balances & tombstone state established by [`check_treasury_transition`].
#[derive(Clone, PartialEq, Eq)]
pub struct CheckedTreasuryTransition {
    pub applied: bool,
    pub next_status: CertEscrowStatus,
    pub from_cash_after: Q,
    pub to_cash_after: Q,
    pub total_equity_after: Q,
}

/// Anti-Martingale provenance-gated cross-pool transfer & tombstone state-machine verifier
/// strictly inside `#![no_std]` `exact`:
/// - `Initiate`: requires `from != to`, `amount > 0`, `fee >= 0`, unencumbered source cash
///   `amount + fee <= from_cash - from_encumbrance`, `amount <= mig_avail`, `total_equity - fee >=
///   equity_floor`, and `current_status == Absent` (or idempotent no-op when `InTransit`/`Settled`);
/// - `Settle`: requires `current_status == InTransit`, credits destination `to_cash + amount`
///   conserving global equity identically;
/// - `Refund`: requires `current_status == InTransit`, restores `from_cash + amount` (fee stays sunk).
#[allow(clippy::too_many_arguments)]
pub fn check_treasury_transition(
    op: CertTreasuryOp,
    current_status: CertEscrowStatus,
    from_pool_id: u64,
    to_pool_id: u64,
    from_cash_before: &Q,
    from_existing_encumbrance: &Q,
    to_cash_before: &Q,
    mig_avail: &Q,
    total_equity_before: &Q,
    equity_floor: &Q,
    amount: &Q,
    fee: &Q,
) -> Verdict<CheckedTreasuryTransition> {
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
    if fee.is_negative() || from_existing_encumbrance.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    match op {
        CertTreasuryOp::Initiate => match current_status {
            CertEscrowStatus::InTransit | CertEscrowStatus::Settled => Verdict::Established {
                checked: CheckedTreasuryTransition {
                    applied: false,
                    next_status: current_status,
                    from_cash_after: from_cash_before.clone(),
                    to_cash_after: to_cash_before.clone(),
                    total_equity_after: total_equity_before.clone(),
                },
            },
            CertEscrowStatus::Refunded => Verdict::Rejected {
                reason: RejectReason::InvalidEscrowTransition,
            },
            CertEscrowStatus::Absent => {
                if gt_q(from_existing_encumbrance, from_cash_before) {
                    return Verdict::Refuted {
                        kind: WitnessKind::PoolShortfall,
                        loc: pool_loc(from_pool_id),
                        violation: from_existing_encumbrance.sub(from_cash_before),
                    };
                }
                if !le_q(amount, mig_avail) {
                    return Verdict::Rejected {
                        reason: RejectReason::MigrationUnavailable,
                    };
                }
                let unencumbered = from_cash_before.sub(from_existing_encumbrance);
                let outlay = amount.add(fee);
                if gt_q(&outlay, &unencumbered) {
                    return Verdict::Refuted {
                        kind: WitnessKind::PoolShortfall,
                        loc: pool_loc(from_pool_id),
                        violation: outlay.sub(&unencumbered),
                    };
                }
                let post_equity = total_equity_before.sub(fee);
                if lt_q(&post_equity, equity_floor) {
                    return Verdict::Rejected {
                        reason: RejectReason::EquityFloorViolated,
                    };
                }
                Verdict::Established {
                    checked: CheckedTreasuryTransition {
                        applied: true,
                        next_status: CertEscrowStatus::InTransit,
                        from_cash_after: from_cash_before.sub(&outlay),
                        to_cash_after: to_cash_before.clone(),
                        total_equity_after: post_equity,
                    },
                }
            }
        },
        CertTreasuryOp::Settle => match current_status {
            CertEscrowStatus::InTransit => Verdict::Established {
                checked: CheckedTreasuryTransition {
                    applied: true,
                    next_status: CertEscrowStatus::Settled,
                    from_cash_after: from_cash_before.clone(),
                    to_cash_after: to_cash_before.add(amount),
                    total_equity_after: total_equity_before.clone(),
                },
            },
            CertEscrowStatus::Absent | CertEscrowStatus::Settled | CertEscrowStatus::Refunded => {
                Verdict::Rejected {
                    reason: RejectReason::InvalidEscrowTransition,
                }
            }
        },
        CertTreasuryOp::Refund => match current_status {
            CertEscrowStatus::InTransit => Verdict::Established {
                checked: CheckedTreasuryTransition {
                    applied: true,
                    next_status: CertEscrowStatus::Refunded,
                    from_cash_after: from_cash_before.add(amount),
                    to_cash_after: to_cash_before.clone(),
                    total_equity_after: total_equity_before.clone(),
                },
            },
            CertEscrowStatus::Absent | CertEscrowStatus::Settled | CertEscrowStatus::Refunded => {
                Verdict::Rejected {
                    reason: RejectReason::InvalidEscrowTransition,
                }
            }
        },
    }
}

/// Convenience initiation check delegating directly to [`check_treasury_transition`].
#[allow(clippy::too_many_arguments)]
pub fn check_treasury_transfer(
    from_pool_id: u64,
    to_pool_id: u64,
    from_cash: &Q,
    from_existing_encumbrance: &Q,
    to_cash: &Q,
    mig_avail: &Q,
    total_equity: &Q,
    equity_floor: &Q,
    amount: &Q,
    fee: &Q,
) -> Verdict<Q> {
    match check_treasury_transition(
        CertTreasuryOp::Initiate,
        CertEscrowStatus::Absent,
        from_pool_id,
        to_pool_id,
        from_cash,
        from_existing_encumbrance,
        to_cash,
        mig_avail,
        total_equity,
        equity_floor,
        amount,
        fee,
    ) {
        Verdict::Established { checked } => Verdict::Established {
            checked: checked.total_equity_after,
        },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => Verdict::Refuted {
            kind,
            loc,
            violation,
        },
        Verdict::Rejected { reason } => Verdict::Rejected { reason },
    }
}

/// Funded Value-of-Information (`DeskWork`) certificate verifier:
/// enforces weak duality `L <= U`, zero-clamped gap `0 <= VoI <= max(0, U) - max(0, L)`,
/// strict net value `VoI > inquiry_cost`, and `inquiry_cost <= pool_headroom`.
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
    let eff_u = Q::zero().max(upper_bound);
    let eff_l = Q::zero().max(lower_bound);
    let gap = eff_u.sub(&eff_l);
    if gt_q(claimed_voi, &gap) {
        return Verdict::Rejected {
            reason: RejectReason::VoiExceedsGap,
        };
    }
    if !gt_q(claimed_voi, inquiry_cost) {
        return Verdict::Rejected {
            reason: RejectReason::VoiNotExceedingCost,
        };
    }
    if gt_q(inquiry_cost, pool_headroom) {
        return Verdict::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: idx_loc(0),
            violation: inquiry_cost.sub(pool_headroom),
        };
    }
    Verdict::Established {
        checked: claimed_voi.sub(inquiry_cost),
    }
}

// =================================================================================================
// 6. Standard-Form Exact Rational LP Witness Verifier (Non-Colliding MECE Witnesses)
// =================================================================================================

/// Submitted standard-form LP witness (`min c^T x s.t. A x = b, x >= 0`).
#[derive(Clone, PartialEq, Eq)]
pub enum CertLpWitness {
    Optimal {
        primal: Vec<Q>,
        dual: Vec<Q>,
        objective: Q,
    },
    Infeasible {
        farkas_ray: Vec<Q>,
    },
    Unbounded {
        point: Vec<Q>,
        ray: Vec<Q>,
    },
}

fn validate_lp_dims(a: &[Vec<Q>], b: &[Q], c: &[Q]) -> Check<bool> {
    let m = b.len();
    let n = c.len();
    if a.len() != m {
        return Check::Err {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut r: usize = 0;
    while r < m {
        if a[r].len() != n {
            return Check::Err {
                reason: RejectReason::DimensionMismatch,
            };
        }
        r += 1;
    }
    Check::Ok { value: true }
}

fn col_dot_dual(a: &[Vec<Q>], col: usize, y: &[Q]) -> Q {
    let mut acc = Q::zero();
    let mut r: usize = 0;
    while r < a.len() {
        acc = acc.add(&a[r][col].mul(&y[r]));
        r += 1;
    }
    acc
}

fn check_lp_primal_nonneg(primal: &[Q]) -> Verdict<bool> {
    let mut j: usize = 0;
    while j < primal.len() {
        if primal[j].is_negative() {
            return Verdict::Refuted {
                kind: WitnessKind::LpPrimalNegative,
                loc: idx_loc(j),
                violation: primal[j].neg(),
            };
        }
        j += 1;
    }
    Verdict::Established { checked: true }
}

fn check_lp_primal_eq(a: &[Vec<Q>], b: &[Q], primal: &[Q]) -> Verdict<bool> {
    let mut r: usize = 0;
    while r < b.len() {
        let ax = match dot_q(&a[r], primal) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                };
            }
        };
        let diff = ax.sub(&b[r]);
        if !diff.is_zero() {
            return Verdict::Refuted {
                kind: WitnessKind::LpPrimalEquality,
                loc: idx_loc(r),
                violation: diff.abs(),
            };
        }
        r += 1;
    }
    Verdict::Established { checked: true }
}

fn check_lp_dual_feasible(a: &[Vec<Q>], c: &[Q], dual: &[Q]) -> Verdict<bool> {
    let mut col: usize = 0;
    while col < c.len() {
        let aty = col_dot_dual(a, col, dual);
        if gt_q(&aty, &c[col]) {
            return Verdict::Refuted {
                kind: WitnessKind::LpDualInfeasible,
                loc: idx_loc(col),
                violation: aty.sub(&c[col]),
            };
        }
        col += 1;
    }
    Verdict::Established { checked: true }
}

fn check_lp_optimal(
    a: &[Vec<Q>],
    b: &[Q],
    c: &[Q],
    primal: &[Q],
    dual: &[Q],
    objective: &Q,
) -> Verdict<Q> {
    let m = b.len();
    let n = c.len();
    if primal.len() != n || dual.len() != m {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    match check_lp_primal_nonneg(primal) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    match check_lp_primal_eq(a, b, primal) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    match check_lp_dual_feasible(a, c, dual) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    let p_obj = match dot_q(c, primal) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        }
    };
    let d_obj = match dot_q(b, dual) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        }
    };
    let p_gap = p_obj.sub(objective).abs();
    if !p_gap.is_zero() {
        return Verdict::Refuted {
            kind: WitnessKind::LpDualityGap,
            loc: idx_loc(0),
            violation: p_gap,
        };
    }
    let d_gap = d_obj.sub(objective).abs();
    if !d_gap.is_zero() {
        return Verdict::Refuted {
            kind: WitnessKind::LpDualityGap,
            loc: idx_loc(1),
            violation: d_gap,
        };
    }
    Verdict::Established {
        checked: objective.clone(),
    }
}

fn check_lp_farkas_cols(a: &[Vec<Q>], n: usize, farkas_ray: &[Q]) -> Verdict<bool> {
    let mut col: usize = 0;
    while col < n {
        let aty = col_dot_dual(a, col, farkas_ray);
        if aty.is_negative() {
            return Verdict::Refuted {
                kind: WitnessKind::LpFarkasDual,
                loc: idx_loc(col),
                violation: aty.neg(),
            };
        }
        col += 1;
    }
    Verdict::Established { checked: true }
}

fn check_lp_infeasible(a: &[Vec<Q>], b: &[Q], c: &[Q], farkas_ray: &[Q]) -> Verdict<Q> {
    let m = b.len();
    let n = c.len();
    if farkas_ray.len() != m {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    match check_lp_farkas_cols(a, n, farkas_ray) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    let bty = match dot_q(b, farkas_ray) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        }
    };
    if !bty.is_negative() {
        return Verdict::Refuted {
            kind: WitnessKind::LpFarkasObjective,
            loc: idx_loc(0),
            violation: bty.add(&Q::one()),
        };
    }
    Verdict::Established { checked: bty }
}

fn check_lp_point_ray_nonneg(point: &[Q], ray: &[Q]) -> Verdict<bool> {
    let mut j: usize = 0;
    while j < point.len() {
        if point[j].is_negative() {
            return Verdict::Refuted {
                kind: WitnessKind::LpUnboundedPointNegative,
                loc: idx_loc(j),
                violation: point[j].neg(),
            };
        }
        if ray[j].is_negative() {
            return Verdict::Refuted {
                kind: WitnessKind::LpUnboundedRayNegative,
                loc: idx_loc(j),
                violation: ray[j].neg(),
            };
        }
        j += 1;
    }
    Verdict::Established { checked: true }
}

fn check_lp_point_ray_eq(a: &[Vec<Q>], b: &[Q], point: &[Q], ray: &[Q]) -> Verdict<bool> {
    let mut r: usize = 0;
    while r < b.len() {
        let ax = match dot_q(&a[r], point) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                };
            }
        };
        let diff = ax.sub(&b[r]);
        if !diff.is_zero() {
            return Verdict::Refuted {
                kind: WitnessKind::LpUnboundedPointEquality,
                loc: idx_loc(r),
                violation: diff.abs(),
            };
        }
        let ad = match dot_q(&a[r], ray) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                };
            }
        };
        if !ad.is_zero() {
            return Verdict::Refuted {
                kind: WitnessKind::LpUnboundedRayEquality,
                loc: idx_loc(r),
                violation: ad.abs(),
            };
        }
        r += 1;
    }
    Verdict::Established { checked: true }
}

fn check_lp_unbounded(a: &[Vec<Q>], b: &[Q], c: &[Q], point: &[Q], ray: &[Q]) -> Verdict<Q> {
    let n = c.len();
    if point.len() != n || ray.len() != n {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    match check_lp_point_ray_nonneg(point, ray) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    match check_lp_point_ray_eq(a, b, point, ray) {
        Verdict::Established { .. } => {}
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
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    }
    let cd = match dot_q(c, ray) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        }
    };
    if !cd.is_negative() {
        return Verdict::Refuted {
            kind: WitnessKind::LpUnboundedObjective,
            loc: idx_loc(0),
            violation: cd.add(&Q::one()),
        };
    }
    Verdict::Established { checked: cd }
}

/// Exact `#![no_std]` witness verifier for any standard-form LP solution (`Optimal`, Farkas
/// `Infeasible`, or `Unbounded`).
pub fn check_lp_solution(a: &[Vec<Q>], b: &[Q], c: &[Q], witness: &CertLpWitness) -> Verdict<Q> {
    match validate_lp_dims(a, b, c) {
        Check::Ok { .. } => {}
        Check::Err { reason } => return Verdict::Rejected { reason },
    }
    match witness {
        CertLpWitness::Optimal {
            primal,
            dual,
            objective,
        } => check_lp_optimal(a, b, c, primal, dual, objective),
        CertLpWitness::Infeasible { farkas_ray } => check_lp_infeasible(a, b, c, farkas_ray),
        CertLpWitness::Unbounded { point, ray } => check_lp_unbounded(a, b, c, point, ray),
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
    fn wash_fill_pays_both_order_sides_flat_ticket_fee() {
        let books = vec![CertInstrumentBook {
            asks: vec![CertBookLevel {
                price: ratio(4, 10),
                qty: Q::from_u64(10),
                max_fee_per_ct: Q::zero(),
            }],
            bids: vec![CertBookLevel {
                price: ratio(5, 10),
                qty: Q::from_u64(10),
                max_fee_per_ct: Q::zero(),
            }],
            flat_ticket_fee: Q::from_u64(5),
        }];
        let fills = vec![
            CertFill {
                instrument: 0,
                is_buy: true,
                level_index: 0,
                qty: Q::from_u64(10),
            },
            CertFill {
                instrument: 0,
                is_buy: false,
                level_index: 0,
                qty: Q::from_u64(10),
            },
        ];
        // Buy 10@0.40 ($4) + Sell 10@0.50 (-$5) + 2*$5 flat ticket fees = +$9 cost (NOT +$4 or -$1!)
        let forged_single_ticket = CertTier1Bracket {
            primal: CertPrimal {
                weights: vec![Q::zero()],
                fills: fills.clone(),
                execution_cost: Q::from_u64(4),
                worst_world_payoff: Q::zero(),
                lower_bound: neg_ratio(4, 1),
            },
            dual: CertDual {
                support: vec![CertDualEntry {
                    index: 0,
                    weight: Q::one(),
                }],
                tail_multipliers: vec![],
                shadow_prices: vec![Q::zero()],
                budget_multiplier: Q::zero(),
                upper_bound: Q::zero(),
            },
        };
        assert!(matches!(
            check_tier1_bracket(&books, &[vec![Q::zero()]], &[], &Opt::None, &forged_single_ticket),
            Verdict::Rejected {
                reason: RejectReason::CostMismatch
            }
        ));
        // Budget risk with floor=0, cap=1: buy risk 4 + sell risk 5 + 2*5 ticket fees = 19!
        assert!(eq_q(
            &budget_risk_of(&books, &[Q::one()], &fills),
            &Q::from_u64(19)
        ));
    }

    #[test]
    fn unbounded_tail_ray_with_short_fill_refutes_under_budget() {
        // Exact verifier counterexample: Long Call A (ask=10) + Short Call B (bid=15),
        // world_payoffs=[[0,0]], tail_slope_constraints=[[1,1]], weights=[+1,-1], caps=[0,0].
        let books = vec![
            CertInstrumentBook {
                asks: vec![CertBookLevel {
                    price: Q::from_u64(10),
                    qty: Q::one(),
                    max_fee_per_ct: Q::zero(),
                }],
                bids: vec![],
                flat_ticket_fee: Q::zero(),
            },
            CertInstrumentBook {
                asks: vec![],
                bids: vec![CertBookLevel {
                    price: Q::from_u64(15),
                    qty: Q::one(),
                    max_fee_per_ct: Q::zero(),
                }],
                flat_ticket_fee: Q::zero(),
            },
        ];
        let bracket = CertTier1Bracket {
            primal: CertPrimal {
                weights: vec![Q::one(), neg_ratio(1, 1)],
                fills: vec![
                    CertFill {
                        instrument: 0,
                        is_buy: true,
                        level_index: 0,
                        qty: Q::one(),
                    },
                    CertFill {
                        instrument: 1,
                        is_buy: false,
                        level_index: 0,
                        qty: Q::one(),
                    },
                ],
                execution_cost: neg_ratio(5, 1),
                worst_world_payoff: Q::zero(),
                lower_bound: Q::from_u64(5),
            },
            dual: CertDual {
                support: vec![CertDualEntry {
                    index: 0,
                    weight: Q::one(),
                }],
                tail_multipliers: vec![CertDualEntry {
                    index: 0,
                    weight: Q::from_u64(10),
                }],
                shadow_prices: vec![Q::from_u64(10), Q::from_u64(10)],
                budget_multiplier: Q::zero(),
                upper_bound: Q::from_u64(5),
            },
        };
        let bud = Opt::Some {
            value: CertBudget {
                loss: Q::zero(),
                payout_floors: vec![Q::zero(), Q::zero()],
                payout_caps: vec![Q::zero(), Q::zero()],
            },
        };
        assert!(matches!(
            check_tier1_bracket(
                &books,
                &[vec![Q::zero(), Q::zero()]],
                &[vec![Q::one(), Q::one()]],
                &bud,
                &bracket,
            ),
            Verdict::Refuted {
                kind: WitnessKind::PayoutCap,
                loc: WitnessLoc::Pair {
                    primary: 0,
                    secondary: 1
                },
                violation,
            } if eq_q(&violation, &Q::one())
        ));
    }

    #[test]
    fn fractional_partial_fill_exposure_catches_verifier_counterexample_and_correlates_worlds() {
        // Verifier counterexample: 2 legs, qty=100 each, cost=50 each, zero payoff in world 0.
        // Fractional fill (1, 0.99) loses -$99.50; exact inf over [0,1]^2 is -$100 (NOT -$50!).
        let worlds = vec![vec![Q::zero(), Q::zero()]];
        let qtys = vec![Q::from_u64(100), Q::from_u64(100)];
        let costs = vec![Q::from_u64(50), Q::from_u64(50)];
        let flats = vec![Q::zero(), Q::zero()];
        assert!(matches!(
            check_partial_fill_exposure(&worlds, &qtys, &costs, &flats, &Opt::None),
            Verdict::Established { checked } if eq_q(&checked, &neg_ratio(100, 1))
        ));
        assert!(matches!(
            check_partial_fill_exposure(
                &worlds,
                &qtys,
                &costs,
                &flats,
                &Opt::Some {
                    value: Q::from_u64(60)
                }
            ),
            Verdict::Refuted {
                kind: WitnessKind::PartialFillExposure,
                loc: WitnessLoc::Pair { primary: 0, .. },
                violation,
            } if eq_q(&violation, &Q::from_u64(40))
        ));

        // Mutually exclusive short basket: sell A@0.60, sell B@0.55; worlds={(0,0),(1,0),(0,1)}.
        // Because A and B cannot BOTH settle to 1, exact worst partial fill is -$0.45 (not -$0.85!).
        let excl_worlds = vec![
            vec![Q::zero(), Q::zero()],
            vec![Q::one(), Q::zero()],
            vec![Q::zero(), Q::one()],
        ];
        let short_qtys = vec![neg_ratio(1, 1), neg_ratio(1, 1)];
        let short_costs = vec![neg_ratio(60, 100), neg_ratio(55, 100)];
        assert!(matches!(
            check_partial_fill_exposure(&excl_worlds, &short_qtys, &short_costs, &flats, &Opt::None),
            Verdict::Established { checked } if eq_q(&checked, &neg_ratio(45, 100))
        ));
    }

    #[test]
    fn pathwise_solvency_computes_mtm_from_positions_and_preserves_traj_step_pair() {
        // Long 10 units entered at $50. Trajectory 0 is fine; Trajectory 1 step 1 drops to $46
        // -> MTM = -$40 against $50 initial equity, $10 maint + $5 buffer = $15 -> shortfall $5!
        let pos = vec![Q::from_u64(10)];
        let entry = vec![Q::from_u64(50)];
        let trajs = vec![
            CertPathTrajectory {
                steps: vec![CertPathStep {
                    mark_prices: vec![Q::from_u64(50)],
                    cumulative_funding_and_carry: Q::zero(),
                    variation_margin_call: Q::zero(),
                    maintenance_margin_req: Q::from_u64(10),
                    liquidation_buffer: Q::from_u64(5),
                }],
            },
            CertPathTrajectory {
                steps: vec![
                    CertPathStep {
                        mark_prices: vec![Q::from_u64(49)],
                        cumulative_funding_and_carry: Q::zero(),
                        variation_margin_call: Q::zero(),
                        maintenance_margin_req: Q::from_u64(10),
                        liquidation_buffer: Q::from_u64(5),
                    },
                    CertPathStep {
                        mark_prices: vec![Q::from_u64(46)],
                        cumulative_funding_and_carry: Q::zero(),
                        variation_margin_call: Q::zero(),
                        maintenance_margin_req: Q::from_u64(10),
                        liquidation_buffer: Q::from_u64(5),
                    },
                ],
            },
        ];
        assert!(matches!(
            check_pathwise_solvency(&Q::from_u64(50), &pos, &entry, &trajs),
            Verdict::Refuted {
                kind: WitnessKind::PathStep,
                loc: WitnessLoc::Pair {
                    primary: 1,
                    secondary: 1
                },
                violation,
            } if eq_q(&violation, &Q::from_u64(5))
        ));
    }

    #[test]
    fn grow_step_verifies_martingale_and_wealth_recursion() {
        // Null p = [1/2, 1/2], e = [3/2, 1/2] -> E_p[e] = 1 <= 1; alpha = 1/5, w* = 0 ->
        // floored_e = 4/5 * 3/2 + 1/5 = 7/5; prior = 10 -> next = 14!
        let nulls = vec![vec![ratio(1, 2), ratio(1, 2)]];
        let evals = vec![ratio(3, 2), ratio(1, 2)];
        assert!(matches!(
            check_grow_step(
                &nulls,
                &evals,
                &ratio(1, 5),
                0,
                &Q::from_u64(10),
                &Q::from_u64(14),
            ),
            Verdict::Established { checked }
                if eq_q(&checked.next_wealth, &Q::from_u64(14))
                    && eq_q(&checked.max_null_expectation, &Q::one())
        ));
        // Forged e-value [2, 1] violates martingale E_p[e] = 3/2 > 1 -> Refuted(GrowMartingale)!
        assert!(matches!(
            check_grow_step(
                &nulls,
                &[Q::from_u64(2), Q::one()],
                &Q::zero(),
                0,
                &Q::from_u64(10),
                &Q::from_u64(20),
            ),
            Verdict::Refuted {
                kind: WitnessKind::GrowMartingale,
                loc: WitnessLoc::Index { index: 0 },
                violation,
            } if eq_q(&violation, &ratio(1, 2))
        ));
    }
}
