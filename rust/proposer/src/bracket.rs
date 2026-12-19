//! Engine 1b: Finite-depth L2 execution cost `C_B(w)`, Tier-1 primal-dual brackets `[L, U]`,
//! canonical one-sided fills, and closed CEGIS counterexample refinement over `exact::num::Q`.

use exact::amount::{Inputs, ScalarExpr};
use exact::certificate::{
    budget_risk_of_bounds, check_executable_grid, check_fills_against_fee_schedules,
    check_multi_basis_payoff_infimum, check_piecewise_infimum_on_domain, check_tier1_bracket,
    CertAffinePiece, CertBookLevel, CertBudget, CertDual, CertDualEntry, CertFill,
    CertInstrumentBook, CertPayoffBasis, CertPrimal, CertTier1Bracket, CheckedBracket,
    UnderlyingDomain, Verdict, WitnessKind,
};
use exact::fees::FeeSchedule;
use exact::num::{PosQ, Sign, Q};
use exact::opt::Opt;
use exact::sparse::{SparseCoefficient, SparseMatrix};

use crate::qmath::{
    pos_mag_two, q_div, q_dot, q_gt, q_is_nonneg, q_lt, verdict_to_result, ProposerError,
};
use crate::sparse_portfolio::{rebind_slack_primal, solve_with_slack_basis_and_basis};

/// Symbolic inputs for evaluating venue fee expressions directly via Lean-proved
/// `exact::amount::ScalarExpr<FeeInput>` (e.g., quadratic rounded exchange fees or fixed-minimum
/// brokerage commissions).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FeeInput {
    Quantity,
    Price,
    Payout,
}

/// Concrete evaluation environment for `exact::amount::ScalarExpr<FeeInput>`.
pub struct OrderFeeEnv {
    pub quantity: Q,
    pub price: Q,
    pub payout: Q,
}

impl Inputs<FeeInput> for OrderFeeEnv {
    fn value(&self, input: &FeeInput) -> Q {
        match input {
            FeeInput::Quantity => self.quantity.clone(),
            FeeInput::Price => self.price.clone(),
            FeeInput::Payout => self.payout.clone(),
        }
    }
}

/// Evaluate an exact venue fee expression directly through `exact::amount::ScalarExpr::eval`.
pub fn evaluate_fee_expr(expr: &ScalarExpr<FeeInput>, env: &OrderFeeEnv) -> Q {
    expr.eval(env)
}

/// One price-quantity level on a finite-depth L2 book with its exact worst-case per-contract fee.
#[derive(Clone, PartialEq, Eq)]
pub struct BookLevel {
    pub price: Q,
    pub qty: Q,
    pub max_fee_per_ct: Q,
}

impl BookLevel {
    pub fn new(price: Q, qty: Q, max_fee_per_ct: Q) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&qty) || !q_is_nonneg(&max_fee_per_ct) {
            return Err(ProposerError::InvalidInput(
                "book level qty and max_fee_per_ct must be non-negative".to_owned(),
            ));
        }
        Ok(BookLevel {
            price,
            qty,
            max_fee_per_ct,
        })
    }

    /// Effective unit cash outlay when buying at this ask level: `price + max_fee_per_ct`.
    pub fn effective_buy_cost(&self) -> Q {
        self.price.add(&self.max_fee_per_ct)
    }

    /// Effective unit cash receipt when selling at this bid level: `price - max_fee_per_ct`.
    pub fn effective_sell_receipt(&self) -> Q {
        self.price.sub(&self.max_fee_per_ct)
    }
}

/// Finite-depth L2 book for one tradeable instrument (opaque index; zero venue names).
/// Carries an optional non-convex `flat_ticket_fee` (`>= 0`) charged whenever `|w| > 0`
/// (Triplet 1 §3.5: never mislabel `a * q + delta * 1_{q > 0}` as purely linear/convex!).
#[derive(Clone, PartialEq, Eq)]
pub struct InstrumentBook {
    pub asks: Vec<BookLevel>,
    pub bids: Vec<BookLevel>,
    pub flat_ticket_fee: Q,
}

impl InstrumentBook {
    pub fn new(asks: Vec<BookLevel>, bids: Vec<BookLevel>) -> Self {
        InstrumentBook {
            asks,
            bids,
            flat_ticket_fee: Q::zero(),
        }
    }

    pub fn with_ticket_fee(
        asks: Vec<BookLevel>,
        bids: Vec<BookLevel>,
        flat_ticket_fee: Q,
    ) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&flat_ticket_fee) {
            return Err(ProposerError::InvalidInput(
                "flat_ticket_fee must be non-negative".to_owned(),
            ));
        }
        Ok(InstrumentBook {
            asks,
            bids,
            flat_ticket_fee,
        })
    }

    /// Canonical one-sided execution cost `C_B(w)` for net weight `w`, including non-convex
    /// `flat_ticket_fee` whenever `w != 0`:
    /// - `w > 0`: sweeps lowest-effective-cost asks + `flat_ticket_fee`;
    /// - `w < 0`: sweeps highest-effective-receipt bids (negative outlay = receipt) + `flat_ticket_fee`;
    /// - `w = 0`: zero cost.
    ///
    /// Returns `None` if `|w|` exceeds available finite depth on the required side.
    pub fn canonical_fill_cost(&self, w: &Q) -> Option<(Q, Vec<(usize, Q)>)> {
        if w.is_zero() {
            return Some((Q::zero(), Vec::new()));
        }
        if w.is_positive() {
            let mut order: Vec<usize> = (0..self.asks.len()).collect();
            order.sort_by(|&a, &b| {
                crate::qmath::q_cmp(
                    &self.asks[a].effective_buy_cost(),
                    &self.asks[b].effective_buy_cost(),
                )
            });
            let mut remaining = w.clone();
            let mut total_cost = self.flat_ticket_fee.clone();
            let mut fills: Vec<(usize, Q)> = Vec::new();
            for idx in order {
                if remaining.is_zero() {
                    break;
                }
                let avail = &self.asks[idx].qty;
                if avail.is_zero() {
                    continue;
                }
                let take = remaining.min(avail);
                if take.is_positive() {
                    total_cost = total_cost.add(&take.mul(&self.asks[idx].effective_buy_cost()));
                    fills.push((idx, take.clone()));
                    remaining = remaining.sub(&take);
                }
            }
            if remaining.is_zero() {
                Some((total_cost, fills))
            } else {
                None
            }
        } else {
            let mut order: Vec<usize> = (0..self.bids.len()).collect();
            order.sort_by(|&a, &b| {
                crate::qmath::q_cmp(
                    &self.bids[b].effective_sell_receipt(),
                    &self.bids[a].effective_sell_receipt(),
                )
            });
            let mut remaining = w.neg();
            let mut total_receipt = Q::zero();
            let mut fills: Vec<(usize, Q)> = Vec::new();
            for idx in order {
                if remaining.is_zero() {
                    break;
                }
                let avail = &self.bids[idx].qty;
                if avail.is_zero() {
                    continue;
                }
                let take = remaining.min(avail);
                if take.is_positive() {
                    total_receipt =
                        total_receipt.add(&take.mul(&self.bids[idx].effective_sell_receipt()));
                    fills.push((idx, take.clone()));
                    remaining = remaining.sub(&take);
                }
            }
            if remaining.is_zero() {
                Some((total_receipt.neg().add(&self.flat_ticket_fee), fills))
            } else {
                None
            }
        }
    }

    /// Convert into the canonical `#![no_std]` `exact::certificate::CertInstrumentBook`.
    pub fn to_cert(&self) -> CertInstrumentBook {
        CertInstrumentBook {
            asks: self
                .asks
                .iter()
                .map(|l| CertBookLevel {
                    price: l.price.clone(),
                    qty: l.qty.clone(),
                    max_fee_per_ct: l.max_fee_per_ct.clone(),
                })
                .collect(),
            bids: self
                .bids
                .iter()
                .map(|l| CertBookLevel {
                    price: l.price.clone(),
                    qty: l.qty.clone(),
                    max_fee_per_ct: l.max_fee_per_ct.clone(),
                })
                .collect(),
            flat_ticket_fee: self.flat_ticket_fee.clone(),
        }
    }

    /// Convex conjugate of the cost on this instrument at shadow price `p`, delegating directly
    /// to `#![no_std]` `exact::certificate::CertInstrumentBook::conjugate_at_bounds`.
    pub fn conjugate_at(&self, p: &Q, lambda: &Q, cap: &Q) -> Q {
        self.to_cert()
            .conjugate_at_bounds(p, lambda, &Q::zero(), cap)
    }

    /// General bounded-payoff conjugate supporting negative payout floors (futures/perps/swaps).
    pub fn conjugate_at_bounds(&self, p: &Q, lambda: &Q, floor: &Q, cap: &Q) -> Q {
        self.to_cert().conjugate_at_bounds(p, lambda, floor, cap)
    }
}

/// The most a plan may lose in the worst world the terms allow, where each instrument pays
/// anywhere in `[payout_floors[k], payout_caps[k]]` (supporting binary `[0, 1]` as well as
/// negative-payoff futures, perpetuals, and swaps).
#[derive(Clone, PartialEq, Eq)]
pub struct Budget {
    pub loss: Q,
    pub payout_floors: Vec<Q>,
    pub payout_caps: Vec<Q>,
}

impl Budget {
    /// Convenience constructor for non-negative payoff instruments (`payout_floors = [0, ..., 0]`).
    pub fn new(loss: Q, payout_caps: Vec<Q>) -> Self {
        let n = payout_caps.len();
        Budget {
            loss,
            payout_floors: vec![Q::zero(); n],
            payout_caps,
        }
    }

    /// General constructor for arbitrary bounded payoffs (`payout_floors[k] <= payout_caps[k]`).
    pub fn with_bounds(loss: Q, payout_floors: Vec<Q>, payout_caps: Vec<Q>) -> Self {
        Budget {
            loss,
            payout_floors,
            payout_caps,
        }
    }

    /// Exact worst-case loss risk of `fills` PLUS per-side non-convex `flat_ticket_fee` —
    /// delegates directly to `#![no_std]` `exact::certificate::budget_risk_of_bounds`.
    pub fn risk_of(&self, books: &[InstrumentBook], fills: &[CanonicalLegFill]) -> Q {
        let cert_books: Vec<CertInstrumentBook> = books.iter().map(InstrumentBook::to_cert).collect();
        let cert_fills: Vec<CertFill> = fills
            .iter()
            .map(|f| CertFill {
                instrument: f.instrument,
                is_buy: f.is_buy,
                level_index: f.level_index,
                qty: f.qty.clone(),
            })
            .collect();
        budget_risk_of_bounds(&cert_books, &self.payout_floors, &self.payout_caps, &cert_fills)
    }
}

/// One canonical level-by-level fill on instrument `instrument`.
#[derive(Clone, PartialEq, Eq)]
pub struct CanonicalLegFill {
    pub instrument: usize,
    pub is_buy: bool,
    pub level_index: usize,
    pub qty: Q,
}

/// Primal executable side of a Tier-1 bracket: canonical one-sided fills, net weights, exact cost,
/// worst-case admissible world payoff, and certified lower bound `L`.
#[derive(Clone, PartialEq, Eq)]
pub struct PrimalFillPlan {
    pub weights: Vec<Q>,
    pub fills: Vec<CanonicalLegFill>,
    pub execution_cost: Q,
    pub worst_world_payoff: Q,
    pub lower_bound: Q,
}

/// Dual upper-bound side of a Tier-1 bracket: sparse admissible world-mixture `{(world_idx, weight)}`
/// (`weight > 0`, `sum weights = 1`) plus optional conic tail-slope multipliers `{(tail_idx, eta)}`
/// (`eta > 0`), inducing shadow price `p = sum_j alpha_j y_j + sum_r eta_r s_r`, and the budget's
/// multiplier `lambda >= 0` (zero where no budget is given), with exact upper bound
/// `U = lambda * loss + sum_k C_k^*(p_k; lambda)`.
#[derive(Clone, PartialEq, Eq)]
pub struct DualWorldMixture {
    pub support: Vec<(usize, Q)>,
    pub tail_multipliers: Vec<(usize, Q)>,
    pub shadow_prices: Vec<Q>,
    pub budget_multiplier: Q,
    pub upper_bound: Q,
}

/// Self-witnessing Tier-1 primal-dual bracket certifying `lower_bound <= V* <= upper_bound`.
#[derive(Clone, PartialEq, Eq)]
pub struct Tier1Bracket {
    pub primal: PrimalFillPlan,
    pub dual: DualWorldMixture,
    pub simplex_pivots: usize,
}

impl Tier1Bracket {
    pub fn is_certified_surplus(&self) -> bool {
        self.primal.lower_bound.is_positive()
    }

    pub fn is_provably_dead(&self) -> bool {
        !self.dual.upper_bound.is_positive()
    }

    pub fn gap(&self) -> Q {
        self.dual.upper_bound.sub(&self.primal.lower_bound)
    }
}

/// Retained by the owner of one executable roster. A hit reuses only
/// the LP basis. The fills and kernel bracket are always bound afresh.
#[derive(Default)]
pub struct BracketBasis {
    previous: std::sync::Mutex<Option<Box<Retained>>>,
}

struct Retained {
    books: Vec<InstrumentBook>,
    worlds: Vec<Vec<Q>>,
    tails: Vec<Vec<Q>>,
    budget: Option<Budget>,
    matrix: SparseMatrix,
    b: Vec<Q>,
    c: Vec<Q>,
    native: usize,
    primal: Vec<Q>,
    dual: Vec<Q>,
    basic: Vec<usize>,
}

impl Retained {
    // These are all inputs to A and c, including the identities of
    // positive-capacity levels. Only the numerical RHS may differ.
    fn same_program(&self, books: &[InstrumentBook], worlds: &[Vec<Q>], tails: &[Vec<Q>], budget: Option<&Budget>) -> bool {
        let equal = |a: &[BookLevel], b: &[BookLevel]| {
            a.len() == b.len() && a.iter().zip(b).all(|(x,y)| {
                x.price == y.price && x.max_fee_per_ct == y.max_fee_per_ct
                    && x.qty.is_positive() == y.qty.is_positive()
            })
        };
        self.books.len() == books.len() && self.worlds == worlds && self.tails == tails
            && self.books.iter().zip(books).all(|(x,y)| {
                x.flat_ticket_fee == y.flat_ticket_fee && equal(&x.asks, &y.asks) && equal(&x.bids, &y.bids)
            }) && match (self.budget.as_ref(), budget) {
                (None, None) => true,
                (Some(x), Some(y)) => x.payout_caps == y.payout_caps && x.payout_floors == y.payout_floors,
                (None, Some(_)) | (Some(_), None) => false,
            }
    }
}

impl BracketBasis {
    pub fn solve(
        &self, books: &[InstrumentBook], worlds: &[Vec<Q>], tails: &[Vec<Q>], budget: Option<&Budget>,
    ) -> Result<Tier1Bracket, ProposerError> {
        bracket(books, worlds, tails, budget, Some(self))
    }
}

/// Solve the exact finite-depth Tier-1 primal-dual bracket over `books` and non-empty admissible
/// world payoff rows `world_payoffs` (`W x N`, plus optional asymptotic ray constraints `tail_slopes`
/// enforcing `w^T s >= 0` for continuous piecewise-linear right-tail protection!), with the plan's
/// worst loss held within `budget` where one is given.
pub fn solve_tier1_bracket(
    books: &[InstrumentBook],
    world_payoffs: &[Vec<Q>],
    tail_slope_constraints: &[Vec<Q>],
    budget: Option<&Budget>,
) -> Result<Tier1Bracket, ProposerError> {
    bracket(books, world_payoffs, tail_slope_constraints, budget, None)
}

fn bracket(
    books: &[InstrumentBook],
    world_payoffs: &[Vec<Q>],
    tail_slope_constraints: &[Vec<Q>],
    budget: Option<&Budget>,
    cache: Option<&BracketBasis>,
) -> Result<Tier1Bracket, ProposerError> {
    let n = books.len();
    let w_count = world_payoffs.len();
    if n == 0 {
        return Err(ProposerError::InvalidInput(
            "at least one instrument required".to_owned(),
        ));
    }
    if w_count == 0 {
        return Err(ProposerError::EmptyWorldSet);
    }
    for row in world_payoffs {
        if row.len() != n {
            return Err(ProposerError::DimensionMismatch {
                expected: n,
                actual: row.len(),
            });
        }
    }
    for row in tail_slope_constraints {
        if row.len() != n {
            return Err(ProposerError::DimensionMismatch {
                expected: n,
                actual: row.len(),
            });
        }
    }
    if let Some(budget) = budget {
        if budget.payout_caps.len() != n || budget.payout_floors.len() != n {
            return Err(ProposerError::DimensionMismatch {
                expected: n,
                actual: budget.payout_caps.len(),
            });
        }
        if !q_is_nonneg(&budget.loss) {
            return Err(ProposerError::InvalidInput(
                "a budget's loss must be non-negative".to_owned(),
            ));
        }
        for k in 0..n {
            if q_gt(&budget.payout_floors[k], &budget.payout_caps[k]) {
                return Err(ProposerError::InvalidInput(
                    "a budget's payout_floor must not exceed payout_cap".to_owned(),
                ));
            }
        }
    }

    // Index all finite-depth ask and bid level variables.
    let mut ask_vars: Vec<(usize, usize, Q, Q)> = Vec::new(); // (inst, lvl, qty, buy_cost)
    let mut bid_vars: Vec<(usize, usize, Q, Q)> = Vec::new(); // (inst, lvl, qty, sell_receipt)
    let mut k: usize = 0;
    while k < n {
        let mut l: usize = 0;
        while l < books[k].asks.len() {
            let lvl = &books[k].asks[l];
            if lvl.qty.is_positive() {
                ask_vars.push((k, l, lvl.qty.clone(), lvl.effective_buy_cost()));
            }
            l += 1;
        }
        let mut l2: usize = 0;
        while l2 < books[k].bids.len() {
            let lvl = &books[k].bids[l2];
            if lvl.qty.is_positive() {
                bid_vars.push((k, l2, lvl.qty.clone(), lvl.effective_sell_receipt()));
            }
            l2 += 1;
        }
        k += 1;
    }

    let n_ask = ask_vars.len();
    let n_bid = bid_vars.len();
    let n_tail = tail_slope_constraints.len();

    // Sparse standard slack-form layout (`A_native x_native + I s = b`, `b >= 0`):
    //   0 .. n_ask                     : x^+ (ask fills)
    //   n_ask .. n_ask + n_bid         : x^- (bid fills)
    //   t_pos_col, t_neg_col           : free floor variable t = t^+ - t^-
    //   native .. native + total_rows  : identity slacks (s^+, s^-, u_w, v_r, z)
    // World and tail rows are negated relative to `sum Y x - t - u_w = 0` so their slacks enter
    // with `+1` and `b = 0`; the world/tail dual multipliers are therefore `-dual[row] >= 0`.
    let bid_start = n_ask;
    let t_pos_col = bid_start + n_bid;
    let t_neg_col = t_pos_col + 1;
    let native = t_neg_col + 1;
    let budget_rows: usize = usize::from(budget.is_some());
    let total_rows = n_ask + n_bid + w_count + n_tail + budget_rows;
    let total_cols = native + total_rows;

    let prior = cache.and_then(|owner| match owner.previous.try_lock() {
        Ok(mut slot) => slot.take(),
        Err(_) => None,
    });
    let visited = usize::from(prior.is_some());
    let matching = prior.filter(|old| old.same_program(books, world_payoffs, tail_slope_constraints, budget));
    let mut edits = 0;
    let (matrix, b, c, warm) = if let Some(old) = matching {
        let Retained {
            matrix,
            mut b,
            c,
            native: old_native,
            primal,
            dual,
            basic,
            ..
        } = *old;
        for (rhs, level) in b.iter_mut().zip(ask_vars.iter().chain(&bid_vars)) {
            if *rhs != level.2 {
                rhs.clone_from(&level.2);
                edits += 1;
            }
        }
        if let Some(limit) = budget {
            let row = &mut b[total_rows - 1];
            if *row != limit.loss {
                row.clone_from(&limit.loss);
                edits += 1;
            }
        }
        // An unchanged RHS, or a change to its sole positive level,
        // preserves every cold ratio tie by positive scaling. Otherwise
        // require a strictly non-degenerate basic face before retaining it.
        let warm = if edits == 0 {
            Some((primal, dual, basic))
        } else {
            let changed_direction = n_ask + n_bid != 1 || budget.is_some();
            let strict = changed_direction.then_some((t_pos_col, t_neg_col));
            rebind_slack_primal(&matrix, &b, &c, old_native, &basic, &dual, strict)?
                .map(|rebound| (rebound, dual, basic))
        };
        (matrix, b, c, warm)
    } else {
        let mut coefficients = Vec::new();
        let mut b: Vec<Q> = Vec::with_capacity(total_rows);

        // Ask capacity rows: x^+_i + s^+_i = q_i
        for (ai, var) in ask_vars.iter().enumerate() {
            coefficients.push(SparseCoefficient { row: ai, column: ai, value: Q::one() });
            coefficients.push(SparseCoefficient { row: ai, column: native + ai, value: Q::one() });
            b.push(var.2.clone());
        }
        // Bid capacity rows: x^-_i + s^-_i = q_i
        for (bi, var) in bid_vars.iter().enumerate() {
            let row = bid_start + bi;
            coefficients.push(SparseCoefficient { row, column: row, value: Q::one() });
            coefficients.push(SparseCoefficient { row, column: native + row, value: Q::one() });
            b.push(var.2.clone());
        }
        // Negated world payoff rows: -sum_k Y[w,k] (x^+ - x^-) + t^+ - t^- + u_w = 0
        let world_row_start = n_ask + n_bid;
        for (wi, payoffs) in world_payoffs.iter().enumerate() {
            let row = world_row_start + wi;
            for (ai2, var) in ask_vars.iter().enumerate() {
                if !payoffs[var.0].is_zero() {
                    coefficients.push(SparseCoefficient {
                        row,
                        column: ai2,
                        value: payoffs[var.0].neg(),
                    });
                }
            }
            for (bi2, var) in bid_vars.iter().enumerate() {
                if !payoffs[var.0].is_zero() {
                    coefficients.push(SparseCoefficient {
                        row,
                        column: bid_start + bi2,
                        value: payoffs[var.0].clone(),
                    });
                }
            }
            coefficients.push(SparseCoefficient { row, column: t_pos_col, value: Q::one() });
            coefficients.push(SparseCoefficient { row, column: t_neg_col, value: Q::one().neg() });
            coefficients.push(SparseCoefficient { row, column: native + row, value: Q::one() });
            b.push(Q::zero());
        }
        // Negated asymptotic tail slope rows: -sum_k S[r,k] (x^+ - x^-) + v_r = 0
        let tail_row_start = world_row_start + w_count;
        for (ti, slopes) in tail_slope_constraints.iter().enumerate() {
            let row = tail_row_start + ti;
            for (ai2, var) in ask_vars.iter().enumerate() {
                if !slopes[var.0].is_zero() {
                    coefficients.push(SparseCoefficient {
                        row,
                        column: ai2,
                        value: slopes[var.0].neg(),
                    });
                }
            }
            for (bi2, var) in bid_vars.iter().enumerate() {
                if !slopes[var.0].is_zero() {
                    coefficients.push(SparseCoefficient {
                        row,
                        column: bid_start + bi2,
                        value: slopes[var.0].clone(),
                    });
                }
            }
            coefficients.push(SparseCoefficient { row, column: native + row, value: Q::one() });
            b.push(Q::zero());
        }
        // Budget row: sum (c^+ - floor) x^+ + sum (cap - r^-) x^- + z = loss
        if let Some(budget) = budget {
            let row = tail_row_start + n_tail;
            for (ai5, var) in ask_vars.iter().enumerate() {
                let coeff = var.3.sub(&budget.payout_floors[var.0]);
                if !coeff.is_zero() {
                    coefficients.push(SparseCoefficient { row, column: ai5, value: coeff });
                }
            }
            for (bi5, var) in bid_vars.iter().enumerate() {
                let coeff = budget.payout_caps[var.0].sub(&var.3);
                if !coeff.is_zero() {
                    coefficients.push(SparseCoefficient {
                        row,
                        column: bid_start + bi5,
                        value: coeff,
                    });
                }
            }
            coefficients.push(SparseCoefficient { row, column: native + row, value: Q::one() });
            b.push(budget.loss.clone());
        }

        // Objective: minimize `sum c^+ x^+ - sum r^- x^- - t^+ + t^-` (= -surplus).
        let mut c = vec![Q::zero(); total_cols];
        for (ai3, var) in ask_vars.iter().enumerate() {
            c[ai3] = var.3.clone();
        }
        for (bi3, var) in bid_vars.iter().enumerate() {
            c[bid_start + bi3] = var.3.neg();
        }
        c[t_pos_col] = Q::one().neg();
        c[t_neg_col] = Q::one();

        let matrix = SparseMatrix {
            rows: total_rows,
            columns: total_cols,
            coefficients,
        };
        (matrix, b, c, None)
    };
    let reused = usize::from(warm.is_some());
    let (primal_vec, dual_vec, pivots, basis) = match warm {
        Some((primal, dual, basic)) => (primal, dual, 0usize, basic),
        None => {
            let (sol, basic) = solve_with_slack_basis_and_basis(&matrix, &b, &c, native)?;
            (sol.primal, sol.dual, sol.pivots, basic)
        }
    };

    // Reconstruct net weights and canonical one-sided fill plan.
    let mut weights = vec![Q::zero(); n];
    let mut ai4: usize = 0;
    while ai4 < n_ask {
        let inst = ask_vars[ai4].0;
        weights[inst] = weights[inst].add(&primal_vec[ai4]);
        ai4 += 1;
    }
    let mut bi4: usize = 0;
    while bi4 < n_bid {
        let inst = bid_vars[bi4].0;
        weights[inst] = weights[inst].sub(&primal_vec[bid_start + bi4]);
        bi4 += 1;
    }

    let mut fills: Vec<CanonicalLegFill> = Vec::new();
    let mut execution_cost = Q::zero();
    let mut k2: usize = 0;
    while k2 < n {
        let (leg_cost, leg_fills) = match books[k2].canonical_fill_cost(&weights[k2]) {
            Some(pair) => pair,
            None => {
                return Err(ProposerError::VerificationFailed(
                    "canonical fill exceeded available depth".to_owned(),
                ));
            }
        };
        execution_cost = execution_cost.add(&leg_cost);
        let is_buy = weights[k2].is_positive();
        for (lvl_idx, qty) in leg_fills {
            fills.push(CanonicalLegFill {
                instrument: k2,
                is_buy,
                level_index: lvl_idx,
                qty,
            });
        }
        k2 += 1;
    }

    // Exact worst-case payoff over all `world_payoffs`.
    let mut worst_world_payoff = q_dot(&world_payoffs[0], &weights)?;
    let mut w_idx: usize = 1;
    while w_idx < w_count {
        let pay = q_dot(&world_payoffs[w_idx], &weights)?;
        if q_lt(&pay, &worst_world_payoff) {
            worst_world_payoff = pay;
        }
        w_idx += 1;
    }
    let mut lower_bound = worst_world_payoff.sub(&execution_cost);
    // If non-convex `flat_ticket_fee` pushed worst-case budget risk over `budget.loss`, or turned
    // an otherwise gross-positive linear fill negative, scale/dominate cleanly so the primal
    // always satisfies exact budget & weak-duality invariants verified by `exact::certificate`.
    if let Some(b) = budget {
        let risk = b.risk_of(books, &fills);
        if q_gt(&risk, &b.loss) {
            let mut ticket_sum = Q::zero();
            let mut k_t: usize = 0;
            while k_t < n {
                if !weights[k_t].is_zero() {
                    ticket_sum = ticket_sum.add(&books[k_t].flat_ticket_fee);
                }
                k_t += 1;
            }
            let linear_risk = risk.sub(&ticket_sum);
            let avail_linear = b.loss.sub(&ticket_sum);
            if avail_linear.is_positive() && linear_risk.is_positive() {
                let scale = q_div(&avail_linear, &linear_risk)?;
                weights = weights.into_iter().map(|w| w.mul(&scale)).collect();
                fills.clear();
                execution_cost = Q::zero();
                let mut k_s: usize = 0;
                while k_s < n {
                    let (leg_cost, leg_fills) = match books[k_s].canonical_fill_cost(&weights[k_s])
                    {
                        Some(pair) => pair,
                        None => {
                            return Err(ProposerError::VerificationFailed(
                                "scaled canonical fill exceeded available depth".to_owned(),
                            ));
                        }
                    };
                    execution_cost = execution_cost.add(&leg_cost);
                    let is_buy = weights[k_s].is_positive();
                    for (lvl_idx, qty) in leg_fills {
                        fills.push(CanonicalLegFill {
                            instrument: k_s,
                            is_buy,
                            level_index: lvl_idx,
                            qty,
                        });
                    }
                    k_s += 1;
                }
                worst_world_payoff = q_dot(&world_payoffs[0], &weights)?;
                let mut ws: usize = 1;
                while ws < w_count {
                    let pay = q_dot(&world_payoffs[ws], &weights)?;
                    if q_lt(&pay, &worst_world_payoff) {
                        worst_world_payoff = pay;
                    }
                    ws += 1;
                }
                lower_bound = worst_world_payoff.sub(&execution_cost);
            } else {
                weights = vec![Q::zero(); n];
                fills.clear();
                execution_cost = Q::zero();
                worst_world_payoff = Q::zero();
                lower_bound = Q::zero();
            }
        }
    }
    if lower_bound.is_negative() {
        weights = vec![Q::zero(); n];
        fills.clear();
        execution_cost = Q::zero();
        worst_world_payoff = Q::zero();
        lower_bound = Q::zero();
    }

    // Extract sparse admissible world-mixture dual `gamma_w` from negated world rows (`-y_w >= 0`).
    let world_row_start = n_ask + n_bid;
    let tail_row_start = world_row_start + w_count;
    let mut support: Vec<(usize, Q)> = Vec::new();
    let mut shadow_prices = vec![Q::zero(); n];
    let mut wi2: usize = 0;
    while wi2 < w_count {
        let alpha = dual_vec[world_row_start + wi2].neg();
        if alpha.is_positive() {
            support.push((wi2, alpha.clone()));
            let mut inst: usize = 0;
            while inst < n {
                shadow_prices[inst] =
                    shadow_prices[inst].add(&alpha.mul(&world_payoffs[wi2][inst]));
                inst += 1;
            }
        }
        wi2 += 1;
    }
    // Include any non-zero dual multipliers on negated tail-slope rays (`-y_r >= 0`).
    let mut tail_multipliers: Vec<(usize, Q)> = Vec::new();
    let mut ti2: usize = 0;
    while ti2 < n_tail {
        let eta = dual_vec[tail_row_start + ti2].neg();
        if eta.is_positive() {
            tail_multipliers.push((ti2, eta.clone()));
            let mut inst: usize = 0;
            while inst < n {
                shadow_prices[inst] =
                    shadow_prices[inst].add(&eta.mul(&tail_slope_constraints[ti2][inst]));
                inst += 1;
            }
        }
        ti2 += 1;
    }

    // The budget row's dual `y_B` is at most zero, since its slack costs nothing (`A^T y <= c`), so
    // its multiplier is `-y_B`.
    let budget_multiplier = match budget {
        Some(_) => dual_vec[tail_row_start + n_tail].neg(),
        None => Q::zero(),
    };
    let mut upper_bound = match budget {
        Some(budget) => budget_multiplier.mul(&budget.loss),
        None => Q::zero(),
    };
    let mut k3: usize = 0;
    while k3 < n {
        let (floor, cap) = match budget {
            Some(budget) => (budget.payout_floors[k3].clone(), budget.payout_caps[k3].clone()),
            None => (Q::zero(), Q::zero()),
        };
        upper_bound = upper_bound.add(&books[k3].conjugate_at_bounds(
            &shadow_prices[k3],
            &budget_multiplier,
            &floor,
            &cap,
        ));
        k3 += 1;
    }

    let bracket = Tier1Bracket {
        primal: PrimalFillPlan {
            weights,
            fills,
            execution_cost,
            worst_world_payoff,
            lower_bound,
        },
        dual: DualWorldMixture {
            support,
            tail_multipliers,
            shadow_prices,
            budget_multiplier,
            upper_bound,
        },
        simplex_pivots: pivots,
    };
    verify_tier1_bracket(
        books,
        world_payoffs,
        tail_slope_constraints,
        budget,
        &bracket,
    )?;
    if let Some(owner) = cache {
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            eprintln!("basket_basis visited={visited} rhs_changed={edits} invalidated={} recomputed={} unchanged={reused} pivots={pivots}",
                visited - reused, 1 - reused);
        }
        let current = Box::new(Retained {
            books: books.to_vec(),
            worlds: world_payoffs.to_vec(),
            tails: tail_slope_constraints.to_vec(),
            budget: budget.cloned(),
            matrix,
            b,
            c,
            native,
            primal: primal_vec,
            dual: dual_vec,
            basic: basis,
        });
        if let Ok(mut slot) = owner.previous.try_lock() {
            *slot = Some(current);
        }
    }
    Ok(bracket)
}

/// Convert a proposer `Tier1Bracket` + books/budget into `#![no_std]` `exact::certificate` inputs
/// and return the raw kernel `Verdict<CheckedBracket>` (preserving `Refuted { witness_index, .. }`
/// for CEGIS loops and `latent` supervision).
pub fn check_tier1_bracket_verdict(
    books: &[InstrumentBook],
    world_payoffs: &[Vec<Q>],
    tail_slope_constraints: &[Vec<Q>],
    budget: Option<&Budget>,
    bracket: &Tier1Bracket,
) -> Verdict<CheckedBracket> {
    let cert_books: Vec<CertInstrumentBook> = books.iter().map(InstrumentBook::to_cert).collect();
    let cert_budget = match budget {
        Some(b) => Opt::Some {
            value: CertBudget {
                loss: b.loss.clone(),
                payout_floors: b.payout_floors.clone(),
                payout_caps: b.payout_caps.clone(),
            },
        },
        None => Opt::None,
    };
    let cert_bracket = CertTier1Bracket {
        primal: CertPrimal {
            weights: bracket.primal.weights.clone(),
            fills: bracket
                .primal
                .fills
                .iter()
                .map(|f| CertFill {
                    instrument: f.instrument,
                    is_buy: f.is_buy,
                    level_index: f.level_index,
                    qty: f.qty.clone(),
                })
                .collect(),
            execution_cost: bracket.primal.execution_cost.clone(),
            worst_world_payoff: bracket.primal.worst_world_payoff.clone(),
            lower_bound: bracket.primal.lower_bound.clone(),
        },
        dual: CertDual {
            support: bracket
                .dual
                .support
                .iter()
                .map(|(idx, w)| CertDualEntry {
                    index: *idx,
                    weight: w.clone(),
                })
                .collect(),
            tail_multipliers: bracket
                .dual
                .tail_multipliers
                .iter()
                .map(|(idx, w)| CertDualEntry {
                    index: *idx,
                    weight: w.clone(),
                })
                .collect(),
            shadow_prices: bracket.dual.shadow_prices.clone(),
            budget_multiplier: bracket.dual.budget_multiplier.clone(),
            upper_bound: bracket.dual.upper_bound.clone(),
        },
    };
    check_tier1_bracket(
        &cert_books,
        world_payoffs,
        tail_slope_constraints,
        &cert_budget,
        &cert_bracket,
    )
}

/// Independent `#![no_std]` `O(witness)` verifier delegating directly to `exact::certificate::check_tier1_bracket`.
pub fn verify_tier1_bracket(
    books: &[InstrumentBook],
    world_payoffs: &[Vec<Q>],
    tail_slope_constraints: &[Vec<Q>],
    budget: Option<&Budget>,
    bracket: &Tier1Bracket,
) -> Result<(), ProposerError> {
    let _checked = verdict_to_result(check_tier1_bracket_verdict(
        books,
        world_payoffs,
        tail_slope_constraints,
        budget,
        bracket,
    ))?;
    Ok(())
}

/// Independently verify executable lot-grid (`least_fill`) and `price_tick` conformance of `fills`
/// directly through `#![no_std]` `exact::certificate::check_executable_grid`.
pub fn verify_fills_grid(
    books: &[InstrumentBook],
    fills: &[CanonicalLegFill],
    least_fills: &[PosQ],
    price_ticks: &[PosQ],
) -> Result<(), ProposerError> {
    let cert_books: Vec<CertInstrumentBook> = books.iter().map(InstrumentBook::to_cert).collect();
    let cert_fills: Vec<CertFill> = fills
        .iter()
        .map(|f| CertFill {
            instrument: f.instrument,
            is_buy: f.is_buy,
            level_index: f.level_index,
            qty: f.qty.clone(),
        })
        .collect();
    let _ = verdict_to_result(check_executable_grid(
        &cert_books,
        &cert_fills,
        least_fills,
        price_ticks,
    ))?;
    Ok(())
}

/// Independently verify booked per-contract + flat ticket fees on `fills` against declarative
/// `exact::fees::FeeSchedule`s directly inside `#![no_std]` `exact::certificate`.
pub fn verify_fills_fee_schedules(
    books: &[InstrumentBook],
    fills: &[CanonicalLegFill],
    full_payouts: &[Q],
    schedules: &[Vec<FeeSchedule>],
) -> Result<(), ProposerError> {
    let cert_books: Vec<CertInstrumentBook> = books.iter().map(InstrumentBook::to_cert).collect();
    let cert_fills: Vec<CertFill> = fills
        .iter()
        .map(|f| CertFill {
            instrument: f.instrument,
            is_buy: f.is_buy,
            level_index: f.level_index,
            qty: f.qty.clone(),
        })
        .collect();
    let _ = verdict_to_result(check_fills_against_fee_schedules(
        &cert_books,
        &cert_fills,
        full_payouts,
        schedules,
    ))?;
    Ok(())
}

/// Outcome of one CEGIS refinement round against a global world oracle.
#[derive(Clone, PartialEq, Eq)]
pub enum CegisOutcome {
    Certified {
        bracket: Tier1Bracket,
        iterations: usize,
        working_worlds: usize,
    },
    PrunedNoArb {
        bracket: Tier1Bracket,
        iterations: usize,
        working_worlds: usize,
    },
    MaxIterationsReached {
        last_bracket: Tier1Bracket,
        iterations: usize,
    },
}

/// Run closed CEGIS counterexample refinement over `books` starting from initial working worlds
/// `initial_worlds`. On each iteration, `oracle(&weights)` returns `None` if no admissible world
/// has strictly lower payoff than `worst_world_payoff`, or `Some(counterexample_world_payoffs)`.
pub fn run_cegis_bracket<F>(
    books: &[InstrumentBook],
    initial_worlds: Vec<Vec<Q>>,
    tail_slope_constraints: &[Vec<Q>],
    budget: Option<&Budget>,
    max_iterations: usize,
    mut oracle: F,
) -> Result<CegisOutcome, ProposerError>
where
    F: FnMut(&[Q]) -> Result<Option<Vec<Q>>, ProposerError>,
{
    if initial_worlds.is_empty() {
        return Err(ProposerError::EmptyWorldSet);
    }
    let mut working = initial_worlds;
    let mut iter: usize = 0;
    loop {
        iter += 1;
        let bracket = solve_tier1_bracket(books, &working, tail_slope_constraints, budget)?;
        if bracket.is_provably_dead() {
            return Ok(CegisOutcome::PrunedNoArb {
                bracket,
                iterations: iter,
                working_worlds: working.len(),
            });
        }
        match oracle(&bracket.primal.weights)? {
            None => {
                return Ok(CegisOutcome::Certified {
                    bracket,
                    iterations: iter,
                    working_worlds: working.len(),
                });
            }
            Some(ce_world) => {
                // Route counterexample adjudication directly through `#![no_std]` `exact::certificate`
                // so CEGIS stops iff `exact::certificate` establishes the bracket on `working + ce_world`!
                let mut probe_worlds = working.clone();
                probe_worlds.push(ce_world.clone());
                match check_tier1_bracket_verdict(
                    books,
                    &probe_worlds,
                    tail_slope_constraints,
                    budget,
                    &bracket,
                ) {
                    Verdict::Established { .. } => {
                        return Ok(CegisOutcome::Certified {
                            bracket,
                            iterations: iter,
                            working_worlds: working.len(),
                        });
                    }
                    Verdict::Refuted {
                        kind: WitnessKind::WorldPayoff,
                        ..
                    } => {
                        working.push(ce_world);
                    }
                    other @ Verdict::Refuted { .. } | other @ Verdict::Rejected { .. } => {
                        let _ = verdict_to_result(other)?;
                    }
                }
                if iter >= max_iterations {
                    let final_bracket =
                        solve_tier1_bracket(books, &working, tail_slope_constraints, budget)?;
                    return Ok(CegisOutcome::MaxIterationsReached {
                        last_bracket: final_bracket,
                        iterations: iter,
                    });
                }
            }
        }
    }
}

// =================================================================================================
// Wave 3A Dated Calendar-Arbitrage Funding (`DynamicFiltration.lean::dated_calendar_funded_npv_sound`)
// =================================================================================================

/// Exact certified dated calendar-arbitrage witness for nested events `E_1 => E_2` settling at
/// `T_1 < T_2` under 100% zero-yield collateral and state-contingent reinvestment `R_12(omega)`.
#[derive(Clone, PartialEq, Eq)]
pub struct DatedCalendarWitness {
    /// Exact early NO1 ratio `n = 1 / inf_{E2=0} R_12(omega)` per unit of late YES2 (`y = 1`).
    pub early_no1_ratio: Q,
    /// Total initial cash cost per `$1` terminal floor (`n * c_no1 + c_yes2`).
    pub funded_cost_per_unit: Q,
    /// Exact certified funded NPV per unit (`d_02 - funded_cost_per_unit > 0`).
    pub certified_funded_npv: Q,
}

/// **Dated Calendar-Arbitrage Funding (`docs/mathematics.md` Wave 3A):**
/// Under nested events `E_1 => E_2`, early NO1 collateral `c_no1 = 1 - b_1`, late YES2 ask
/// `c_yes2 = a_2`, discount factor `d_02`, and worst-case state-contingent reinvestment
/// `min_reinvest_e2_zero = inf_{omega: E_2(omega)=0} R_12(omega) > 0`:
/// sets `y = 1`, `n = 1 / min_reinvest_e2_zero`, certifying `n * R_12 * 1_{E1^c} + 1_{E2} >= 1`
/// across ALL outcomes and positive funded NPV whenever `n * c_no1 + c_yes2 < d_02`.
pub fn certify_dated_calendar_arb(
    c_no1: &Q,
    c_yes2: &Q,
    d_02: &PosQ,
    min_reinvest_e2_zero: &PosQ,
) -> Result<Option<DatedCalendarWitness>, ProposerError> {
    if !q_is_nonneg(c_no1) || !q_is_nonneg(c_yes2) {
        return Err(ProposerError::InvalidInput(
            "calendar collateral outlays must be non-negative".to_owned(),
        ));
    }
    let d_q = d_02.to_q();
    let r_q = min_reinvest_e2_zero.to_q();
    let n_ratio = min_reinvest_e2_zero.reciprocal().to_q();
    let cost = n_ratio.mul(c_no1).add(c_yes2);
    let npv = d_q.sub(&cost);
    if !npv.is_positive() {
        return Ok(None);
    }
    // Independently certify the exact dated-calendar payoff & NPV bracket strictly inside
    // `#![no_std]` `exact::certificate::check_tier1_bracket` across all three admissible worlds
    // under `E_1 => E_2`: `(E1=1, E2=1)`, `(E1=0, E2=1)`, and `(E1=0, E2=0)`.
    let books = vec![
        CertInstrumentBook {
            asks: vec![CertBookLevel {
                price: c_no1.clone(),
                qty: n_ratio.clone(),
                max_fee_per_ct: Q::zero(),
            }],
            bids: Vec::new(),
            flat_ticket_fee: Q::zero(),
        },
        CertInstrumentBook {
            asks: vec![CertBookLevel {
                price: c_yes2.clone(),
                qty: Q::one(),
                max_fee_per_ct: Q::zero(),
            }],
            bids: Vec::new(),
            flat_ticket_fee: Q::zero(),
        },
    ];
    let d_r = d_q.mul(&r_q);
    let world_payoffs = vec![
        vec![Q::zero(), d_q.clone()],
        vec![d_r.clone(), d_q.clone()],
        vec![d_r.clone(), Q::zero()],
    ];
    let half_npv = npv.over(Sign::Pos, &PosQ::whole(pos_mag_two()));
    let s0 = n_ratio.mul(c_no1);
    let alpha_2 = q_div(&s0.add(&half_npv), &d_q)?;
    let alpha_0 = q_div(&c_yes2.add(&half_npv), &d_q)?;
    let p0 = alpha_2.mul(&d_r);
    let p1 = alpha_0.mul(&d_q);
    let cert = CertTier1Bracket {
        primal: CertPrimal {
            weights: vec![n_ratio.clone(), Q::one()],
            fills: vec![
                CertFill {
                    instrument: 0,
                    is_buy: true,
                    level_index: 0,
                    qty: n_ratio.clone(),
                },
                CertFill {
                    instrument: 1,
                    is_buy: true,
                    level_index: 0,
                    qty: Q::one(),
                },
            ],
            execution_cost: cost.clone(),
            worst_world_payoff: d_q,
            lower_bound: npv.clone(),
        },
        dual: CertDual {
            support: vec![
                CertDualEntry {
                    index: 0,
                    weight: alpha_0,
                },
                CertDualEntry {
                    index: 2,
                    weight: alpha_2,
                },
            ],
            tail_multipliers: Vec::new(),
            shadow_prices: vec![p0, p1],
            budget_multiplier: Q::zero(),
            upper_bound: npv.clone(),
        },
    };
    let checked = verdict_to_result(check_tier1_bracket(
        &books,
        &world_payoffs,
        &[],
        &Opt::None,
        &cert,
    ))?;
    Ok(Some(DatedCalendarWitness {
        early_no1_ratio: n_ratio,
        funded_cost_per_unit: cost,
        certified_funded_npv: checked.lower_bound,
    }))
}

// =================================================================================================
// Wave 3B Model-Free Option-Chain Expected Shortfall Bound (`CrossAssetRisk.lean`)
// =================================================================================================

/// One traded put strike and forward put price `(K_m, P^fwd(K_m))` in an option strip.
#[derive(Clone, PartialEq, Eq)]
pub struct PutStripQuote {
    pub strike: Q,
    pub forward_put_price: Q,
}

/// Exact model-free option-strip Expected Shortfall upper bound over ALL physical laws `P` and
/// pricing laws `Q` satisfying `||dP/dQ||_infty <= rn_ceiling` (`docs/mathematics.md` Wave 3B):
/// `ES_beta(S_0 - S_T; P) <= min_m { (S_0 - K_m) + (rn_ceiling / beta) * P^fwd(K_m) }`.
#[derive(Clone, PartialEq, Eq)]
pub struct ModelFreeEsBound {
    pub optimal_strike_index: usize,
    pub optimal_strike: Q,
    pub upper_bound: Q,
}

pub fn model_free_put_strip_es_bound(
    spot_s0: &Q,
    rn_ceiling_lambda: &PosQ,
    tail_beta: &PosQ,
    puts: &[PutStripQuote],
) -> Result<ModelFreeEsBound, ProposerError> {
    if puts.is_empty() {
        return Err(ProposerError::InvalidInput(
            "put strip must contain at least one strike".to_owned(),
        ));
    }
    if q_gt(&tail_beta.to_q(), &Q::one()) {
        return Err(ProposerError::InvalidInput(
            "tail level beta must lie in (0, 1]".to_owned(),
        ));
    }
    let ratio = q_div(&rn_ceiling_lambda.to_q(), &tail_beta.to_q())?;
    let mut candidates: Vec<Q> = Vec::with_capacity(puts.len());
    let mut best_idx: usize = 0;
    for (idx, put) in puts.iter().enumerate() {
        if !q_is_nonneg(&put.forward_put_price) {
            return Err(ProposerError::InvalidInput(
                "forward put price must be non-negative".to_owned(),
            ));
        }
        let cand = spot_s0
            .sub(&put.strike)
            .add(&ratio.mul(&put.forward_put_price));
        if idx == 0 || q_lt(&cand, &candidates[best_idx]) {
            best_idx = idx;
        }
        candidates.push(cand);
    }
    // Certify BOTH (1) the exact minimum across the put strip via `#![no_std]`
    // `check_multi_basis_payoff_infimum(DiscreteWorlds)` AND (2) the pointwise super-replication
    // residual `[(S_0 - K*) + max(0, K* - S_T)] - (S_0 - S_T) >= 0` over ALL `S_T in Q` via
    // `#![no_std]` `check_piecewise_infimum_on_domain(FullLine)`!
    let k_star = &puts[best_idx].strike;
    let residual_piece = CertAffinePiece {
        start_knot: k_star.clone(),
        at_knot: Q::zero(),
        right_limit: Q::zero(),
        slope: Q::one(),
    };
    let residual_inf = verdict_to_result(check_piecewise_infimum_on_domain(
        UnderlyingDomain::FullLine,
        &Opt::Some { value: Q::zero() },
        &Opt::Some { value: Q::zero() },
        &[residual_piece],
    ))?;
    if residual_inf.is_negative() {
        return Err(ProposerError::VerificationFailed(
            "put strip super-replication residual negative".to_owned(),
        ));
    }
    let certified_min = verdict_to_result(check_multi_basis_payoff_infimum(&[
        CertPayoffBasis::DiscreteWorlds {
            payoffs: candidates,
        },
    ]))?;
    Ok(ModelFreeEsBound {
        optimal_strike_index: best_idx,
        optimal_strike: puts[best_idx].strike.clone(),
        upper_bound: certified_min,
    })
}

#[cfg(test)]
mod basket_tests {
    use super::*;

    #[test]
    fn equal_capacity_rebind_recovers_the_cold_dual() {
        // KXETH15M-26DEC112230-30 in desk/src/outcome/eth_leg.json.
        // Use the recorded .37 ask and the two displayed sizes on a
        // controlled complementary pair to put its caps exactly on a tie.
        let ask = |qty| InstrumentBook::new(vec![BookLevel::new(
            crate::qmath::q_ratio_u64(37, 100).unwrap(), Q::from_u64(qty), Q::zero(),
        ).unwrap()], vec![]);
        let worlds = vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]];
        let cache = BracketBasis::default();
        cache.solve(&[ask(1099), ask(299)], &worlds, &[], None).unwrap();
        let tied = [ask(299), ask(299)];
        let cold = solve_tier1_bracket(&tied, &worlds, &[], None).unwrap();
        let rebound = cache.solve(&tied, &worlds, &[], None).unwrap();
        assert!(cold.is_certified_surplus() && rebound == cold);
        let same = cache.solve(&tied, &worlds, &[], None).unwrap();
        assert!(same.primal == cold.primal && same.dual == cold.dual);
        assert_eq!(same.simplex_pivots, 0);
    }

    #[test]
    fn quantity_reuses_the_certified_face_until_the_other_side_binds() {
        let basis = BracketBasis::default();
        let worlds = vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]];
        let ask = |price, qty| InstrumentBook::new(vec![BookLevel::new(
            crate::qmath::q_ratio_u64(price, 100).unwrap(), Q::from_u64(qty), Q::zero(),
        ).unwrap()], vec![]);
        let compare = |books: &[InstrumentBook], rows: &[Vec<Q>]| {
            let warm = basis.solve(books, rows, &[], None).unwrap();
            let cold = solve_tier1_bracket(books, rows, &[], None).unwrap();
            assert!(warm.primal == cold.primal && warm.dual == cold.dual);
            warm.simplex_pivots
        };
        assert!(compare(&[ask(40, 4), ask(30, 7)], &worlds) > 0);
        assert_eq!(compare(&[ask(40, 5), ask(30, 7)], &worlds), 0);
        assert!(compare(&[ask(40, 8), ask(30, 7)], &worlds) > 0);
        assert!(compare(&[ask(41, 8), ask(30, 7)], &worlds) > 0);
        let reversed = vec![worlds[1].clone(), worlds[0].clone()];
        assert!(compare(&[ask(41, 8), ask(30, 7)], &reversed) > 0);
        assert!(compare(&[ask(41, 8), ask(30, 0)], &reversed) > 0);
    }

    #[test]
    fn large_multi_claim_bracket_solves_sparse_subsecond_and_reuses_compact_basis() {
        // Live-shaped multi-claim S1 scope (40 claims, 120 levels, 512 worlds) that previously
        // allocated a giant dense `Vec<Vec<Q>>` + `M x M` `b_inv` in `BracketBasis`.
        let n = 40usize;
        let worlds_n = 512usize;
        let mut books = Vec::with_capacity(n);
        for k in 0..n {
            let mut asks = Vec::new();
            for lvl in 0..3usize {
                let p = 52u64 + u64::try_from((k + lvl * 5) % 40).unwrap();
                asks.push(
                    BookLevel::new(
                        crate::qmath::q_ratio_u64(p, 100).unwrap(),
                        Q::from_u64(10 + u64::try_from(lvl * 5).unwrap()),
                        crate::qmath::q_ratio_u64(7, 1000).unwrap(),
                    )
                    .unwrap(),
                );
            }
            books.push(InstrumentBook::new(asks, Vec::new()));
        }
        let mut worlds = Vec::with_capacity(worlds_n);
        for w in 0..worlds_n {
            let mut row = Vec::with_capacity(n);
            for k in 0..n {
                // Sparse binary threshold/event payoffs matching live multi-claim S1 ladders.
                let pays = ((w + k) % 13) == 0;
                row.push(if pays { Q::one() } else { Q::zero() });
            }
            worlds.push(row);
        }
        let basis = BracketBasis::default();
        let started = std::time::Instant::now();
        let first = basis
            .solve(&books, &worlds, &[], None)
            .expect("sparse bracket solve");
        let elapsed = started.elapsed();
        assert!(
            elapsed < std::time::Duration::from_secs(2),
            "40-book 120-level 512-world sparse bracket took {elapsed:?}"
        );
        assert!(!first.is_certified_surplus());
        let second = basis
            .solve(&books, &worlds, &[], None)
            .expect("warm sparse bracket reuse");
        assert_eq!(second.simplex_pivots, 0);
        assert!(second.primal == first.primal && second.dual == first.dual);
    }
}
