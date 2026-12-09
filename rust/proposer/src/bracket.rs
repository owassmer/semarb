//! Engine 1b: Finite-depth L2 execution cost `C_B(w)`, Tier-1 primal-dual brackets `[L, U]`,
//! canonical one-sided fills, and closed CEGIS counterexample refinement over `exact::num::Q`.

use exact::amount::{Inputs, ScalarExpr};
use exact::num::{PosQ, Q};

use crate::qmath::{q_div, q_dot, q_ge, q_gt, q_is_nonneg, q_le, q_lt, q_sum, ProposerError};
use crate::simplex::{solve_standard_form, verify_lp_solution, LpSolution, StandardFormLp};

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

    /// Convex conjugate of the cost on this instrument at shadow price `p`, with a budget's
    /// multiplier `lambda` charging each level the most it can lose (`cap` is the most the
    /// instrument can pay): a buy can lose what it costs, `c_l^+`, and a sell can lose `cap - r_l^-`.
    /// `max(0, sum_l q_l^ask * max(0, p - c_l^+ - lambda c_l^+)
    ///        + sum_l q_l^bid * max(0, r_l^- - p - lambda (cap - r_l^-)) - flat_ticket_fee)`.
    /// With `lambda` zero it is `C_B^*(p) = sup_w (p * w - C_B(w))`, whatever `cap` is.
    pub fn conjugate_at(&self, p: &Q, lambda: &Q, cap: &Q) -> Q {
        let mut acc = Q::zero();
        for ask in &self.asks {
            let cost = ask.effective_buy_cost();
            let margin = p.sub(&cost).sub(&lambda.mul(&cost));
            if margin.is_positive() {
                acc = acc.add(&ask.qty.mul(&margin));
            }
        }
        for bid in &self.bids {
            let receipt = bid.effective_sell_receipt();
            let margin = receipt.sub(p).sub(&lambda.mul(&cap.sub(&receipt)));
            if margin.is_positive() {
                acc = acc.add(&bid.qty.mul(&margin));
            }
        }
        Q::zero().max(&acc.sub(&self.flat_ticket_fee))
    }
}

/// The most a plan may lose in the worst world the terms allow, where each instrument pays anything
/// from nothing up to its cap (`payout_caps`, one per instrument): a review that sets payouts, or a
/// void, as much as an ordinary settlement. A buy can lose what it costs, its price and fee; a sell
/// can lose its instrument's cap less what it receives. `loss` is the room a plan is sized to.
#[derive(Clone, PartialEq, Eq)]
pub struct Budget {
    pub loss: Q,
    pub payout_caps: Vec<Q>,
}

impl Budget {
    /// The most a plan's fills can lose, by the levels they take.
    pub fn risk_of(&self, books: &[InstrumentBook], fills: &[CanonicalLegFill]) -> Q {
        let mut risk = Q::zero();
        for fill in fills {
            let book = &books[fill.instrument];
            let per = if fill.is_buy {
                book.asks[fill.level_index].effective_buy_cost()
            } else {
                self.payout_caps[fill.instrument]
                    .sub(&book.bids[fill.level_index].effective_sell_receipt())
            };
            risk = risk.add(&fill.qty.mul(&per));
        }
        risk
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
        if budget.payout_caps.len() != n {
            return Err(ProposerError::DimensionMismatch {
                expected: n,
                actual: budget.payout_caps.len(),
            });
        }
        if !q_is_nonneg(&budget.loss) || !budget.payout_caps.iter().all(q_is_nonneg) {
            return Err(ProposerError::InvalidInput(
                "a budget's loss and every payout cap must be non-negative".to_owned(),
            ));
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

    // Column layout:
    //   0 .. n_ask                     : x^+ (ask fills)
    //   n_ask .. n_ask + n_bid         : x^- (bid fills)
    //   .. + n_ask                     : s^+ (ask cap slacks)
    //   .. + n_bid                     : s^- (bid cap slacks)
    //   t_pos_col, t_neg_col           : free floor variable t = t^+ - t^-
    //   u_start .. u_start + w_count   : world surplus slacks u_w >= 0
    //   v_start .. v_start + n_tail    : tail slope slacks v_r >= 0
    //   z_col                          : the budget's slack z >= 0, where a budget is given
    let bid_start = n_ask;
    let s_ask_start = bid_start + n_bid;
    let s_bid_start = s_ask_start + n_ask;
    let t_pos_col = s_bid_start + n_bid;
    let t_neg_col = t_pos_col + 1;
    let u_start = t_neg_col + 1;
    let v_start = u_start + w_count;
    let z_col = v_start + n_tail;
    let budget_rows: usize = if budget.is_some() { 1 } else { 0 };
    let total_cols = z_col + budget_rows;

    let total_rows = n_ask + n_bid + w_count + n_tail + budget_rows;
    let mut a: Vec<Vec<Q>> = Vec::with_capacity(total_rows);
    let mut b: Vec<Q> = Vec::with_capacity(total_rows);

    // Ask capacity rows: x^+_i + s^+_i = q_i
    let mut ai: usize = 0;
    while ai < n_ask {
        let mut row = vec![Q::zero(); total_cols];
        row[ai] = Q::one();
        row[s_ask_start + ai] = Q::one();
        a.push(row);
        b.push(ask_vars[ai].2.clone());
        ai += 1;
    }
    // Bid capacity rows: x^-_i + s^-_i = q_i
    let mut bi: usize = 0;
    while bi < n_bid {
        let mut row = vec![Q::zero(); total_cols];
        row[bid_start + bi] = Q::one();
        row[s_bid_start + bi] = Q::one();
        a.push(row);
        b.push(bid_vars[bi].2.clone());
        bi += 1;
    }
    // World payoff rows: sum_k Y[w, k] * (sum x^+ - sum x^-) - t^+ + t^- - u_w = 0
    let mut wi: usize = 0;
    while wi < w_count {
        let mut row = vec![Q::zero(); total_cols];
        let mut ai2: usize = 0;
        while ai2 < n_ask {
            let inst = ask_vars[ai2].0;
            row[ai2] = world_payoffs[wi][inst].clone();
            ai2 += 1;
        }
        let mut bi2: usize = 0;
        while bi2 < n_bid {
            let inst = bid_vars[bi2].0;
            row[bid_start + bi2] = world_payoffs[wi][inst].neg();
            bi2 += 1;
        }
        row[t_pos_col] = Q::one().neg();
        row[t_neg_col] = Q::one();
        row[u_start + wi] = Q::one().neg();
        a.push(row);
        b.push(Q::zero());
        wi += 1;
    }
    // Asymptotic tail slope rows: sum_k S[r, k] * (sum x^+ - sum x^-) - v_r = 0
    let mut ti: usize = 0;
    while ti < n_tail {
        let mut row = vec![Q::zero(); total_cols];
        let mut ai2: usize = 0;
        while ai2 < n_ask {
            let inst = ask_vars[ai2].0;
            row[ai2] = tail_slope_constraints[ti][inst].clone();
            ai2 += 1;
        }
        let mut bi2: usize = 0;
        while bi2 < n_bid {
            let inst = bid_vars[bi2].0;
            row[bid_start + bi2] = tail_slope_constraints[ti][inst].neg();
            bi2 += 1;
        }
        row[v_start + ti] = Q::one().neg();
        a.push(row);
        b.push(Q::zero());
        ti += 1;
    }
    // The budget row: sum c^+ x^+ + sum (cap - r^-) x^- + z = loss, the worst loss within it.
    if let Some(budget) = budget {
        let mut row = vec![Q::zero(); total_cols];
        for (ai5, var) in ask_vars.iter().enumerate() {
            row[ai5] = var.3.clone();
        }
        for (bi5, var) in bid_vars.iter().enumerate() {
            row[bid_start + bi5] = budget.payout_caps[var.0].sub(&var.3);
        }
        row[z_col] = Q::one();
        a.push(row);
        b.push(budget.loss.clone());
    }

    // Objective: minimize `sum c^+ x^+ - sum r^- x^- - t^+ + t^-` (= -surplus).
    let mut c = vec![Q::zero(); total_cols];
    let mut ai3: usize = 0;
    while ai3 < n_ask {
        c[ai3] = ask_vars[ai3].3.clone();
        ai3 += 1;
    }
    let mut bi3: usize = 0;
    while bi3 < n_bid {
        c[bid_start + bi3] = bid_vars[bi3].3.neg();
        bi3 += 1;
    }
    c[t_pos_col] = Q::one().neg();
    c[t_neg_col] = Q::one();

    let lp = StandardFormLp::build(a, b, c)?;
    let sol = solve_standard_form(&lp)?;
    verify_lp_solution(&lp, &sol)?;

    let (primal_vec, dual_vec, pivots) = match sol {
        LpSolution::Optimal {
            primal,
            dual,
            objective: _,
            basis: _,
            pivots,
        } => (primal, dual, pivots),
        LpSolution::Infeasible {
            farkas_ray: _,
            from_structural_reduction: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => {
            return Err(ProposerError::VerificationFailed(
                "finite-depth bracket LP must always be feasible (w=0) and bounded".to_owned(),
            ));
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
    // If non-convex `flat_ticket_fee` turned an otherwise gross-positive linear fill negative,
    // dominate strictly with the zero-trade primal (`w = 0, L = 0`) so `0 <= L <= U` holds.
    if lower_bound.is_negative() {
        weights = vec![Q::zero(); n];
        fills.clear();
        execution_cost = Q::zero();
        worst_world_payoff = Q::zero();
        lower_bound = Q::zero();
    }

    // Extract sparse admissible world-mixture dual `gamma_w` from world rows `n_ask + n_bid ..`.
    let world_row_start = n_ask + n_bid;
    let tail_row_start = world_row_start + w_count;
    let mut support: Vec<(usize, Q)> = Vec::new();
    let mut shadow_prices = vec![Q::zero(); n];
    let mut wi2: usize = 0;
    while wi2 < w_count {
        let alpha = &dual_vec[world_row_start + wi2];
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
    // Include any non-zero dual multipliers on tail-slope rays (conic dual term `sum_r eta_r s_r`).
    let mut tail_multipliers: Vec<(usize, Q)> = Vec::new();
    let mut ti2: usize = 0;
    while ti2 < n_tail {
        let eta = &dual_vec[tail_row_start + ti2];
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
        let cap = match budget {
            Some(budget) => budget.payout_caps[k3].clone(),
            None => Q::zero(),
        };
        upper_bound =
            upper_bound.add(&books[k3].conjugate_at(&shadow_prices[k3], &budget_multiplier, &cap));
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
    Ok(bracket)
}

/// Independent `#![no_std]`-equivalent `O(witness)` verifier for a `Tier1Bracket` directly in `exact::num::Q`.
/// Checks:
/// 1. `world_payoffs` is inhabited (`!is_empty()`);
/// 2. Primal canonical fills fit book depth, match net `weights`, and produce exact `execution_cost`;
/// 3. `worst_world_payoff <= w^T Y_w` for every world `w` and `w^T s >= 0` for every tail slope;
/// 4. `lower_bound == worst_world_payoff - execution_cost`;
/// 5. Dual support weights are strictly positive, sum to `1`, and `upper_bound >= lower_bound`
///    equals `lambda * loss + sum_k C_k^*(shadow_prices[k]; lambda)`;
/// 6. Where a budget is given, the fills' worst loss is within it and `lambda >= 0`; where none is,
///    `lambda` is zero.
pub fn verify_tier1_bracket(
    books: &[InstrumentBook],
    world_payoffs: &[Vec<Q>],
    tail_slope_constraints: &[Vec<Q>],
    budget: Option<&Budget>,
    bracket: &Tier1Bracket,
) -> Result<(), ProposerError> {
    let n = books.len();
    if world_payoffs.is_empty() {
        return Err(ProposerError::EmptyWorldSet);
    }
    if bracket.primal.weights.len() != n || bracket.dual.shadow_prices.len() != n {
        return Err(ProposerError::DimensionMismatch {
            expected: n,
            actual: bracket.primal.weights.len(),
        });
    }

    // 1. Verify primal fill plan matches weights, respects finite depth, and reproduces exact cost
    //    (including non-convex flat ticket fee on every active instrument with `w_k != 0`).
    let mut net_from_fills = vec![Q::zero(); n];
    let mut cost_from_fills = Q::zero();
    let mut used_ask: Vec<Vec<Q>> = books
        .iter()
        .map(|bk| vec![Q::zero(); bk.asks.len()])
        .collect();
    let mut used_bid: Vec<Vec<Q>> = books
        .iter()
        .map(|bk| vec![Q::zero(); bk.bids.len()])
        .collect();

    for f in &bracket.primal.fills {
        if f.instrument >= n || !q_is_nonneg(&f.qty) {
            return Err(ProposerError::VerificationFailed(
                "invalid fill instrument or negative quantity".to_owned(),
            ));
        }
        if f.is_buy {
            if f.level_index >= books[f.instrument].asks.len() {
                return Err(ProposerError::VerificationFailed(
                    "ask level index out of bounds".to_owned(),
                ));
            }
            used_ask[f.instrument][f.level_index] =
                used_ask[f.instrument][f.level_index].add(&f.qty);
            if q_gt(
                &used_ask[f.instrument][f.level_index],
                &books[f.instrument].asks[f.level_index].qty,
            ) {
                return Err(ProposerError::VerificationFailed(
                    "ask fill exceeds resting depth".to_owned(),
                ));
            }
            net_from_fills[f.instrument] = net_from_fills[f.instrument].add(&f.qty);
            cost_from_fills = cost_from_fills.add(
                &f.qty
                    .mul(&books[f.instrument].asks[f.level_index].effective_buy_cost()),
            );
        } else {
            if f.level_index >= books[f.instrument].bids.len() {
                return Err(ProposerError::VerificationFailed(
                    "bid level index out of bounds".to_owned(),
                ));
            }
            used_bid[f.instrument][f.level_index] =
                used_bid[f.instrument][f.level_index].add(&f.qty);
            if q_gt(
                &used_bid[f.instrument][f.level_index],
                &books[f.instrument].bids[f.level_index].qty,
            ) {
                return Err(ProposerError::VerificationFailed(
                    "bid fill exceeds resting depth".to_owned(),
                ));
            }
            net_from_fills[f.instrument] = net_from_fills[f.instrument].sub(&f.qty);
            cost_from_fills = cost_from_fills.sub(
                &f.qty
                    .mul(&books[f.instrument].bids[f.level_index].effective_sell_receipt()),
            );
        }
    }
    let mut inst_k: usize = 0;
    while inst_k < n {
        if !net_from_fills[inst_k].is_zero() {
            cost_from_fills = cost_from_fills.add(&books[inst_k].flat_ticket_fee);
        }
        inst_k += 1;
    }
    if net_from_fills != bracket.primal.weights {
        return Err(ProposerError::VerificationFailed(
            "fills do not sum to declared net weights".to_owned(),
        ));
    }
    if cost_from_fills != bracket.primal.execution_cost {
        return Err(ProposerError::VerificationFailed(
            "declared execution cost disagrees with fills".to_owned(),
        ));
    }

    // 2. Verify worst-case world payoff and tail-slope non-negativity.
    for row in world_payoffs {
        let pay = q_dot(row, &bracket.primal.weights)?;
        if q_lt(&pay, &bracket.primal.worst_world_payoff) {
            return Err(ProposerError::VerificationFailed(
                "primal worst_world_payoff overstated against admissible world".to_owned(),
            ));
        }
    }
    for slope in tail_slope_constraints {
        let s = q_dot(slope, &bracket.primal.weights)?;
        if s.is_negative() {
            return Err(ProposerError::VerificationFailed(
                "portfolio has negative right-tail slope".to_owned(),
            ));
        }
    }
    if bracket.primal.lower_bound
        != bracket
            .primal
            .worst_world_payoff
            .sub(&bracket.primal.execution_cost)
    {
        return Err(ProposerError::VerificationFailed(
            "lower_bound != worst_world_payoff - execution_cost".to_owned(),
        ));
    }

    // 3. Verify dual world-mixture probabilities sum to 1, verify `shadow_prices` is genuinely
    //    generated by `sum_w alpha_w * Y[w] + sum_r eta_r * S[r]`, and verify `L <= U`.
    let mut probs: Vec<Q> = Vec::with_capacity(bracket.dual.support.len());
    let mut expected_shadow = vec![Q::zero(); n];
    for (w_idx, alpha) in &bracket.dual.support {
        if *w_idx >= world_payoffs.len() || !alpha.is_positive() {
            return Err(ProposerError::VerificationFailed(
                "invalid dual world index or non-positive weight".to_owned(),
            ));
        }
        probs.push(alpha.clone());
        let mut inst: usize = 0;
        while inst < n {
            expected_shadow[inst] =
                expected_shadow[inst].add(&alpha.mul(&world_payoffs[*w_idx][inst]));
            inst += 1;
        }
    }
    if q_sum(&probs) != Q::one() {
        return Err(ProposerError::VerificationFailed(
            "dual world-mixture weights do not sum to 1".to_owned(),
        ));
    }
    for (t_idx, eta) in &bracket.dual.tail_multipliers {
        if *t_idx >= tail_slope_constraints.len() || !eta.is_positive() {
            return Err(ProposerError::VerificationFailed(
                "invalid dual tail-slope index or non-positive multiplier".to_owned(),
            ));
        }
        let mut inst: usize = 0;
        while inst < n {
            expected_shadow[inst] =
                expected_shadow[inst].add(&eta.mul(&tail_slope_constraints[*t_idx][inst]));
            inst += 1;
        }
    }
    if expected_shadow != bracket.dual.shadow_prices {
        return Err(ProposerError::VerificationFailed(
            "dual shadow_prices does not match mixture over admissible worlds and tail rays"
                .to_owned(),
        ));
    }
    let lambda = &bracket.dual.budget_multiplier;
    let mut conj_sum = match budget {
        Some(budget) => {
            if budget.payout_caps.len() != n {
                return Err(ProposerError::DimensionMismatch {
                    expected: n,
                    actual: budget.payout_caps.len(),
                });
            }
            if !q_is_nonneg(lambda) {
                return Err(ProposerError::VerificationFailed(
                    "the budget's multiplier is negative".to_owned(),
                ));
            }
            if q_gt(&budget.risk_of(books, &bracket.primal.fills), &budget.loss) {
                return Err(ProposerError::VerificationFailed(
                    "the fills can lose more than the budget".to_owned(),
                ));
            }
            lambda.mul(&budget.loss)
        }
        None => {
            if !lambda.is_zero() {
                return Err(ProposerError::VerificationFailed(
                    "a budget multiplier where no budget was given".to_owned(),
                ));
            }
            Q::zero()
        }
    };
    let mut k: usize = 0;
    while k < n {
        let cap = match budget {
            Some(budget) => budget.payout_caps[k].clone(),
            None => Q::zero(),
        };
        conj_sum =
            conj_sum.add(&books[k].conjugate_at(&bracket.dual.shadow_prices[k], lambda, &cap));
        k += 1;
    }
    if conj_sum != bracket.dual.upper_bound {
        return Err(ProposerError::VerificationFailed(
            "dual upper_bound != lambda * loss + sum C_k^*(p; lambda)".to_owned(),
        ));
    }
    if !q_le(&bracket.primal.lower_bound, &bracket.dual.upper_bound) {
        return Err(ProposerError::VerificationFailed(
            "weak duality violated: L > U".to_owned(),
        ));
    }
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
                let ce_pay = q_dot(&ce_world, &bracket.primal.weights)?;
                if q_ge(&ce_pay, &bracket.primal.worst_world_payoff) {
                    return Ok(CegisOutcome::Certified {
                        bracket,
                        iterations: iter,
                        working_worlds: working.len(),
                    });
                }
                working.push(ce_world);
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
    let n_ratio = min_reinvest_e2_zero.reciprocal().to_q();
    let cost = n_ratio.mul(c_no1).add(c_yes2);
    let npv = d_02.to_q().sub(&cost);
    if !npv.is_positive() {
        return Ok(None);
    }
    Ok(Some(DatedCalendarWitness {
        early_no1_ratio: n_ratio,
        funded_cost_per_unit: cost,
        certified_funded_npv: npv,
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
    if !q_is_nonneg(&puts[0].forward_put_price) {
        return Err(ProposerError::InvalidInput(
            "forward put price must be non-negative".to_owned(),
        ));
    }
    let ratio = q_div(&rn_ceiling_lambda.to_q(), &tail_beta.to_q())?;
    let mut best_idx: usize = 0;
    let mut best_val = spot_s0
        .sub(&puts[0].strike)
        .add(&ratio.mul(&puts[0].forward_put_price));
    let mut i: usize = 1;
    while i < puts.len() {
        if !q_is_nonneg(&puts[i].forward_put_price) {
            return Err(ProposerError::InvalidInput(
                "forward put price must be non-negative".to_owned(),
            ));
        }
        let cand = spot_s0
            .sub(&puts[i].strike)
            .add(&ratio.mul(&puts[i].forward_put_price));
        if q_lt(&cand, &best_val) {
            best_val = cand;
            best_idx = i;
        }
        i += 1;
    }
    Ok(ModelFreeEsBound {
        optimal_strike_index: best_idx,
        optimal_strike: puts[best_idx].strike.clone(),
        upper_bound: best_val,
    })
}
