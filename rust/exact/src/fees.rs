//! Exact mathematical fee and funding laws parameterized by sourced schedule rows (`World/Amount.lean`,
//! `2026-12-07-fee-sources.md`, `2026-12-07-ibkr-depth-and-margin.md`).
//!
//! Zero venue enumerations live here: each function realizes one mathematical fee/funding law
//! parameterized by sourced coefficients, quanta, and prior accumulator state. Venue schedules
//! enter strictly as parameter rows.

use crate::amount::{Expr, Inputs, Quantum, Rounding};
use crate::num::Q;

/// The inputs of the fee expressions this module builds.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CauseInput {
    FillPrice,
    FillQty,
    FillNotional,
    FillMultiplier,
    SeriesMultiplier,
    PriorExactSum,
    PriorChargedSum,
    PriorQtyAtPrice,
    PassOneNet,
    PeriodDurationNs,
}

/// A value for each `CauseInput`.
#[derive(Clone, PartialEq, Eq)]
pub struct CauseEnv {
    pub fill_price: Q,
    pub fill_qty: Q,
    pub fill_notional: Q,
    pub fill_multiplier: Q,
    pub series_multiplier: Q,
    pub prior_exact_sum: Q,
    pub prior_charged_sum: Q,
    pub prior_qty_at_price: Q,
    pub pass_one_net: Q,
    pub period_duration_ns: Q,
}

impl Inputs<CauseInput> for CauseEnv {
    fn value(&self, input: &CauseInput) -> Q {
        match *input {
            CauseInput::FillPrice => self.fill_price.clone(),
            CauseInput::FillQty => self.fill_qty.clone(),
            CauseInput::FillNotional => self.fill_notional.clone(),
            CauseInput::FillMultiplier => self.fill_multiplier.clone(),
            CauseInput::SeriesMultiplier => self.series_multiplier.clone(),
            CauseInput::PriorExactSum => self.prior_exact_sum.clone(),
            CauseInput::PriorChargedSum => self.prior_charged_sum.clone(),
            CauseInput::PriorQtyAtPrice => self.prior_qty_at_price.clone(),
            CauseInput::PassOneNet => self.pass_one_net.clone(),
            CauseInput::PeriodDurationNs => self.period_duration_ns.clone(),
        }
    }
}

/// The inputs one leg supplies. `Schema.lean`'s `LegInput`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LegInput {
    LegRatio,
    LegPrice,
    LegQty,
    LegDetermined,
}

/// A value for each `LegInput`.
#[derive(Clone, PartialEq, Eq)]
pub struct LegEnv {
    pub leg_ratio: Q,
    pub leg_price: Q,
    pub leg_qty: Q,
    pub leg_determined: Q,
}

impl Inputs<LegInput> for LegEnv {
    fn value(&self, input: &LegInput) -> Q {
        match *input {
            LegInput::LegRatio => self.leg_ratio.clone(),
            LegInput::LegPrice => self.leg_price.clone(),
            LegInput::LegQty => self.leg_qty.clone(),
            LegInput::LegDetermined => self.leg_determined.clone(),
        }
    }
}

/// Updated accumulator state and incremental charge emitted by a fill fee rule.
#[derive(Clone, PartialEq, Eq)]
pub struct FillFeeStep {
    pub exact_fee: Q,
    pub charged_fee: Q,
    pub next_exact_sum: Q,
    pub next_charged_sum: Q,
}

/// Exact quadratic fill fee expression `coeff * C * P * (1 - P)` where `coeff = base_rate * M`.
///
/// Covers standard binary quadratic taker/maker schedules (e.g. `0.07 * M`, `0.0175 * M`,
/// and `0.035` when `M = 2` on `0.0175`).
pub fn quadratic_exact_fee(coeff: &Q, price: &Q, qty: &Q) -> Q {
    let one_minus_p = Q::one().sub(price);
    coeff.mul(qty).mul(price).mul(&one_minus_p)
}

/// Build the `Expr` AST corresponding to `coeff * FillQty * FillPrice * (1 - FillPrice)`,
/// rounded by `(mode, quantum)`.
pub fn quadratic_fee_expr(
    coeff: Q,
    mode: Rounding,
    quantum: Quantum,
) -> Expr<CauseInput, LegInput> {
    let one = Expr::Const { value: Q::one() };
    let p = Expr::Input {
        name: CauseInput::FillPrice,
    };
    let one_minus_p = Expr::Add {
        a: alloc::boxed::Box::new(one),
        b: alloc::boxed::Box::new(Expr::Neg {
            a: alloc::boxed::Box::new(p.clone()),
        }),
    };
    let raw = Expr::Mul {
        a: alloc::boxed::Box::new(Expr::Mul {
            a: alloc::boxed::Box::new(Expr::Mul {
                a: alloc::boxed::Box::new(Expr::Const { value: coeff }),
                b: alloc::boxed::Box::new(Expr::Input {
                    name: CauseInput::FillQty,
                }),
            }),
            b: alloc::boxed::Box::new(p),
        }),
        b: alloc::boxed::Box::new(one_minus_p),
    };
    Expr::Round {
        mode,
        quantum,
        a: alloc::boxed::Box::new(raw),
    }
}

/// Cumulative round-up fill accumulator (`round_up(quantum, prior_exact + exact_fee) - prior_charged`,
/// floored at `0`). Realizes order-level centicent (`$0.0001`) or cent (`$0.01`) fee accumulation
/// where cumulative charged fees equal `round_up(quantum, sum exact_fee)`.
pub fn accumulated_round_up_step(
    quantum: &Quantum,
    prior_exact_sum: &Q,
    prior_charged_sum: &Q,
    exact_fee: &Q,
) -> FillFeeStep {
    let next_exact = prior_exact_sum.add(exact_fee);
    let target_charged = Rounding::Up.apply(quantum, &next_exact);
    let delta = target_charged.sub(prior_charged_sum).max(&Q::zero());
    let next_charged = prior_charged_sum.add(&delta);
    FillFeeStep {
        exact_fee: exact_fee.clone(),
        charged_fee: delta,
        next_exact_sum: next_exact,
        next_charged_sum: next_charged,
    }
}

/// Multi-fill banker's-rounding cap rule: each fill is charged `round_half_even(quantum, exact_fee)`,
/// adjusted downward (never upward) so total commission collected across the scope never exceeds
/// `round_half_even(quantum, cumulative_exact_fee)`.
pub fn capped_bankers_step(
    quantum: &Quantum,
    prior_exact_sum: &Q,
    prior_charged_sum: &Q,
    exact_fee: &Q,
) -> FillFeeStep {
    let next_exact = prior_exact_sum.add(exact_fee);
    let raw_fill = Rounding::HalfEven.apply(quantum, exact_fee);
    let cap_total = Rounding::HalfEven.apply(quantum, &next_exact);
    let max_additional = cap_total.sub(prior_charged_sum).max(&Q::zero());
    let charged = raw_fill.min(&max_additional);
    let next_charged = prior_charged_sum.add(&charged);
    FillFeeStep {
        exact_fee: exact_fee.clone(),
        charged_fee: charged,
        next_exact_sum: next_exact,
        next_charged_sum: next_charged,
    }
}

/// Exact linear per-contract fee `rate_per_contract * qty`, rounded by `(mode, quantum)`.
pub fn per_contract_fee(rate_per_contract: &Q, qty: &Q, mode: Rounding, quantum: &Quantum) -> Q {
    let raw = rate_per_contract.mul(qty);
    mode.apply(quantum, &raw)
}

/// Exact full-collateral linear funding requirement `qty * (limit_price + fee_per_contract)`.
pub fn linear_funding_requirement(limit_price: &Q, fee_per_contract: &Q, qty: &Q) -> Q {
    let unit_need = limit_price.add(fee_per_contract);
    qty.mul(&unit_need)
}

/// Evaluate an `Expr` over a `CauseEnv` with zero legs.
pub fn eval_scalar_expr(expr: &Expr<CauseInput, LegInput>, env: &CauseEnv) -> Q {
    let no_legs: [LegEnv; 0] = [];
    expr.eval(env, &no_legs)
}
