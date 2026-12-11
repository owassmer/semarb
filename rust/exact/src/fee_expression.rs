//! Source fee programs over the same continuous execution and assessment state as cash.
//!
//! These constructors compile exact fee laws and declared fee bounds into `ScalarExpr`.
//! Their refinements tie expression evaluation to `fees` and `fee_posting`; they do not
//! estimate fees from receipts or identify a support bound with an assessment allocation.
//! Every domain expression is required to be nonnegative. Price-level state refers to the
//! exact native price key selected by `fees::find_price_accum`, never to a price bin.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::amount::{Rounding, ScalarExpr};
use crate::fees::{FeeSchedule, FeeTier, fill_fee, raw_quadratic_fee};
use crate::num::{PosQ, Q};
use crate::opt::Opt;
use crate::policy_operator::{add_expression, constant_expression, subtract_expression};

type Expression = ScalarExpr<usize>;

#[derive(Clone, PartialEq, Eq)]
pub struct FeeFillExpressions {
    pub quantity: Expression,
    pub yes_price: Expression,
    pub outlay_price: Expression,
}

#[derive(Clone, PartialEq, Eq)]
pub struct CumulativeFeeStateExpressions {
    pub raw: Expression,
    pub collected: Expression,
    pub price_raw: Expression,
    pub price_rounded: Expression,
}

#[derive(Clone, PartialEq, Eq)]
pub struct CumulativeFeeTotalsExpressions {
    pub raw: Expression,
    pub collected: Expression,
}

#[derive(Clone, PartialEq, Eq)]
pub struct FeeExpression {
    pub charge: Expression,
    pub domain: Vec<Expression>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct AccumulatorFeeExpression {
    pub fee: FeeExpression,
    pub next_accumulated: Expression,
}

#[derive(Clone, PartialEq, Eq)]
pub struct CumulativeFeeExpression {
    pub fee: FeeExpression,
    pub next_raw: Expression,
    pub next_collected: Expression,
    pub next_price_raw: Expression,
    pub next_price_rounded: Expression,
}

/// A source cumulative cap leaves the native assessment allocation as a joint world input.
/// It supplies a support enclosure, not an independently chosen low-fee execution law.
#[derive(Clone, PartialEq, Eq)]
pub struct CumulativeFeeCapExpression {
    pub fee: FeeExpression,
    pub next_raw: Expression,
    pub next_collected: Expression,
    pub rounded_cap: Expression,
}

#[derive(Clone, PartialEq, Eq)]
pub struct TicketFeeExpression {
    pub fee: FeeExpression,
    pub next_paid: Expression,
    /// The source's completed assessment requires this residual to equal zero. Before that
    /// occurrence it is an unpaid obligation, not a second ticket or a guessed payment time.
    pub remaining: Expression,
}

pub fn multiply_expression(a: &Expression, b: &Expression) -> Expression {
    ScalarExpr::Mul {
        a: Box::new(a.clone()),
        b: Box::new(b.clone()),
    }
}

pub fn least_expression(a: &Expression, b: &Expression) -> Expression {
    ScalarExpr::Least {
        a: Box::new(a.clone()),
        b: Box::new(b.clone()),
    }
}

pub fn greatest_expression(a: &Expression, b: &Expression) -> Expression {
    ScalarExpr::Greatest {
        a: Box::new(a.clone()),
        b: Box::new(b.clone()),
    }
}

pub fn round_expression(mode: Rounding, quantum: &PosQ, a: &Expression) -> Expression {
    ScalarExpr::Round {
        mode,
        quantum: quantum.clone(),
        a: Box::new(a.clone()),
    }
}

fn conditional_expression(
    a: &Expression,
    b: &Expression,
    when_le: &Expression,
    otherwise: &Expression,
) -> Expression {
    ScalarExpr::IfLe {
        a: Box::new(a.clone()),
        b: Box::new(b.clone()),
        when_le: Box::new(when_le.clone()),
        otherwise: Box::new(otherwise.clone()),
    }
}

/// The denominator is a source constant. Each public quadratic compiler validates it through
/// the existing raw-fee evaluator before this expression can be returned.
pub fn quadratic_expression(
    rate: &Q,
    quantity: &Expression,
    price: &Expression,
    full_payout: &Q,
) -> Expression {
    let payout = constant_expression(full_payout);
    let complement = subtract_expression(&payout, price);
    let first = multiply_expression(&constant_expression(rate), quantity);
    let second = multiply_expression(&first, price);
    let numerator = multiply_expression(&second, &complement);
    ScalarExpr::DivOr {
        a: Box::new(numerator),
        b: Box::new(payout),
        otherwise: Box::new(constant_expression(&Q::zero())),
    }
}

/// Add one source support inequality, interpreted as expression >= 0. Keeping domain
/// construction as ordinary Vec pushes avoids array-initialization machinery in extraction.
fn require_nonnegative(domain: &mut Vec<Expression>, expression: Expression) {
    domain.push(expression);
}

fn quadratic_domain(quantity: &Expression, price: &Expression, full_payout: &Q) -> Vec<Expression> {
    let mut domain = Vec::new();
    require_nonnegative(&mut domain, quantity.clone());
    require_nonnegative(&mut domain, price.clone());
    require_nonnegative(
        &mut domain,
        subtract_expression(&constant_expression(full_payout), price),
    );
    domain
}

/// One execution through the existing order's rounding accumulator. A role change may change
/// `rate` and trade terms; it does not replace `accumulated` by zero.
pub fn compile_accumulator_fee(
    rate: &Q,
    trade_rounding: Rounding,
    trade_quantum: &PosQ,
    balance_precision: &PosQ,
    full_payout: &Q,
    fill: &FeeFillExpressions,
    accumulated: &Expression,
) -> Opt<AccumulatorFeeExpression> {
    let quantity = &fill.quantity;
    let yes_price = &fill.yes_price;
    let outlay_price = &fill.outlay_price;
    match raw_quadratic_fee(rate, &Q::zero(), &Q::zero(), full_payout) {
        Opt::None => Opt::None,
        Opt::Some { value: _ } => {
            let raw = quadratic_expression(rate, quantity, yes_price, full_payout);
            let trade_fee = round_expression(trade_rounding, trade_quantum, &raw);
            let principal = multiply_expression(quantity, outlay_price);
            let gross_outlay = add_expression(&principal, &trade_fee);
            let aligned_outlay = round_expression(Rounding::Up, balance_precision, &gross_outlay);
            let rounding_fee = subtract_expression(&aligned_outlay, &gross_outlay);
            let next_accumulated = add_expression(accumulated, &rounding_fee);
            let gross_fee = add_expression(&trade_fee, &rounding_fee);
            let available_rebate =
                round_expression(Rounding::Down, balance_precision, &next_accumulated);
            let maximum_rebate = round_expression(Rounding::Down, balance_precision, &gross_fee);
            let rebate = least_expression(&available_rebate, &maximum_rebate);
            let mut domain = quadratic_domain(quantity, yes_price, full_payout);
            domain.push(outlay_price.clone());
            Opt::Some {
                value: AccumulatorFeeExpression {
                    fee: FeeExpression {
                        charge: subtract_expression(&gross_fee, &rebate),
                        domain,
                    },
                    next_accumulated: subtract_expression(&next_accumulated, &rebate),
                },
            }
        }
    }
}

fn price_increment(
    per_price_level: bool,
    rounding: Rounding,
    quantum: &PosQ,
    raw: &Expression,
    price_raw: &Expression,
    price_rounded: &Expression,
) -> (Expression, Expression, Expression) {
    if per_price_level {
        let next_raw = add_expression(price_raw, raw);
        let rounded = round_expression(rounding, quantum, &next_raw);
        (
            subtract_expression(&rounded, price_rounded),
            next_raw,
            rounded,
        )
    } else {
        (
            round_expression(rounding, quantum, raw),
            price_raw.clone(),
            price_rounded.clone(),
        )
    }
}

/// One cumulative assessment step. The selected price cell is bound by exact native equality;
/// untouched cells remain unchanged and a new price starts with zero raw/rounded amounts.
pub fn compile_cumulative_fee(
    rate: &Q,
    rounding: Rounding,
    quantum: &PosQ,
    per_price_level: bool,
    full_payout: &Q,
    fill: &FeeFillExpressions,
    state: &CumulativeFeeStateExpressions,
) -> Opt<CumulativeFeeExpression> {
    let quantity = &fill.quantity;
    let yes_price = &fill.yes_price;
    let cumulative_raw = &state.raw;
    let cumulative_collected = &state.collected;
    let price_raw = &state.price_raw;
    let price_rounded = &state.price_rounded;
    match raw_quadratic_fee(rate, &Q::zero(), &Q::zero(), full_payout) {
        Opt::None => Opt::None,
        Opt::Some { value: _ } => {
            let raw = quadratic_expression(rate, quantity, yes_price, full_payout);
            let next_raw = add_expression(cumulative_raw, &raw);
            let (increment, next_price_raw, next_price_rounded) = price_increment(
                per_price_level,
                rounding,
                quantum,
                &raw,
                price_raw,
                price_rounded,
            );
            let cap = round_expression(rounding, quantum, &next_raw);
            let room = greatest_expression(
                &constant_expression(&Q::zero()),
                &subtract_expression(&cap, cumulative_collected),
            );
            let charge = least_expression(&increment, &room);
            let next_collected = add_expression(cumulative_collected, &charge);
            Opt::Some {
                value: CumulativeFeeExpression {
                    fee: FeeExpression {
                        charge,
                        domain: quadratic_domain(quantity, yes_price, full_payout),
                    },
                    next_raw,
                    next_collected,
                    next_price_raw,
                    next_price_rounded,
                },
            }
        }
    }
}

/// Preserve the source's nonnegative commission and cumulative rounded cap at every native
/// execution prefix. The same charge input is used for cash and collected-fee state. A
/// zero-quantity no-fill cannot create an assessment, and no native-price grouping is inferred.
pub fn compile_cumulative_fee_cap(
    rate: &Q,
    rounding: Rounding,
    quantum: &PosQ,
    full_payout: &Q,
    fill: &FeeFillExpressions,
    state: &CumulativeFeeTotalsExpressions,
    charge: &Expression,
) -> Opt<CumulativeFeeCapExpression> {
    let cumulative_raw = &state.raw;
    let cumulative_collected = &state.collected;
    match raw_quadratic_fee(rate, &Q::zero(), &Q::zero(), full_payout) {
        Opt::None => Opt::None,
        Opt::Some { value: _ } => {
            let raw = quadratic_expression(rate, &fill.quantity, &fill.yes_price, full_payout);
            let next_raw = add_expression(cumulative_raw, &raw);
            let next_collected = add_expression(cumulative_collected, charge);
            let previous_cap = round_expression(rounding, quantum, cumulative_raw);
            let rounded_cap = round_expression(rounding, quantum, &next_raw);
            let zero = constant_expression(&Q::zero());
            let mut domain = quadratic_domain(&fill.quantity, &fill.yes_price, full_payout);
            require_nonnegative(&mut domain, cumulative_raw.clone());
            require_nonnegative(&mut domain, cumulative_collected.clone());
            require_nonnegative(&mut domain, charge.clone());
            require_nonnegative(
                &mut domain,
                subtract_expression(&previous_cap, cumulative_collected),
            );
            require_nonnegative(
                &mut domain,
                subtract_expression(&rounded_cap, &next_collected),
            );
            require_nonnegative(
                &mut domain,
                conditional_expression(
                    &fill.quantity,
                    &zero,
                    &subtract_expression(&zero, charge),
                    &zero,
                ),
            );
            Opt::Some {
                value: CumulativeFeeCapExpression {
                    fee: FeeExpression {
                        charge: charge.clone(),
                        domain,
                    },
                    next_raw,
                    next_collected,
                    rounded_cap,
                },
            }
        }
    }
}

fn rounded_notional(
    rate: &Q,
    rounding: Rounding,
    quantum: &PosQ,
    quantity: &Expression,
    price: &Expression,
) -> Expression {
    let rate_quantity = multiply_expression(&constant_expression(rate), quantity);
    round_expression(
        rounding,
        quantum,
        &multiply_expression(&rate_quantity, price),
    )
}

fn positive_quantity_fee(quantity: &Expression, charge: &Expression) -> Expression {
    let zero = constant_expression(&Q::zero());
    conditional_expression(quantity, &zero, &zero, charge)
}

fn tiered_expression(
    tiers: &[FeeTier],
    rounding: Rounding,
    quantum: &PosQ,
    notional: &Expression,
) -> Expression {
    let mut expression = constant_expression(&Q::zero());
    let mut i = tiers.len();
    while i > 0 {
        i -= 1;
        let tier = &tiers[i];
        let charge = round_expression(
            rounding,
            quantum,
            &multiply_expression(&constant_expression(&tier.rate), notional),
        );
        expression = match &tier.upper_notional {
            Opt::None => charge,
            Opt::Some { value } => {
                conditional_expression(notional, &constant_expression(value), &charge, &expression)
            }
        };
    }
    expression
}

fn tiered_domain(tiers: &[FeeTier], notional: &Expression, domain: &mut Vec<Expression>) {
    if !tiers.is_empty() {
        let last = &tiers[tiers.len() - 1];
        match &last.upper_notional {
            Opt::None => {}
            Opt::Some { value } => {
                domain.push(subtract_expression(&constant_expression(value), notional))
            }
        }
    }
}

fn execution_expression(
    schedule: &FeeSchedule,
    quantity: &Expression,
    yes_price: &Expression,
    outlay_price: &Expression,
    full_payout: &Q,
) -> Opt<FeeExpression> {
    let mut domain = Vec::new();
    domain.push(quantity.clone());
    match schedule {
        FeeSchedule::Zero => Opt::Some {
            value: FeeExpression {
                charge: constant_expression(&Q::zero()),
                domain,
            },
        },
        FeeSchedule::PerContract {
            rate,
            rounding,
            quantum,
        } => Opt::Some {
            value: FeeExpression {
                charge: round_expression(
                    *rounding,
                    quantum,
                    &multiply_expression(&constant_expression(rate), quantity),
                ),
                domain,
            },
        },
        FeeSchedule::Notional {
            rate,
            rounding,
            quantum,
        } => {
            domain.push(outlay_price.clone());
            Opt::Some {
                value: FeeExpression {
                    charge: rounded_notional(rate, *rounding, quantum, quantity, outlay_price),
                    domain,
                },
            }
        }
        FeeSchedule::Quadratic {
            rate,
            rounding,
            quantum,
        } => Opt::Some {
            value: FeeExpression {
                charge: round_expression(
                    *rounding,
                    quantum,
                    &quadratic_expression(rate, quantity, yes_price, full_payout),
                ),
                domain: quadratic_domain(quantity, yes_price, full_payout),
            },
        },
        FeeSchedule::MinTicketPerContract {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let rounded = round_expression(
                *rounding,
                quantum,
                &multiply_expression(&constant_expression(rate), quantity),
            );
            let charge = greatest_expression(&constant_expression(min_fee), &rounded);
            Opt::Some {
                value: FeeExpression {
                    charge: positive_quantity_fee(quantity, &charge),
                    domain,
                },
            }
        }
        FeeSchedule::MinTicketNotional {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            domain.push(outlay_price.clone());
            let rounded = rounded_notional(rate, *rounding, quantum, quantity, outlay_price);
            let charge = greatest_expression(&constant_expression(min_fee), &rounded);
            Opt::Some {
                value: FeeExpression {
                    charge: positive_quantity_fee(quantity, &charge),
                    domain,
                },
            }
        }
        FeeSchedule::TieredNotional {
            tiers,
            rounding,
            quantum,
        } => {
            domain.push(outlay_price.clone());
            let notional = multiply_expression(quantity, outlay_price);
            tiered_domain(tiers, &notional, &mut domain);
            Opt::Some {
                value: FeeExpression {
                    charge: tiered_expression(tiers, *rounding, quantum, &notional),
                    domain,
                },
            }
        }
        FeeSchedule::CarryFinancing {
            rate_per_period,
            periods,
            rounding,
            quantum,
        } => {
            domain.push(outlay_price.clone());
            let coefficient = multiply_expression(
                &constant_expression(rate_per_period),
                &constant_expression(periods),
            );
            let scaled_quantity = multiply_expression(&coefficient, quantity);
            let raw = multiply_expression(&scaled_quantity, outlay_price);
            Opt::Some {
                value: FeeExpression {
                    charge: round_expression(*rounding, quantum, &raw),
                    domain,
                },
            }
        }
        FeeSchedule::QuadraticCumulative { .. }
        | FeeSchedule::QuadraticAccumulator { .. }
        | FeeSchedule::FlatTicket { .. } => Opt::None,
    }
}

/// Compile an independently assessed execution. Stateful schedules use their dedicated
/// continuing state constructors, so a cumulative law cannot silently become a per-fill fee.
pub fn compile_execution_fee(
    schedule: &FeeSchedule,
    quantity: &Expression,
    yes_price: &Expression,
    outlay_price: &Expression,
    full_payout: &Q,
) -> Opt<FeeExpression> {
    match fill_fee(schedule, &Q::zero(), &Q::zero(), full_payout) {
        Opt::None => Opt::None,
        Opt::Some { value: _ } => {
            execution_expression(schedule, quantity, yes_price, outlay_price, full_payout)
        }
    }
}

/// A native assessment can pay some or all of the one ticket obligation. Without a published
/// allocation clock, the aggregate law permits different payment paths. The final assessment
/// must separately establish `remaining = 0`; no first-fill timing convention is invented.
pub fn compile_ticket_assessment(
    fee: &Q,
    executed_quantity: &Expression,
    paid: &Expression,
    assessed: &Expression,
) -> Opt<TicketFeeExpression> {
    if fee.is_negative() {
        return Opt::None;
    }
    let obligation = positive_quantity_fee(executed_quantity, &constant_expression(fee));
    let next_paid = add_expression(paid, assessed);
    let remaining = subtract_expression(&obligation, &next_paid);
    let mut domain = Vec::new();
    require_nonnegative(&mut domain, executed_quantity.clone());
    require_nonnegative(&mut domain, paid.clone());
    require_nonnegative(&mut domain, assessed.clone());
    require_nonnegative(&mut domain, remaining.clone());
    Opt::Some {
        value: TicketFeeExpression {
            fee: FeeExpression {
                charge: assessed.clone(),
                domain,
            },
            next_paid,
            remaining,
        },
    }
}

/// Compile the rebate for its source assessment group. The caller preserves that group and
/// its receipt timing: a payable rebate is not cash before the source payment occurrence.
pub fn compile_rebate(
    rate: &Q,
    rounding: Rounding,
    quantum: &PosQ,
    gross_fees: &Expression,
) -> Opt<FeeExpression> {
    match crate::fees::eval_rebate(&Q::zero(), rate, rounding, quantum) {
        Opt::None => Opt::None,
        Opt::Some { value: _ } => {
            let mut domain = Vec::new();
            require_nonnegative(&mut domain, gross_fees.clone());
            Opt::Some {
                value: FeeExpression {
                    charge: round_expression(
                        rounding,
                        quantum,
                        &multiply_expression(gross_fees, &constant_expression(rate)),
                    ),
                    domain,
                },
            }
        }
    }
}
