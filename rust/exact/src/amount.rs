//! Total exact amount expressions (`World/Amount.lean` realized in `exact`).
//!
//! 1:1 structural realization of `SemArb.World.Amount`:
//! - `Quantum`: strictly positive rational (`value.is_positive()`);
//! - `Rounding`: `Down`, `Up`, `HalfUp`, `HalfEven` (exact banker's rounding);
//! - `LegCombine`: `Sum`, `Product`, `Least`, `Greatest`;
//! - `ScalarExpr`: scalar expressions over typed inputs (`CauseInput` or `LegExprInput`);
//! - `Expr`: full expressions with `OverLegs` separating per-leg inputs from outer cause inputs.
//!
//! Every evaluation is 100% total with zero panics, zero `?`, zero `as`, zero floats, and zero
//! default fallback values.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::num::{Cmp, Mag, PosMag, Sign, Q};

/// Strictly positive rounding quantum (`value > 0`), enforced at construction.
#[derive(Clone, PartialEq, Eq)]
pub struct Quantum {
    value: Q,
}

impl Quantum {
    /// Construct a `Quantum` from `value`, returning `None` iff `value <= 0`.
    pub fn from_q(value: Q) -> Option<Quantum> {
        if value.is_positive() {
            Some(Quantum { value })
        } else {
            None
        }
    }

    /// Positive unit fraction `1 / den` (`den > 0`), guaranteed positive by type.
    pub fn unit_fraction(den: PosMag) -> Quantum {
        Quantum {
            value: Q::from_ratio(Sign::NonNeg, Mag::one(), den),
        }
    }

    pub fn one() -> Quantum {
        Quantum { value: Q::one() }
    }

    pub fn value(&self) -> &Q {
        &self.value
    }
}

/// Rounding mode matching `SemArb.World.Rounding` 1:1.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Rounding {
    Down,
    Up,
    HalfUp,
    HalfEven,
}

impl Rounding {
    /// Round `x` to an exact multiple of `quantum`. Total.
    ///
    /// Matches `SemArb.World.Rounding.apply` across all positive, zero, and negative rationals.
    pub fn apply(self, quantum: &Quantum, x: &Q) -> Q {
        let scaled = x.div_or(quantum.value(), &Q::zero());
        let decomp = scaled.floor_decomp();
        let steps = match self {
            Rounding::Down => decomp.floor,
            Rounding::Up => {
                if decomp.rem.is_zero() {
                    decomp.floor
                } else {
                    decomp.floor.add_one()
                }
            }
            Rounding::HalfUp => {
                let twice_rem = decomp.rem.mul(&Mag::from_u64(2));
                match twice_rem.compare(decomp.den.as_mag()) {
                    Cmp::Less => decomp.floor,
                    Cmp::Equal | Cmp::Greater => decomp.floor.add_one(),
                }
            }
            Rounding::HalfEven => {
                let twice_rem = decomp.rem.mul(&Mag::from_u64(2));
                match twice_rem.compare(decomp.den.as_mag()) {
                    Cmp::Less => decomp.floor,
                    Cmp::Greater => decomp.floor.add_one(),
                    Cmp::Equal => {
                        if decomp.floor.is_even() {
                            decomp.floor
                        } else {
                            decomp.floor.add_one()
                        }
                    }
                }
            }
        };
        quantum.value().mul(&steps.to_q())
    }
}

/// Binary aggregation across legs, matching `SemArb.World.LegCombine` 1:1.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LegCombine {
    Sum,
    Product,
    Least,
    Greatest,
}

impl LegCombine {
    pub fn step(self, acc: &Q, x: &Q) -> Q {
        match self {
            LegCombine::Sum => acc.add(x),
            LegCombine::Product => acc.mul(x),
            LegCombine::Least => acc.min(x),
            LegCombine::Greatest => acc.max(x),
        }
    }

    pub fn fold(self, empty_value: &Q, items: &[Q]) -> Q {
        if items.is_empty() {
            return empty_value.clone();
        }
        let mut acc = items[0].clone();
        let mut i: usize = 1;
        while i < items.len() {
            acc = self.step(&acc, &items[i]);
            i += 1;
        }
        acc
    }
}

/// Cause-level typed inputs corresponding to `SemArb.World.PayInput`.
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

/// Total valuation environment for cause-level inputs (every variant has an explicit field; zero
/// missing-key defaults).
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

impl CauseEnv {
    pub fn get(&self, input: CauseInput) -> Q {
        match input {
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

/// Per-leg typed inputs matching `SemArb.World.LegInput` 1:1 (only in scope inside `OverLegs`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LegInput {
    LegRatio,
    LegPrice,
    LegQty,
    LegDetermined,
}

/// Total valuation environment for one leg.
#[derive(Clone, PartialEq, Eq)]
pub struct LegEnv {
    pub leg_ratio: Q,
    pub leg_price: Q,
    pub leg_qty: Q,
    pub leg_determined: Q,
}

impl LegEnv {
    pub fn get(&self, input: LegInput) -> Q {
        match input {
            LegInput::LegRatio => self.leg_ratio.clone(),
            LegInput::LegPrice => self.leg_price.clone(),
            LegInput::LegQty => self.leg_qty.clone(),
            LegInput::LegDetermined => self.leg_determined.clone(),
        }
    }
}

/// Input available inside `Expr::OverLegs` body: either an outer `CauseInput` or a per-leg
/// `LegInput`, mirroring `ι ⊕ κ` in `World/Amount.lean`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LegScopeInput {
    Outer { input: CauseInput },
    Leg { input: LegInput },
}

/// Scalar expression inside a leg aggregation body (mirrors `ScalarExpr (ι ⊕ κ)`).
#[derive(Clone, PartialEq, Eq)]
pub enum LegScalarExpr {
    Const { value: Q },
    Input { name: LegScopeInput },
    Add { a: Box<LegScalarExpr>, b: Box<LegScalarExpr> },
    Mul { a: Box<LegScalarExpr>, b: Box<LegScalarExpr> },
    Neg { a: Box<LegScalarExpr> },
    DivOr {
        a: Box<LegScalarExpr>,
        b: Box<LegScalarExpr>,
        otherwise: Box<LegScalarExpr>,
    },
    Least { a: Box<LegScalarExpr>, b: Box<LegScalarExpr> },
    Greatest { a: Box<LegScalarExpr>, b: Box<LegScalarExpr> },
    IfLe {
        a: Box<LegScalarExpr>,
        b: Box<LegScalarExpr>,
        when_le: Box<LegScalarExpr>,
        otherwise: Box<LegScalarExpr>,
    },
    Round {
        mode: Rounding,
        quantum: Quantum,
        a: Box<LegScalarExpr>,
    },
}

impl LegScalarExpr {
    /// Total evaluation of a per-leg scalar expression.
    pub fn eval(&self, outer: &CauseEnv, leg: &LegEnv) -> Q {
        match self {
            LegScalarExpr::Const { value } => value.clone(),
            LegScalarExpr::Input { name } => match *name {
                LegScopeInput::Outer { input } => outer.get(input),
                LegScopeInput::Leg { input } => leg.get(input),
            },
            LegScalarExpr::Add { a, b } => a.eval(outer, leg).add(&b.eval(outer, leg)),
            LegScalarExpr::Mul { a, b } => a.eval(outer, leg).mul(&b.eval(outer, leg)),
            LegScalarExpr::Neg { a } => a.eval(outer, leg).neg(),
            LegScalarExpr::DivOr { a, b, otherwise } => {
                let d = b.eval(outer, leg);
                if d.is_zero() {
                    otherwise.eval(outer, leg)
                } else {
                    a.eval(outer, leg).div_or(&d, &Q::zero())
                }
            }
            LegScalarExpr::Least { a, b } => a.eval(outer, leg).min(&b.eval(outer, leg)),
            LegScalarExpr::Greatest { a, b } => a.eval(outer, leg).max(&b.eval(outer, leg)),
            LegScalarExpr::IfLe {
                a,
                b,
                when_le,
                otherwise,
            } => match a.eval(outer, leg).compare(&b.eval(outer, leg)) {
                Cmp::Less | Cmp::Equal => when_le.eval(outer, leg),
                Cmp::Greater => otherwise.eval(outer, leg),
            },
            LegScalarExpr::Round { mode, quantum, a } => mode.apply(quantum, &a.eval(outer, leg)),
        }
    }
}

/// Full amount expression matching `SemArb.World.Expr` 1:1.
#[derive(Clone, PartialEq, Eq)]
pub enum Expr {
    Const { value: Q },
    Input { name: CauseInput },
    Add { a: Box<Expr>, b: Box<Expr> },
    Mul { a: Box<Expr>, b: Box<Expr> },
    Neg { a: Box<Expr> },
    DivOr {
        a: Box<Expr>,
        b: Box<Expr>,
        otherwise: Box<Expr>,
    },
    Least { a: Box<Expr>, b: Box<Expr> },
    Greatest { a: Box<Expr>, b: Box<Expr> },
    IfLe {
        a: Box<Expr>,
        b: Box<Expr>,
        when_le: Box<Expr>,
        otherwise: Box<Expr>,
    },
    Round {
        mode: Rounding,
        quantum: Quantum,
        a: Box<Expr>,
    },
    OverLegs {
        combine: LegCombine,
        empty_value: Q,
        body: LegScalarExpr,
    },
}

impl Expr {
    /// Total evaluation matching `SemArb.World.Expr.eval` 1:1.
    pub fn eval(&self, env: &CauseEnv, legs: &[LegEnv]) -> Q {
        match self {
            Expr::Const { value } => value.clone(),
            Expr::Input { name } => env.get(*name),
            Expr::Add { a, b } => a.eval(env, legs).add(&b.eval(env, legs)),
            Expr::Mul { a, b } => a.eval(env, legs).mul(&b.eval(env, legs)),
            Expr::Neg { a } => a.eval(env, legs).neg(),
            Expr::DivOr { a, b, otherwise } => {
                let d = b.eval(env, legs);
                if d.is_zero() {
                    otherwise.eval(env, legs)
                } else {
                    a.eval(env, legs).div_or(&d, &Q::zero())
                }
            }
            Expr::Least { a, b } => a.eval(env, legs).min(&b.eval(env, legs)),
            Expr::Greatest { a, b } => a.eval(env, legs).max(&b.eval(env, legs)),
            Expr::IfLe {
                a,
                b,
                when_le,
                otherwise,
            } => match a.eval(env, legs).compare(&b.eval(env, legs)) {
                Cmp::Less | Cmp::Equal => when_le.eval(env, legs),
                Cmp::Greater => otherwise.eval(env, legs),
            },
            Expr::Round { mode, quantum, a } => mode.apply(quantum, &a.eval(env, legs)),
            Expr::OverLegs {
                combine,
                empty_value,
                body,
            } => {
                let mut vals: Vec<Q> = Vec::new();
                let mut i: usize = 0;
                while i < legs.len() {
                    vals.push(body.eval(env, &legs[i]));
                    i += 1;
                }
                combine.fold(empty_value, &vals)
            }
        }
    }
}
