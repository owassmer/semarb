//! Amount expressions.
//!
//! An amount expression states a fee, a margin requirement, a contract's flow, or how a field of
//! a message becomes an entry's number, in exact rationals. It is `Amount.lean`'s `ScalarExpr ι`
//! and `Expr ι κ`, with the same constructors, over whatever inputs its user has: a term's inputs
//! are what a cause supplies, a row's are the fields it binds.
//!
//! Evaluation is total, and each case of it is one the expression states:
//!
//! - a rounding quantum is a positive rational by type (`PosQ`);
//! - `DivOr` says what it gives for a divisor of zero, and for any other divisor it divides by a
//!   number that is not zero by what it is;
//! - an input is looked up in an environment that has a value for every input of its type
//!   (`Inputs`), so none is unbound;
//! - aggregation over legs (`OverLegs`) keeps a leg's inputs inside the aggregation: its body is
//!   an expression over `Scoped`, the cause's inputs or one leg's.
//!
//! An expression also has a dimension (`ScalarExpr::shape`), which follows from its parts:
//!
//! - a constant written in an expression is a pure number, except zero, which is of every
//!   dimension: zero dollars and zero contracts are one number, so a zero may be added to,
//!   compared with or stand in for a number of any dimension (`Dim::Any`);
//! - an input has the shape its environment gives it (`Shapes`);
//! - addition, the lesser and the greater of two, and the two results of `IfLe` need one shape,
//!   and have it; the two sides `IfLe` compares need one shape too;
//! - a product has the product of the shapes, a quotient their quotient, and the value `DivOr`
//!   gives for a divisor of zero needs the quotient's shape; a product or a quotient with a
//!   part that is the constant zero is zero, or is what `DivOr` gives for it;
//! - negation and rounding keep the shape.
//!
//! An expression that keeps these has one dimension, and one that breaks any of them, or reads an
//! input that has no shape, has none. A row or a term whose expression has none is not a
//! description.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::num::{Cmp, Int, Mag, Part, PosMag, PosQ, Sign, Q};
use crate::opt::Opt;
use crate::unit::Shape;

/// How an amount is rounded to a multiple of a quantum. `Amount.lean`'s `Rounding`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Rounding {
    /// To the multiple at or below.
    Down,
    /// To the multiple at or above.
    Up,
    /// To the nearest multiple, a half going up.
    HalfUp,
    /// To the nearest multiple, a half going to the even multiple.
    HalfEven,
}

impl Rounding {
    /// Whether a number that stands at `part` above a whole number goes to the next one up, the
    /// whole number at or below it being even or not.
    fn goes_up(self, part: Part, floor_is_even: bool) -> bool {
        match self {
            Rounding::Down => false,
            Rounding::Up => match part {
                Part::Whole => false,
                Part::UnderHalf | Part::Half | Part::OverHalf => true,
            },
            Rounding::HalfUp => match part {
                Part::Whole | Part::UnderHalf => false,
                Part::Half | Part::OverHalf => true,
            },
            Rounding::HalfEven => match part {
                Part::Whole | Part::UnderHalf => false,
                Part::OverHalf => true,
                Part::Half => !floor_is_even,
            },
        }
    }

    /// `x` rounded to a multiple of `quantum`.
    pub fn apply(self, quantum: &PosQ, x: &Q) -> Q {
        let floored = x.over(Sign::Pos, quantum).floored();
        let steps = if self.goes_up(floored.part, floored.floor.is_even()) {
            floored.floor.plus_one()
        } else {
            floored.floor
        };
        steps.to_q().scaled(Sign::Pos, quantum)
    }
}

/// Nearest-multiple rounding rule for settlement fixings: a determinate tie rule
/// delegated directly to [`Rounding`], or [`NearestRule::TieOpen`] where exact
/// half-step ties admit either neighbouring grid multiple.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NearestRule {
    /// Standard half-up rounding (`Rounding::HalfUp`).
    HalfUp,
    /// Round-half-to-even (`Rounding::HalfEven`).
    HalfEven,
    /// Ties unspecified: at an exact half-step, either neighbour is admissible.
    TieOpen,
}

/// Raw half-grid boundary where a nearest-rounded quantity crosses a threshold `k`,
/// together with how an exact half-step tie at that boundary resolves (`Opt::Some { value: true }`
/// upward, `Opt::Some { value: false }` downward, `Opt::None` ambiguous).
#[derive(Clone, PartialEq, Eq)]
pub struct RoundingBoundary {
    pub cut: Q,
    pub tie_goes_up: Opt<bool>,
}

/// One or two raw half-grid transitions where a nearest-rounded quantity can cross `k`.
#[derive(Clone, PartialEq, Eq)]
pub struct PullbackKnots {
    pub first: Q,
    pub second: Opt<Q>,
}

/// Exact rounded value(s) of a raw quantity under [`NearestRule`].
#[derive(Clone, PartialEq, Eq)]
pub struct RoundedValues {
    pub first: Q,
    pub second: Opt<Q>,
}

/// Exact decimal step `10^(-places)` as a positive rational quantum.
pub fn decimal_quantum(places: u32) -> PosQ {
    let mut denom = PosMag::one();
    // classified(wire_fact): base-10 decimal place multiplier is 1 + 9.
    let ten = PosMag::after(&Mag::from_u64(9));
    let mut i: u32 = 0;
    while i < places {
        denom = denom.mul(&ten);
        i += 1;
    }
    PosQ::unit_fraction(denom)
}

fn half_unit() -> Q {
    Q::Of {
        sign: Sign::Pos,
        size: PosQ::unit_fraction(PosMag::after(&Mag::one())),
    }
}

impl NearestRule {
    /// The underlying determinate [`Rounding`] mode, or `None` when ties are left open.
    pub fn rounding(self) -> Option<Rounding> {
        match self {
            NearestRule::HalfUp => Some(Rounding::HalfUp),
            NearestRule::HalfEven => Some(Rounding::HalfEven),
            NearestRule::TieOpen => None,
        }
    }

    /// At an exact half-step tie above `below_floor`, whether the tie rounds upward
    /// (`Some(true)`), downward (`Some(false)`), or admits both neighbours (`None`).
    pub fn tie_excludes_below(self, below_floor: &Int) -> Option<bool> {
        match self.rounding() {
            Some(rounding) => Some(rounding.goes_up(Part::Half, below_floor.is_even())),
            None => None,
        }
    }

    /// Exact raw threshold where `r(x) < k` (`strict`) or `r(x) <= k` turns, and how an
    /// exact tie at that threshold resolves.
    pub fn boundary(self, quantum: &PosQ, k: &Q, strict: bool) -> RoundingBoundary {
        let floored = k.over(Sign::Pos, quantum).floored();
        let on_grid = match floored.part {
            Part::Whole => true,
            Part::UnderHalf | Part::Half | Part::OverHalf => false,
        };
        let below_floor = if on_grid && strict {
            floored.floor.to_q().sub(&Q::one()).floored().floor
        } else {
            floored.floor
        };
        let cut = below_floor.to_q().add(&half_unit()).scaled(Sign::Pos, quantum);
        let tie_goes_up = match self.tie_excludes_below(&below_floor) {
            Some(value) => Opt::Some { value },
            None => Opt::None,
        };
        RoundingBoundary { cut, tie_goes_up }
    }

    /// Raw half-grid thresholds where `r(x)` can cross a knot `k`: two transitions
    /// `(n - 1/2) * quantum` and `(n + 1/2) * quantum` when `k = n * quantum` lies on
    /// the grid, or the single transition `(n + 1/2) * quantum` when `k` lies strictly
    /// between grid multiples.
    pub fn pullback_knots(quantum: &PosQ, k: &Q) -> PullbackKnots {
        let floored = k.over(Sign::Pos, quantum).floored();
        let half = half_unit();
        let hi = floored.floor.to_q().add(&half).scaled(Sign::Pos, quantum);
        match floored.part {
            Part::Whole => {
                let lo = floored.floor.to_q().sub(&half).scaled(Sign::Pos, quantum);
                PullbackKnots {
                    first: lo,
                    second: Opt::Some { value: hi },
                }
            }
            Part::UnderHalf | Part::Half | Part::OverHalf => PullbackKnots {
                first: hi,
                second: Opt::None,
            },
        }
    }

    /// Exact rounded value(s) of `x` on multiples of `quantum`: delegates determinate rules
    /// directly to [`Rounding::apply`], and emits both neighbours at an exact half-step when
    /// ties are open.
    pub fn apply(self, quantum: &PosQ, x: &Q) -> RoundedValues {
        match self.rounding() {
            Some(rounding) => RoundedValues {
                first: rounding.apply(quantum, x),
                second: Opt::None,
            },
            None => {
                let floored = x.over(Sign::Pos, quantum).floored();
                let low = floored.floor.to_q().scaled(Sign::Pos, quantum);
                match floored.part {
                    Part::Whole | Part::UnderHalf => RoundedValues {
                        first: low,
                        second: Opt::None,
                    },
                    Part::OverHalf => RoundedValues {
                        first: floored.floor.plus_one().to_q().scaled(Sign::Pos, quantum),
                        second: Opt::None,
                    },
                    Part::Half => RoundedValues {
                        first: low,
                        second: Opt::Some {
                            value: floored.floor.plus_one().to_q().scaled(Sign::Pos, quantum),
                        },
                    },
                }
            }
        }
    }

    /// Whether `stated` is an admissible rounded value of `raw` under this rule.
    pub fn admits(self, quantum: &PosQ, raw: &Q, stated: &Q) -> bool {
        let vals = self.apply(quantum, raw);
        match vals.first.compare(stated) {
            Cmp::Equal => true,
            Cmp::Less | Cmp::Greater => match vals.second {
                Opt::Some { value: second } => matches!(second.compare(stated), Cmp::Equal),
                Opt::None => false,
            },
        }
    }
}

/// How a per-leg value aggregates across the legs of a combination or a package.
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

    /// The legs' values combined, and `empty_value` where there is no leg.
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

/// An environment with a value for every input of type `I`.
pub trait Inputs<I> {
    fn value(&self, input: &I) -> Q;
}

/// The shape of each input of type `I`, where it has one.
pub trait Shapes<I> {
    fn shape(&self, input: &I) -> Option<Shape>;
}

/// An expression over inputs `I`, with no aggregation over legs. `Amount.lean`'s `ScalarExpr ι`.
#[derive(Clone, PartialEq, Eq)]
pub enum ScalarExpr<I> {
    Const {
        value: Q,
    },
    Input {
        name: I,
    },
    Add {
        a: Box<ScalarExpr<I>>,
        b: Box<ScalarExpr<I>>,
    },
    Mul {
        a: Box<ScalarExpr<I>>,
        b: Box<ScalarExpr<I>>,
    },
    Neg {
        a: Box<ScalarExpr<I>>,
    },
    /// `a / b` where `b` is not zero, and `otherwise` where it is.
    DivOr {
        a: Box<ScalarExpr<I>>,
        b: Box<ScalarExpr<I>>,
        otherwise: Box<ScalarExpr<I>>,
    },
    Least {
        a: Box<ScalarExpr<I>>,
        b: Box<ScalarExpr<I>>,
    },
    Greatest {
        a: Box<ScalarExpr<I>>,
        b: Box<ScalarExpr<I>>,
    },
    /// `when_le` where `a ≤ b`, and `otherwise` where `b < a`.
    IfLe {
        a: Box<ScalarExpr<I>>,
        b: Box<ScalarExpr<I>>,
        when_le: Box<ScalarExpr<I>>,
        otherwise: Box<ScalarExpr<I>>,
    },
    Round {
        mode: Rounding,
        quantum: PosQ,
        a: Box<ScalarExpr<I>>,
    },
}

/// What an expression is in: one dimension, or any. Only an expression that is zero whatever
/// its inputs is of any.
pub enum Dim {
    Any,
    Of { shape: Shape },
}

impl Dim {
    /// Whether an expression of this dimension may fill what takes `expected`.
    pub fn is(&self, expected: &Shape) -> bool {
        match self {
            Dim::Any => true,
            Dim::Of { shape } => shape.same(expected),
        }
    }
}

/// A constant: zero is of any dimension, and any other constant is a pure number.
fn constant_dim(value: &Q) -> Dim {
    match value {
        Q::Zero => Dim::Any,
        Q::Of { sign: _, size: _ } => Dim::Of {
            shape: Shape::pure(),
        },
    }
}

fn input_dim(shape: Option<Shape>) -> Option<Dim> {
    match shape {
        Some(shape) => Some(Dim::Of { shape }),
        None => None,
    }
}

/// The dimensions of two parts, where each has one.
struct Pair {
    left: Dim,
    right: Dim,
}

fn pair(left: Option<Dim>, right: Option<Dim>) -> Option<Pair> {
    match left {
        None => None,
        Some(left) => match right {
            None => None,
            Some(right) => Some(Pair { left, right }),
        },
    }
}

/// The one dimension two parts have, where they have one. Zero takes the other's.
fn one_dim(left: Option<Dim>, right: Option<Dim>) -> Option<Dim> {
    match pair(left, right) {
        None => None,
        Some(both) => {
            let Pair { left, right } = both;
            match left {
                Dim::Any => Some(right),
                Dim::Of { shape: of_left } => match right {
                    Dim::Any => Some(Dim::Of { shape: of_left }),
                    Dim::Of { shape: of_right } => {
                        if of_left.same(&of_right) {
                            Some(Dim::Of { shape: of_left })
                        } else {
                            None
                        }
                    }
                },
            }
        }
    }
}

/// The dimension of a product of two parts: zero where either is.
fn product_dim(left: Option<Dim>, right: Option<Dim>) -> Option<Dim> {
    match pair(left, right) {
        None => None,
        Some(both) => {
            let Pair { left, right } = both;
            match left {
                Dim::Any => Some(Dim::Any),
                Dim::Of { shape: of_left } => match right {
                    Dim::Any => Some(Dim::Any),
                    Dim::Of { shape: of_right } => Some(Dim::Of {
                        shape: of_left.times(&of_right),
                    }),
                },
            }
        }
    }
}

/// The dimension of a quotient of two parts. Where the top is zero the quotient is, and where
/// the divisor is zero `DivOr` gives its other value, so either leaves that value's dimension.
fn quotient_dim(left: Option<Dim>, right: Option<Dim>) -> Option<Dim> {
    match pair(left, right) {
        None => None,
        Some(both) => {
            let Pair { left, right } = both;
            match left {
                Dim::Any => Some(Dim::Any),
                Dim::Of { shape: of_left } => match right {
                    Dim::Any => Some(Dim::Any),
                    Dim::Of { shape: of_right } => Some(Dim::Of {
                        shape: of_left.per(&of_right),
                    }),
                },
            }
        }
    }
}

impl<I> ScalarExpr<I> {
    /// The expression's value. `Amount.lean`'s `ScalarExpr.eval`.
    pub fn eval<E: Inputs<I>>(&self, env: &E) -> Q {
        match self {
            ScalarExpr::Const { value } => value.clone(),
            ScalarExpr::Input { name } => env.value(name),
            ScalarExpr::Add { a, b } => a.eval(env).add(&b.eval(env)),
            ScalarExpr::Mul { a, b } => a.eval(env).mul(&b.eval(env)),
            ScalarExpr::Neg { a } => a.eval(env).neg(),
            ScalarExpr::DivOr { a, b, otherwise } => match b.eval(env) {
                Q::Zero => otherwise.eval(env),
                Q::Of { sign, size } => a.eval(env).over(sign, &size),
            },
            ScalarExpr::Least { a, b } => a.eval(env).min(&b.eval(env)),
            ScalarExpr::Greatest { a, b } => a.eval(env).max(&b.eval(env)),
            ScalarExpr::IfLe {
                a,
                b,
                when_le,
                otherwise,
            } => match a.eval(env).compare(&b.eval(env)) {
                Cmp::Less | Cmp::Equal => when_le.eval(env),
                Cmp::Greater => otherwise.eval(env),
            },
            ScalarExpr::Round { mode, quantum, a } => mode.apply(quantum, &a.eval(env)),
        }
    }

    /// The expression's dimension, where it has one by the rules at the head of this module.
    pub fn shape<S: Shapes<I>>(&self, shapes: &S) -> Option<Dim> {
        match self {
            ScalarExpr::Const { value } => Some(constant_dim(value)),
            ScalarExpr::Input { name } => input_dim(shapes.shape(name)),
            ScalarExpr::Add { a, b } => one_dim(a.shape(shapes), b.shape(shapes)),
            ScalarExpr::Least { a, b } => one_dim(a.shape(shapes), b.shape(shapes)),
            ScalarExpr::Greatest { a, b } => one_dim(a.shape(shapes), b.shape(shapes)),
            ScalarExpr::Mul { a, b } => product_dim(a.shape(shapes), b.shape(shapes)),
            ScalarExpr::Neg { a } => a.shape(shapes),
            ScalarExpr::DivOr { a, b, otherwise } => one_dim(
                quotient_dim(a.shape(shapes), b.shape(shapes)),
                otherwise.shape(shapes),
            ),
            ScalarExpr::IfLe {
                a,
                b,
                when_le,
                otherwise,
            } => match one_dim(a.shape(shapes), b.shape(shapes)) {
                Some(_) => one_dim(when_le.shape(shapes), otherwise.shape(shapes)),
                None => None,
            },
            ScalarExpr::Round {
                mode: _,
                quantum: _,
                a,
            } => a.shape(shapes),
        }
    }
}

/// An input inside an aggregation over legs: one of the cause's, or one of the leg's.
/// `Amount.lean`'s `ι ⊕ κ`.
#[derive(Clone, PartialEq, Eq)]
pub enum Scoped<I, K> {
    Outer { input: I },
    Leg { input: K },
}

/// The cause's environment and one leg's, as the environment of an aggregation's body.
struct InLeg<'a, E, L> {
    outer: &'a E,
    leg: &'a L,
}

impl<I, K, E: Inputs<I>, L: Inputs<K>> Inputs<Scoped<I, K>> for InLeg<'_, E, L> {
    fn value(&self, input: &Scoped<I, K>) -> Q {
        match input {
            Scoped::Outer { input } => self.outer.value(input),
            Scoped::Leg { input } => self.leg.value(input),
        }
    }
}

/// An expression over a cause's inputs `I` and a leg's inputs `K`. `Amount.lean`'s `Expr ι κ`.
#[derive(Clone, PartialEq, Eq)]
pub enum Expr<I, K> {
    Const {
        value: Q,
    },
    Input {
        name: I,
    },
    Add {
        a: Box<Expr<I, K>>,
        b: Box<Expr<I, K>>,
    },
    Mul {
        a: Box<Expr<I, K>>,
        b: Box<Expr<I, K>>,
    },
    Neg {
        a: Box<Expr<I, K>>,
    },
    DivOr {
        a: Box<Expr<I, K>>,
        b: Box<Expr<I, K>>,
        otherwise: Box<Expr<I, K>>,
    },
    Least {
        a: Box<Expr<I, K>>,
        b: Box<Expr<I, K>>,
    },
    Greatest {
        a: Box<Expr<I, K>>,
        b: Box<Expr<I, K>>,
    },
    IfLe {
        a: Box<Expr<I, K>>,
        b: Box<Expr<I, K>>,
        when_le: Box<Expr<I, K>>,
        otherwise: Box<Expr<I, K>>,
    },
    Round {
        mode: Rounding,
        quantum: PosQ,
        a: Box<Expr<I, K>>,
    },
    /// `body` at each leg, with the cause's inputs and that leg's, combined; and `empty_value`
    /// where there is no leg.
    OverLegs {
        combine: LegCombine,
        empty_value: Q,
        body: ScalarExpr<Scoped<I, K>>,
    },
}

impl<I, K> Expr<I, K> {
    /// The expression's value against a cause's environment and each leg's. `Amount.lean`'s
    /// `Expr.eval`.
    pub fn eval<E: Inputs<I>, L: Inputs<K>>(&self, env: &E, legs: &[L]) -> Q {
        match self {
            Expr::Const { value } => value.clone(),
            Expr::Input { name } => env.value(name),
            Expr::Add { a, b } => a.eval(env, legs).add(&b.eval(env, legs)),
            Expr::Mul { a, b } => a.eval(env, legs).mul(&b.eval(env, legs)),
            Expr::Neg { a } => a.eval(env, legs).neg(),
            Expr::DivOr { a, b, otherwise } => match b.eval(env, legs) {
                Q::Zero => otherwise.eval(env, legs),
                Q::Of { sign, size } => a.eval(env, legs).over(sign, &size),
            },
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
                let mut values: Vec<Q> = Vec::new();
                let mut i: usize = 0;
                while i < legs.len() {
                    let in_leg = InLeg {
                        outer: env,
                        leg: &legs[i],
                    };
                    values.push(body.eval(&in_leg));
                    i += 1;
                }
                combine.fold(empty_value, &values)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    //! Claims about an expression's dimension, on units only this crate can make.

    use super::{Dim, Inputs, Rounding, ScalarExpr, Shapes};
    use crate::name::{Asset, Scoped};
    use crate::num::{PosMag, PosQ, Sign, Q};
    use crate::unit::{Denominator, Dimension, Shape, UnitSpec};

    /// Fields by number, each with a value and, where it is known, a unit.
    struct Fields {
        values: Vec<Q>,
        units: Vec<Option<UnitSpec>>,
    }

    impl Inputs<usize> for Fields {
        fn value(&self, input: &usize) -> Q {
            self.values[*input].clone()
        }
    }

    impl Shapes<usize> for Fields {
        fn shape(&self, input: &usize) -> Option<Shape> {
            self.units[*input].as_ref().map(UnitSpec::shape)
        }
    }

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(
            Sign::Pos,
            numer,
            PosMag::from_u64(denom).expect("a test's denominator is not zero"),
        )
    }

    fn field(index: usize) -> Box<ScalarExpr<usize>> {
        Box::new(ScalarExpr::Input { name: index })
    }

    fn constant(value: Q) -> Box<ScalarExpr<usize>> {
        Box::new(ScalarExpr::Const { value })
    }

    fn times(a: Box<ScalarExpr<usize>>, b: Box<ScalarExpr<usize>>) -> Box<ScalarExpr<usize>> {
        Box::new(ScalarExpr::Mul { a, b })
    }

    fn less(a: Box<ScalarExpr<usize>>, b: Box<ScalarExpr<usize>>) -> Box<ScalarExpr<usize>> {
        Box::new(ScalarExpr::Add {
            a,
            b: Box::new(ScalarExpr::Neg { a: b }),
        })
    }

    const QUANTITY: usize = 0;
    const PRICE: usize = 1;
    const PAYOUT: usize = 2;
    const UNSTATED: usize = 3;

    fn dollars() -> Dimension {
        Dimension::Asset {
            asset: Asset::of(Scoped::of(b"asset", b"USD")),
        }
    }

    /// A listing's instrument: what a number of its contracts is an amount of.
    fn instrument() -> Dimension {
        Dimension::Asset {
            asset: Asset::of(Scoped::of(b"asset", b"a listing's instrument")),
        }
    }

    fn per_contract() -> UnitSpec {
        UnitSpec::of(
            dollars(),
            Denominator::Of {
                dimension: instrument(),
            },
            PosQ::one(),
        )
    }

    /// 100 contracts at $0.50 on a $1 payout, and a fourth field with no unit.
    fn fields() -> Fields {
        Fields {
            values: vec![Q::from_u64(100), ratio(1, 2), Q::one(), Q::one()],
            units: vec![
                Some(UnitSpec::of(instrument(), Denominator::One, PosQ::one())),
                Some(per_contract()),
                Some(per_contract()),
                None,
            ],
        }
    }

    fn amount() -> Shape {
        UnitSpec::of(dollars(), Denominator::One, PosQ::one()).shape()
    }

    /// The expression has this shape, and no other.
    fn has_shape(expr: &ScalarExpr<usize>, fields: &Fields, expected: &Shape) -> bool {
        match expr.shape(fields) {
            Some(Dim::Of { shape }) => shape.same(expected),
            Some(Dim::Any) | None => false,
        }
    }

    /// Zero dollars and zero contracts are one number. A zero is added to, compared with and
    /// chosen beside a number of any dimension, and what it meets keeps its own. No other
    /// constant is.
    #[test]
    fn zero_is_of_every_dimension() {
        let fields = fields();
        let contracts = UnitSpec::of(instrument(), Denominator::One, PosQ::one()).shape();
        let floored = |floor: Q| ScalarExpr::Greatest {
            a: field(QUANTITY),
            b: constant(floor),
        };
        assert!(has_shape(&floored(Q::zero()), &fields, &contracts));
        assert!(floored(Q::one()).shape(&fields).is_none());
        // The size of a signed quantity: it is compared with zero, and is a quantity either way.
        let size = ScalarExpr::IfLe {
            a: field(QUANTITY),
            b: constant(Q::zero()),
            when_le: Box::new(ScalarExpr::Neg { a: field(QUANTITY) }),
            otherwise: field(QUANTITY),
        };
        assert!(has_shape(&size, &fields, &contracts));
        // A quotient that is not pure, with zero for a divisor of zero.
        let per_price = ScalarExpr::DivOr {
            a: field(QUANTITY),
            b: field(PRICE),
            otherwise: constant(Q::zero()),
        };
        assert!(has_shape(
            &per_price,
            &fields,
            &contracts.per(&per_contract().shape())
        ));
        // Zero itself, and zero times anything, fills what takes any dimension.
        let nothing = times(constant(Q::zero()), field(PRICE));
        assert!(matches!(nothing.shape(&fields), Some(Dim::Any)));
        assert!(matches!(nothing.shape(&fields), Some(dim) if dim.is(&amount())));
        assert!(matches!(nothing.shape(&fields), Some(dim) if dim.is(&contracts)));
        // And a product with an input of no unit is still of none.
        assert!(times(constant(Q::zero()), field(UNSTATED))
            .shape(&fields)
            .is_none());
    }

    /// `coefficient · quantity · price · (1 − price / payout)`, rounded up to a cent.
    fn fee(coefficient: Q) -> ScalarExpr<usize> {
        let fraction = Box::new(ScalarExpr::DivOr {
            a: field(PRICE),
            b: field(PAYOUT),
            otherwise: constant(Q::zero()),
        });
        let raw = times(
            times(times(constant(coefficient), field(QUANTITY)), field(PRICE)),
            less(constant(Q::one()), fraction),
        );
        let cent = PosQ::unit_fraction(PosMag::from_u64(100).expect("a hundred is not zero"));
        ScalarExpr::Round {
            mode: Rounding::Up,
            quantum: cent,
            a: raw,
        }
    }

    #[test]
    fn a_fee_over_a_fraction_of_the_payout_is_an_amount() {
        let fields = fields();
        let expr = fee(ratio(7, 200));
        assert!(has_shape(&expr, &fields, &amount()));
        assert!(expr.eval(&fields) == ratio(88, 100));
    }

    /// The formula as a venue prints it, `1 − price`, takes a price from a pure number.
    #[test]
    fn one_less_a_price_has_no_dimension() {
        let fields = fields();
        let naive = less(constant(Q::one()), field(PRICE));
        assert!(naive.shape(&fields).is_none());
        let whole = times(times(constant(ratio(7, 200)), field(QUANTITY)), naive);
        assert!(whole.shape(&fields).is_none());
    }

    #[test]
    fn an_expression_that_reads_an_input_with_no_unit_has_no_dimension() {
        let fields = fields();
        let reads_it = times(field(QUANTITY), field(UNSTATED));
        assert!(reads_it.shape(&fields).is_none());
        // The same product over inputs that each have a unit has one.
        assert!(times(field(QUANTITY), field(PRICE))
            .shape(&fields)
            .is_some());
    }

    #[test]
    fn what_is_compared_and_what_is_chosen_each_need_one_shape() {
        let fields = fields();
        let chosen = |a: usize, b: usize, when_le: usize, otherwise: usize| ScalarExpr::IfLe {
            a: field(a),
            b: field(b),
            when_le: field(when_le),
            otherwise: field(otherwise),
        };
        assert!(has_shape(
            &chosen(PRICE, PAYOUT, PRICE, PAYOUT),
            &fields,
            &per_contract().shape()
        ));
        assert!(chosen(PRICE, QUANTITY, PRICE, PAYOUT)
            .shape(&fields)
            .is_none());
        assert!(chosen(PRICE, PAYOUT, PRICE, QUANTITY)
            .shape(&fields)
            .is_none());
    }

    #[test]
    fn the_value_for_a_zero_divisor_needs_the_quotient_s_shape() {
        let fields = fields();
        let quotient = |otherwise: Box<ScalarExpr<usize>>| ScalarExpr::DivOr {
            a: field(PRICE),
            b: field(PAYOUT),
            otherwise,
        };
        assert!(has_shape(
            &quotient(constant(Q::zero())),
            &fields,
            &Shape::pure()
        ));
        assert!(quotient(field(PRICE)).shape(&fields).is_none());
    }

    #[test]
    fn nearest_rule_delegates_to_rounding_and_opens_exact_ties() {
        use super::{decimal_quantum, NearestRule};
        use crate::opt::Opt;
        // classified(wire_fact): 2 decimal places (cents).
        let cent = decimal_quantum(2);
        // Even hundredth tie: 43813.785 -> HalfUp = 43813.79, HalfEven = 43813.78, TieOpen = {both}.
        let even_tie = ratio(8_762_757, 200);
        let lo = ratio(4_381_378, 100);
        let hi = ratio(4_381_379, 100);
        assert!(NearestRule::HalfUp.admits(&cent, &even_tie, &hi));
        assert!(!NearestRule::HalfUp.admits(&cent, &even_tie, &lo));
        assert!(NearestRule::HalfEven.admits(&cent, &even_tie, &lo));
        assert!(!NearestRule::HalfEven.admits(&cent, &even_tie, &hi));
        assert!(NearestRule::TieOpen.admits(&cent, &even_tie, &lo));
        assert!(NearestRule::TieOpen.admits(&cent, &even_tie, &hi));

        // Strict boundary pullback at k = 43813.79: threshold is 43813.785.
        let b_up = NearestRule::HalfUp.boundary(&cent, &hi, true);
        let b_even = NearestRule::HalfEven.boundary(&cent, &hi, true);
        let b_open = NearestRule::TieOpen.boundary(&cent, &hi, true);
        assert!(b_up.cut == even_tie && b_up.tie_goes_up == Opt::Some { value: true });
        assert!(b_even.cut == even_tie && b_even.tie_goes_up == Opt::Some { value: false });
        assert!(b_open.cut == even_tie && b_open.tie_goes_up == Opt::None);

        // Odd hundredth tie: 42799.995 -> HalfUp and HalfEven both go up to 42800.00.
        let odd_tie = ratio(8_559_999, 200);
        let k_42800 = Q::from_u64(42_800);
        assert!(NearestRule::HalfUp.boundary(&cent, &k_42800, true).tie_goes_up == Opt::Some { value: true });
        assert!(NearestRule::HalfEven.boundary(&cent, &k_42800, true).tie_goes_up == Opt::Some { value: true });
        assert!(NearestRule::TieOpen.boundary(&cent, &k_42800, true).tie_goes_up == Opt::None);
        let knots = NearestRule::pullback_knots(&cent, &k_42800);
        assert!(knots.first == odd_tie);
        assert!(knots.second == Opt::Some { value: ratio(8_560_001, 200) });
    }
}
