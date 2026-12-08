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
//! - a constant written in an expression is a pure number;
//! - an input has the shape its environment gives it (`Shapes`);
//! - addition, the lesser and the greater of two, and the two results of `IfLe` need one shape,
//!   and have it; the two sides `IfLe` compares need one shape too;
//! - a product has the product of the shapes, a quotient their quotient, and the value `DivOr`
//!   gives for a divisor of zero needs the quotient's shape;
//! - negation and rounding keep the shape.
//!
//! An expression that keeps these has one dimension, and one that breaks any of them, or reads an
//! input that has no shape, has none. A row or a term whose expression has none is not a
//! description.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::num::{Cmp, Part, PosQ, Sign, Q};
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

/// The shapes of two parts, where each has one.
struct Pair {
    left: Shape,
    right: Shape,
}

fn pair(left: Option<Shape>, right: Option<Shape>) -> Option<Pair> {
    match left {
        None => None,
        Some(left) => match right {
            None => None,
            Some(right) => Some(Pair { left, right }),
        },
    }
}

/// The one shape two parts have, where they have one.
fn one_shape(left: Option<Shape>, right: Option<Shape>) -> Option<Shape> {
    match pair(left, right) {
        None => None,
        Some(both) => {
            if both.left.same(&both.right) {
                Some(both.left)
            } else {
                None
            }
        }
    }
}

/// The shape of a product of two parts.
fn product_shape(left: Option<Shape>, right: Option<Shape>) -> Option<Shape> {
    match pair(left, right) {
        None => None,
        Some(both) => Some(both.left.times(&both.right)),
    }
}

/// The shape of a quotient of two parts.
fn quotient_shape(left: Option<Shape>, right: Option<Shape>) -> Option<Shape> {
    match pair(left, right) {
        None => None,
        Some(both) => Some(both.left.per(&both.right)),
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
    pub fn shape<S: Shapes<I>>(&self, shapes: &S) -> Option<Shape> {
        match self {
            ScalarExpr::Const { value: _ } => Some(Shape::pure()),
            ScalarExpr::Input { name } => shapes.shape(name),
            ScalarExpr::Add { a, b } => one_shape(a.shape(shapes), b.shape(shapes)),
            ScalarExpr::Least { a, b } => one_shape(a.shape(shapes), b.shape(shapes)),
            ScalarExpr::Greatest { a, b } => one_shape(a.shape(shapes), b.shape(shapes)),
            ScalarExpr::Mul { a, b } => product_shape(a.shape(shapes), b.shape(shapes)),
            ScalarExpr::Neg { a } => a.shape(shapes),
            ScalarExpr::DivOr { a, b, otherwise } => one_shape(
                quotient_shape(a.shape(shapes), b.shape(shapes)),
                otherwise.shape(shapes),
            ),
            ScalarExpr::IfLe {
                a,
                b,
                when_le,
                otherwise,
            } => match one_shape(a.shape(shapes), b.shape(shapes)) {
                Some(_) => one_shape(when_le.shape(shapes), otherwise.shape(shapes)),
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

    use super::{Inputs, Rounding, ScalarExpr, Shapes};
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

    /// The expression has this shape.
    fn has_shape(expr: &ScalarExpr<usize>, fields: &Fields, expected: &Shape) -> bool {
        match expr.shape(fields) {
            Some(shape) => shape.same(expected),
            None => false,
        }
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
}
