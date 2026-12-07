//! Amount expressions.
//!
//! An amount expression states a fee, a margin requirement, a contract's flow, or how a field of
//! a message becomes an entry's number, in exact rationals. It is `Amount.lean`'s `ScalarExpr ι`
//! and `Expr ι κ`, with the same constructors, over whatever inputs its user has: a term's inputs
//! are what a cause supplies, a row's are the fields it binds.
//!
//! Evaluation is total:
//!
//! - a rounding quantum is positive by type (`Quantum`);
//! - division carries its own branch for a divisor of zero (`DivOr`);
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
//! An expression that breaks one of these has no dimension, and the row or term that carries it is
//! refused where it is compiled.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::num::{Cmp, Mag, PosMag, Sign, Q};
use crate::unit::Shape;

/// A positive rational: a step amounts are rounded to, a unit's scale.
#[derive(Clone, PartialEq, Eq)]
pub struct Quantum {
    value: Q,
}

impl Quantum {
    /// The quantum of this value, where the value is positive.
    pub fn from_q(value: Q) -> Option<Quantum> {
        if value.is_positive() {
            Some(Quantum { value })
        } else {
            None
        }
    }

    /// One over a positive whole number.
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
    /// `x` rounded to a multiple of `quantum`.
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

/// The dimension of an expression, or why it has none.
#[derive(Clone)]
pub enum Dimensioned {
    /// It has this shape.
    Of { shape: Shape },
    /// Two parts that need one shape have two.
    Unequal,
    /// It reads an input that has no shape.
    Unknown,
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
        quantum: Quantum,
        a: Box<ScalarExpr<I>>,
    },
}

/// The shapes of two parts, or why one of them has none. An unknown input is reported before an
/// inequality, since the inequality may be its consequence.
enum Pair {
    Both { left: Shape, right: Shape },
    Unequal,
    Unknown,
}

fn pair(left: Dimensioned, right: Dimensioned) -> Pair {
    match (left, right) {
        (Dimensioned::Of { shape: left }, Dimensioned::Of { shape: right }) => {
            Pair::Both { left, right }
        }
        (Dimensioned::Unknown, Dimensioned::Of { shape: _ })
        | (Dimensioned::Of { shape: _ }, Dimensioned::Unknown)
        | (Dimensioned::Unknown, Dimensioned::Unknown)
        | (Dimensioned::Unknown, Dimensioned::Unequal)
        | (Dimensioned::Unequal, Dimensioned::Unknown) => Pair::Unknown,
        (Dimensioned::Unequal, Dimensioned::Of { shape: _ })
        | (Dimensioned::Of { shape: _ }, Dimensioned::Unequal)
        | (Dimensioned::Unequal, Dimensioned::Unequal) => Pair::Unequal,
    }
}

/// The one shape two parts have, where they have one.
fn one_shape(left: Dimensioned, right: Dimensioned) -> Dimensioned {
    match pair(left, right) {
        Pair::Both { left, right } => {
            if left.same(&right) {
                Dimensioned::Of { shape: left }
            } else {
                Dimensioned::Unequal
            }
        }
        Pair::Unequal => Dimensioned::Unequal,
        Pair::Unknown => Dimensioned::Unknown,
    }
}

/// The shape of a product of two parts.
fn product_shape(left: Dimensioned, right: Dimensioned) -> Dimensioned {
    match pair(left, right) {
        Pair::Both { left, right } => Dimensioned::Of {
            shape: left.times(&right),
        },
        Pair::Unequal => Dimensioned::Unequal,
        Pair::Unknown => Dimensioned::Unknown,
    }
}

/// The shape of a quotient of two parts.
fn quotient_shape(left: Dimensioned, right: Dimensioned) -> Dimensioned {
    match pair(left, right) {
        Pair::Both { left, right } => Dimensioned::Of {
            shape: left.per(&right),
        },
        Pair::Unequal => Dimensioned::Unequal,
        Pair::Unknown => Dimensioned::Unknown,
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
            ScalarExpr::DivOr { a, b, otherwise } => {
                let divisor = b.eval(env);
                if divisor.is_zero() {
                    otherwise.eval(env)
                } else {
                    a.eval(env).div_or(&divisor, &Q::zero())
                }
            }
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

    /// The expression's dimension, by the rules at the head of this module.
    pub fn shape<S: Shapes<I>>(&self, shapes: &S) -> Dimensioned {
        match self {
            ScalarExpr::Const { value: _ } => Dimensioned::Of {
                shape: Shape::pure(),
            },
            ScalarExpr::Input { name } => match shapes.shape(name) {
                Some(shape) => Dimensioned::Of { shape },
                None => Dimensioned::Unknown,
            },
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
                Dimensioned::Of { shape: _ } => {
                    one_shape(when_le.shape(shapes), otherwise.shape(shapes))
                }
                Dimensioned::Unequal => Dimensioned::Unequal,
                Dimensioned::Unknown => Dimensioned::Unknown,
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
        quantum: Quantum,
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
            Expr::DivOr { a, b, otherwise } => {
                let divisor = b.eval(env, legs);
                if divisor.is_zero() {
                    otherwise.eval(env, legs)
                } else {
                    a.eval(env, legs).div_or(&divisor, &Q::zero())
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

    use super::{Dimensioned, Inputs, Quantum, Rounding, ScalarExpr, Shapes};
    use crate::name::Names;
    use crate::num::{PosMag, Sign, Q};
    use crate::unit::{Denominator, Dimension, Kind, Shape, Unit};

    /// Fields by number, each with a value and, where it is known, a unit.
    struct Fields {
        values: Vec<Q>,
        units: Vec<Option<Unit>>,
    }

    impl Inputs<usize> for Fields {
        fn value(&self, input: &usize) -> Q {
            self.values[*input].clone()
        }
    }

    impl Shapes<usize> for Fields {
        fn shape(&self, input: &usize) -> Option<Shape> {
            self.units[*input].as_ref().map(Unit::shape)
        }
    }

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(
            Sign::NonNeg,
            numer,
            PosMag::from_u64(denom).expect("a test's denominator is positive"),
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

    /// 100 contracts at $0.50 on a $1 payout, and a fourth field with no unit.
    fn fields() -> (Fields, crate::name::Asset) {
        let mut names = Names::empty();
        let registry = names.registry(b"asset");
        let dollars = names.asset(registry, b"USD");
        let per_contract = |scale: Quantum| {
            Unit::of(
                Dimension::Asset { asset: dollars },
                Denominator::Of {
                    dimension: Dimension::Contracts,
                },
                scale,
            )
        };
        let fields = Fields {
            values: vec![Q::from_u64(100), ratio(1, 2), Q::one(), Q::one()],
            units: vec![
                Some(Unit::of(Dimension::Contracts, Denominator::One, Quantum::one())),
                Some(per_contract(Quantum::one())),
                Some(per_contract(Quantum::one())),
                None,
            ],
        };
        (fields, dollars)
    }

    fn kind_of(expr: &ScalarExpr<usize>, fields: &Fields) -> Option<Kind> {
        match expr.shape(fields) {
            Dimensioned::Of { shape } => Some(shape.kind()),
            Dimensioned::Unequal | Dimensioned::Unknown => None,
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
        let cent = Quantum::unit_fraction(PosMag::from_u64(100).expect("a hundred is positive"));
        ScalarExpr::Round {
            mode: Rounding::Up,
            quantum: cent,
            a: raw,
        }
    }

    #[test]
    fn a_fee_over_a_fraction_of_the_payout_is_an_amount() {
        let (fields, dollars) = fields();
        let expr = fee(ratio(7, 200));
        assert!(kind_of(&expr, &fields) == Some(Kind::Asset { asset: dollars }));
        assert!(expr.eval(&fields) == ratio(88, 100));
    }

    /// The formula as a venue prints it, `1 − price`, takes a price from a pure number.
    #[test]
    fn one_less_a_price_has_no_dimension() {
        let (fields, _) = fields();
        let naive = less(constant(Q::one()), field(PRICE));
        assert!(matches!(naive.shape(&fields), Dimensioned::Unequal));
        let whole = times(times(constant(ratio(7, 200)), field(QUANTITY)), naive);
        assert!(matches!(whole.shape(&fields), Dimensioned::Unequal));
    }

    #[test]
    fn an_input_with_no_unit_gives_no_dimension_and_is_reported_first() {
        let (fields, _) = fields();
        let reads_it = times(field(QUANTITY), field(UNSTATED));
        assert!(matches!(reads_it.shape(&fields), Dimensioned::Unknown));
        let and_unequal = Box::new(ScalarExpr::Add {
            a: less(constant(Q::one()), field(PRICE)),
            b: field(UNSTATED),
        });
        assert!(matches!(and_unequal.shape(&fields), Dimensioned::Unknown));
    }

    #[test]
    fn what_is_compared_and_what_is_chosen_each_need_one_shape() {
        let (fields, dollars) = fields();
        let chosen = |a: usize, b: usize, when_le: usize, otherwise: usize| ScalarExpr::IfLe {
            a: field(a),
            b: field(b),
            when_le: field(when_le),
            otherwise: field(otherwise),
        };
        assert!(
            kind_of(&chosen(PRICE, PAYOUT, PRICE, PAYOUT), &fields)
                == Some(Kind::AssetPerContract { asset: dollars })
        );
        assert!(matches!(
            chosen(PRICE, QUANTITY, PRICE, PAYOUT).shape(&fields),
            Dimensioned::Unequal
        ));
        assert!(matches!(
            chosen(PRICE, PAYOUT, PRICE, QUANTITY).shape(&fields),
            Dimensioned::Unequal
        ));
    }

    #[test]
    fn the_value_for_a_zero_divisor_needs_the_quotient_s_shape() {
        let (fields, _) = fields();
        let quotient = |otherwise: Box<ScalarExpr<usize>>| ScalarExpr::DivOr {
            a: field(PRICE),
            b: field(PAYOUT),
            otherwise,
        };
        assert!(kind_of(&quotient(constant(Q::zero())), &fields) == Some(Kind::Pure));
        assert!(matches!(
            quotient(field(PRICE)).shape(&fields),
            Dimensioned::Unequal
        ));
    }
}
