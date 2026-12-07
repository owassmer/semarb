//! Claims about amount expressions on figures their sources state: a fee as a venue's schedule
//! gives it, written here as the expression a row would carry, and the value it has.

use exact::amount::{Expr, Inputs, LegCombine, Rounding, ScalarExpr, Scoped};
use exact::num::{PosMag, PosQ, Sign, Q};

fn pos(v: u64) -> PosMag {
    PosMag::from_u64(v).expect("a test's number is not zero")
}

fn rat(num: u64, den: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, num, pos(den))
}

fn neg_rat(num: u64, den: u64) -> Q {
    Q::from_u64_ratio(Sign::Neg, num, pos(den))
}

fn one_in(den: u64) -> PosQ {
    PosQ::unit_fraction(pos(den))
}

/// What a fill states, as a test names it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fill {
    Price,
    Quantity,
}

struct FillOf {
    price: Q,
    quantity: Q,
}

impl Inputs<Fill> for FillOf {
    fn value(&self, input: &Fill) -> Q {
        match input {
            Fill::Price => self.price.clone(),
            Fill::Quantity => self.quantity.clone(),
        }
    }
}

fn input(name: Fill) -> Box<ScalarExpr<Fill>> {
    Box::new(ScalarExpr::Input { name })
}

fn constant(value: Q) -> Box<ScalarExpr<Fill>> {
    Box::new(ScalarExpr::Const { value })
}

fn times(a: Box<ScalarExpr<Fill>>, b: Box<ScalarExpr<Fill>>) -> Box<ScalarExpr<Fill>> {
    Box::new(ScalarExpr::Mul { a, b })
}

/// `coefficient · quantity · price · (1 − price)`, on prices stated as fractions of the payout.
fn quadratic(coefficient: Q) -> Box<ScalarExpr<Fill>> {
    let rest = Box::new(ScalarExpr::Add {
        a: constant(Q::one()),
        b: Box::new(ScalarExpr::Neg {
            a: input(Fill::Price),
        }),
    });
    times(
        times(
            times(constant(coefficient), input(Fill::Quantity)),
            input(Fill::Price),
        ),
        rest,
    )
}

fn rounded(mode: Rounding, quantum: PosQ, a: Box<ScalarExpr<Fill>>) -> ScalarExpr<Fill> {
    ScalarExpr::Round { mode, quantum, a }
}

#[test]
fn rounding_modes_on_positive_and_negative_halves() {
    let unit = PosQ::one();

    // +0.5
    let half = rat(1, 2);
    assert!(Rounding::Down.apply(&unit, &half) == Q::zero());
    assert!(Rounding::Up.apply(&unit, &half) == Q::one());
    assert!(Rounding::HalfUp.apply(&unit, &half) == Q::one());
    assert!(Rounding::HalfEven.apply(&unit, &half) == Q::zero());

    // +1.5
    let one_half = rat(3, 2);
    assert!(Rounding::Down.apply(&unit, &one_half) == Q::one());
    assert!(Rounding::Up.apply(&unit, &one_half) == Q::from_u64(2));
    assert!(Rounding::HalfUp.apply(&unit, &one_half) == Q::from_u64(2));
    assert!(Rounding::HalfEven.apply(&unit, &one_half) == Q::from_u64(2));

    // −0.5 stands a half above −1: a half going up gives 0, and to the even gives 0.
    let neg_half = neg_rat(1, 2);
    assert!(Rounding::Down.apply(&unit, &neg_half) == neg_rat(1, 1));
    assert!(Rounding::Up.apply(&unit, &neg_half) == Q::zero());
    assert!(Rounding::HalfUp.apply(&unit, &neg_half) == Q::zero());
    assert!(Rounding::HalfEven.apply(&unit, &neg_half) == Q::zero());

    // −1.5 stands a half above −2: a half going up gives −1, and to the even gives −2.
    let neg_one_half = neg_rat(3, 2);
    assert!(Rounding::Down.apply(&unit, &neg_one_half) == neg_rat(2, 1));
    assert!(Rounding::Up.apply(&unit, &neg_one_half) == neg_rat(1, 1));
    assert!(Rounding::HalfUp.apply(&unit, &neg_one_half) == neg_rat(1, 1));
    assert!(Rounding::HalfEven.apply(&unit, &neg_one_half) == neg_rat(2, 1));
}

/// Kalshi's schedule of 7 July 2026, for a combination's maker: twice 0.0175 of
/// `C · P · (1 − P)`, rounded up to the cent. A hundred contracts at 50 cents: $0.875, charged
/// $0.88.
#[test]
fn a_quadratic_fee_rounded_up_to_the_cent() {
    let fee = rounded(Rounding::Up, one_in(100), quadratic(rat(7, 200)));
    let fill = FillOf {
        price: rat(1, 2),
        quantity: Q::from_u64(100),
    };
    assert!(fee.eval(&fill) == rat(88, 100));
}

/// The same schedule's rounding for a direct member: the fees of an order's fills are summed
/// exactly and the sum is rounded up to a hundredth of a cent. One contract at 33 cents on the
/// taker's 0.07 is $0.015477; three such fills are charged $0.0465 in all, $0.0155 at each.
#[test]
fn an_order_s_fees_summed_then_rounded_up() {
    let exact = quadratic(rat(7, 100));
    let fill = FillOf {
        price: rat(33, 100),
        quantity: Q::one(),
    };
    let one = exact.eval(&fill);
    assert!(one == rat(15_477, 1_000_000));
    let hundredth_of_a_cent = one_in(10_000);
    let charged_through =
        |fills: u64| Rounding::Up.apply(&hundredth_of_a_cent, &one.mul(&Q::from_u64(fills)));
    assert!(charged_through(1) == rat(155, 10_000));
    assert!(charged_through(2).sub(&charged_through(1)) == rat(155, 10_000));
    assert!(charged_through(3).sub(&charged_through(2)) == rat(155, 10_000));
    assert!(charged_through(3) == rat(465, 10_000));
}

/// A fee of so much a contract, rounded up to the cent: ten contracts at a cent each are ten
/// cents, and five at two cents each are ten cents.
#[test]
fn a_fee_by_the_contract() {
    let by_the_contract = |rate: Q| {
        rounded(
            Rounding::Up,
            one_in(100),
            times(constant(rate), input(Fill::Quantity)),
        )
    };
    let ten = FillOf {
        price: rat(47, 100),
        quantity: Q::from_u64(10),
    };
    let five = FillOf {
        price: rat(60, 100),
        quantity: Q::from_u64(5),
    };
    assert!(by_the_contract(rat(1, 100)).eval(&ten) == rat(10, 100));
    assert!(by_the_contract(rat(2, 100)).eval(&five) == rat(10, 100));
}

/// A quotient says what it is at a divisor of zero, and is the quotient at every other.
#[test]
fn a_quotient_states_its_value_at_zero() {
    let quotient = ScalarExpr::DivOr {
        a: input(Fill::Quantity),
        b: input(Fill::Price),
        otherwise: constant(neg_rat(7, 1)),
    };
    let at = |price: Q| {
        quotient.eval(&FillOf {
            price,
            quantity: Q::from_u64(3),
        })
    };
    assert!(at(Q::zero()) == neg_rat(7, 1));
    assert!(at(rat(1, 2)) == Q::from_u64(6));
    assert!(at(neg_rat(3, 4)) == neg_rat(4, 1));
}

/// What a leg states.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Leg {
    Ratio,
    Determined,
}

struct LegOf {
    ratio: Q,
    determined: Q,
}

impl Inputs<Leg> for LegOf {
    fn value(&self, input: &Leg) -> Q {
        match input {
            Leg::Ratio => self.ratio.clone(),
            Leg::Determined => self.determined.clone(),
        }
    }
}

/// The quantity times the sum, over the legs, of each leg's ratio times what it was determined
/// at: a leg's inputs are read inside the aggregation and the cause's outside it.
#[test]
fn an_aggregation_over_legs() {
    let over_legs = |combine: LegCombine, empty_value: Q| Expr::Mul {
        a: Box::new(Expr::Input {
            name: Fill::Quantity,
        }),
        b: Box::new(Expr::OverLegs {
            combine,
            empty_value,
            body: ScalarExpr::Mul {
                a: Box::new(ScalarExpr::Input {
                    name: Scoped::Leg { input: Leg::Ratio },
                }),
                b: Box::new(ScalarExpr::Input {
                    name: Scoped::Leg {
                        input: Leg::Determined,
                    },
                }),
            },
        }),
    };
    let fill = FillOf {
        price: Q::zero(),
        quantity: Q::from_u64(4),
    };
    let legs = [
        LegOf {
            ratio: Q::one(),
            determined: Q::one(),
        },
        LegOf {
            ratio: rat(1, 2),
            determined: Q::one(),
        },
    ];
    let none: [LegOf; 0] = [];
    assert!(over_legs(LegCombine::Sum, Q::zero()).eval(&fill, &legs) == Q::from_u64(6));
    assert!(over_legs(LegCombine::Product, Q::one()).eval(&fill, &legs) == Q::from_u64(2));
    assert!(over_legs(LegCombine::Least, Q::zero()).eval(&fill, &legs) == Q::from_u64(2));
    assert!(over_legs(LegCombine::Greatest, Q::zero()).eval(&fill, &legs) == Q::from_u64(4));
    // With no leg the aggregation is the value the expression states for that.
    assert!(over_legs(LegCombine::Sum, rat(5, 2)).eval(&fill, &none) == Q::from_u64(10));
}
