//! Primary-source worked examples and mathematical invariant tests for `exact::{num, amount, fees}`.
//!
//! Uses explicit `assert!(lhs == rhs)` because `exact` intentionally omits `core::fmt::Debug` on
//! its proved types so Aeneas extracts zero `core::fmt` external templates.

use exact::amount::{
    CauseEnv, CauseInput, Expr, LegCombine, LegEnv, LegInput, LegScalarExpr, LegScopeInput,
    Quantum, Rounding,
};
use exact::fees::{
    accumulated_round_up_step, capped_bankers_step, eval_scalar_expr, linear_funding_requirement,
    per_contract_fee, quadratic_exact_fee, quadratic_fee_expr,
};
use exact::num::{Cmp, Mag, PosMag, Sign, Q};

fn pos(v: u64) -> PosMag {
    PosMag::from_u64(v).expect("nonzero denominator")
}

fn rat(num: u64, den: u64) -> Q {
    Q::from_u64_ratio(Sign::NonNeg, num, pos(den))
}

fn neg_rat(num: u64, den: u64) -> Q {
    Q::from_u64_ratio(Sign::Neg, num, pos(den))
}

#[test]
fn wide_promotion_and_exact_division_preserve_value() {
    let max64 = Mag::from_u64(u64::MAX);
    let one = Mag::one();
    let promoted = max64.add(&one);
    assert!(matches!(promoted, Mag::Wide { .. }));
    assert!(promoted.sub_ge(&one) == max64);

    // Product exceeding u128::MAX: (2^64)^3 = 2^192
    let two_64 = promoted.clone();
    let two_128 = two_64.mul(&two_64);
    let two_192 = two_128.mul(&two_64);
    let dr = two_192.div_rem(&two_64);
    assert!(dr.quot == two_128);
    assert!(dr.rem.is_zero());

    // Wide / Wide with non-zero remainder
    let dividend = two_192.add(&Mag::from_u64(12345));
    let divisor = two_128.add(&Mag::from_u64(7));
    let dr2 = dividend.div_rem(&divisor);
    let recon = dr2.quot.mul(&divisor).add(&dr2.rem);
    assert!(recon == dividend);
    assert!(dr2.rem.compare(&divisor) == Cmp::Less);

    // Rational reduction across Wide numerator/denominator
    let wide_q = Q::from_ratio(
        Sign::NonNeg,
        two_192,
        PosMag::from_mag(two_128).expect("2^128 is positive"),
    );
    assert!(wide_q == Q::from_ratio(Sign::NonNeg, two_64, PosMag::one()));
}

#[test]
fn rounding_modes_match_lean_spec_on_positive_and_negative_ties() {
    let q1 = Quantum::one();

    // +0.5
    let half = rat(1, 2);
    assert!(Rounding::Down.apply(&q1, &half) == Q::zero());
    assert!(Rounding::Up.apply(&q1, &half) == Q::one());
    assert!(Rounding::HalfUp.apply(&q1, &half) == Q::one());
    assert!(Rounding::HalfEven.apply(&q1, &half) == Q::zero());

    // +1.5
    let one_half = rat(3, 2);
    assert!(Rounding::Down.apply(&q1, &one_half) == Q::one());
    assert!(Rounding::Up.apply(&q1, &one_half) == Q::from_u64(2));
    assert!(Rounding::HalfUp.apply(&q1, &one_half) == Q::from_u64(2));
    assert!(Rounding::HalfEven.apply(&q1, &one_half) == Q::from_u64(2));

    // -0.5: floor = -1, frac = +0.5 -> HalfUp = 0, HalfEven = 0 (even)
    let neg_half = neg_rat(1, 2);
    assert!(Rounding::Down.apply(&q1, &neg_half) == neg_rat(1, 1));
    assert!(Rounding::Up.apply(&q1, &neg_half) == Q::zero());
    assert!(Rounding::HalfUp.apply(&q1, &neg_half) == Q::zero());
    assert!(Rounding::HalfEven.apply(&q1, &neg_half) == Q::zero());

    // -1.5: floor = -2, frac = +0.5 -> HalfUp = -1, HalfEven = -2 (even)
    let neg_one_half = neg_rat(3, 2);
    assert!(Rounding::Down.apply(&q1, &neg_one_half) == neg_rat(2, 1));
    assert!(Rounding::Up.apply(&q1, &neg_one_half) == neg_rat(1, 1));
    assert!(Rounding::HalfUp.apply(&q1, &neg_one_half) == neg_rat(1, 1));
    assert!(Rounding::HalfEven.apply(&q1, &neg_one_half) == neg_rat(2, 1));
}

#[test]
fn kalshi_combo_maker_and_centicent_accumulator_primary_examples() {
    // Primary source (2026-12-07-fee-sources.md §1):
    // KXMVE combo maker: M=2 * 0.0175 = 0.035 = 7/200.
    // 100 contracts at P = 0.50: exact = 0.875, rounded up to $0.01 = $0.88.
    let cent = Quantum::unit_fraction(pos(100));
    let coeff = rat(7, 200);
    let expr = quadratic_fee_expr(coeff, Rounding::Up, cent);
    let env = CauseEnv {
        fill_price: rat(1, 2),
        fill_qty: Q::from_u64(100),
        fill_notional: Q::from_u64(50),
        fill_multiplier: Q::one(),
        series_multiplier: Q::from_u64(2),
        prior_exact_sum: Q::zero(),
        prior_charged_sum: Q::zero(),
        prior_qty_at_price: Q::zero(),
        pass_one_net: Q::zero(),
        period_duration_ns: Q::zero(),
    };
    assert!(eval_scalar_expr(&expr, &env) == rat(88, 100));

    // Direct member $0.0001 centicent accumulator across three partial fills of 1 contract at P = 0.33,
    // standard taker coeff = 0.07 = 7/100:
    // exact per fill = 0.07 * 1 * 0.33 * 0.67 = 0.015477.
    let centicent = Quantum::unit_fraction(pos(10_000));
    let taker_coeff = rat(7, 100);
    let f1_exact = quadratic_exact_fee(&taker_coeff, &rat(33, 100), &Q::one());
    let s1 = accumulated_round_up_step(&centicent, &Q::zero(), &Q::zero(), &f1_exact);
    assert!(s1.charged_fee == rat(155, 10_000));
    let s2 =
        accumulated_round_up_step(&centicent, &s1.next_exact_sum, &s1.next_charged_sum, &f1_exact);
    assert!(s2.charged_fee == rat(155, 10_000));
    let s3 =
        accumulated_round_up_step(&centicent, &s2.next_exact_sum, &s2.next_charged_sum, &f1_exact);
    assert!(s3.charged_fee == rat(155, 10_000));
    assert!(s3.next_charged_sum == rat(465, 10_000));
    assert!(s3.next_charged_sum == Rounding::Up.apply(&centicent, &s3.next_exact_sum));
}

#[test]
fn pmus_bankers_multi_fill_cap_reduces_but_never_increases() {
    // Primary source (2026-12-07-fee-sources.md §2):
    // Banker's rounding to $0.01; cumulative commission never exceeds banker's rounding of cumulative exact fee.
    let cent = Quantum::unit_fraction(pos(100));
    let f = rat(6, 1000);
    let s1 = capped_bankers_step(&cent, &Q::zero(), &Q::zero(), &f);
    assert!(s1.charged_fee == rat(1, 100));
    let s2 = capped_bankers_step(&cent, &s1.next_exact_sum, &s1.next_charged_sum, &f);
    assert!(s2.charged_fee == Q::zero());
    let s3 = capped_bankers_step(&cent, &s2.next_exact_sum, &s2.next_charged_sum, &f);
    assert!(s3.charged_fee == rat(1, 100));
    assert!(s3.next_charged_sum == rat(2, 100));
}

#[test]
fn forecastex_cme_and_over_legs_evaluation() {
    let cent = Quantum::unit_fraction(pos(100));
    // ForecastEx $0.01/ct, qty=10, limit=$0.47 -> fee=$0.10, funding=$4.80
    let fx_fee = per_contract_fee(&rat(1, 100), &Q::from_u64(10), Rounding::Up, &cent);
    assert!(fx_fee == rat(10, 100));
    let fx_need = linear_funding_requirement(&rat(47, 100), &rat(1, 100), &Q::from_u64(10));
    assert!(fx_need == rat(480, 100));

    // CME Event Contract $0.02/ct, qty=5, limit=$0.60 -> fee=$0.10, funding=$3.10
    let cme_fee = per_contract_fee(&rat(2, 100), &Q::from_u64(5), Rounding::Up, &cent);
    assert!(cme_fee == rat(10, 100));
    let cme_need = linear_funding_requirement(&rat(60, 100), &rat(2, 100), &Q::from_u64(5));
    assert!(cme_need == rat(310, 100));

    // Multi-leg Expr::OverLegs: sum over legs of (leg_ratio * leg_determined) * fill_qty
    let env = CauseEnv {
        fill_price: Q::zero(),
        fill_qty: Q::from_u64(4),
        fill_notional: Q::zero(),
        fill_multiplier: Q::one(),
        series_multiplier: Q::one(),
        prior_exact_sum: Q::zero(),
        prior_charged_sum: Q::zero(),
        prior_qty_at_price: Q::zero(),
        pass_one_net: Q::zero(),
        period_duration_ns: Q::zero(),
    };
    let legs = [
        LegEnv {
            leg_ratio: Q::one(),
            leg_price: rat(4, 10),
            leg_qty: Q::one(),
            leg_determined: Q::one(),
        },
        LegEnv {
            leg_ratio: rat(1, 2),
            leg_price: rat(6, 10),
            leg_qty: Q::one(),
            leg_determined: Q::one(),
        },
    ];
    let expr = Expr::Mul {
        a: Box::new(Expr::Input {
            name: CauseInput::FillQty,
        }),
        b: Box::new(Expr::OverLegs {
            combine: LegCombine::Sum,
            empty_value: Q::zero(),
            body: LegScalarExpr::Mul {
                a: Box::new(LegScalarExpr::Input {
                    name: LegScopeInput::Leg {
                        input: LegInput::LegRatio,
                    },
                }),
                b: Box::new(LegScalarExpr::Input {
                    name: LegScopeInput::Leg {
                        input: LegInput::LegDetermined,
                    },
                }),
            },
        }),
    };
    assert!(expr.eval(&env, &legs) == Q::from_u64(6));
}
