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

#[test]
fn authority_funding_and_certificate_enforce_all_live_gates() {
    use exact::authority::{
        check_live_dispatch_authorized, check_recovery_dispatch_authorized, ActScope,
        AuthorityVerdict, ClaimBasis, DistressedRecoveryMandate, Mandate, MandateBounds,
        MandateUsage, StopInstruction, StopScope, UtcBucket,
    };
    use exact::certificate::{
        check_binary_kl_risk_budget, check_certified_floor, CheckerVerdict, REASON_EMPTY_WORLDS,
    };
    use exact::funding::{
        check_prefix_funded, check_sequence_prefix_funded, FeeSchedule, FundingStep,
        PrefixFundingVerdict, SequenceFundingVerdict, Side,
    };

    let q_centicent = Quantum::unit_fraction(PosMag::from_u64(10_000).unwrap());
    let hard_cap = Q::from_u64(20);
    let act_kalshi = ActScope::OrderOnRoute {
        account_id: 2,
        route_id: 20,
        protocol_id: 200,
        step_id: 2000,
    };
    let act_exercise = ActScope::Exercise {
        account_id: 2,
        agreement_id: 99,
        provision_id: 7,
    };

    let base_mandate = Mandate {
        mandate_id: 1,
        issuer_id: 42,
        issued_at_cut: 100,
        covered_acts: vec![act_kalshi],
        bounds: MandateBounds {
            max_loss: Q::from_u64(20),
            max_notional_per_act: Q::from_u64(10),
            max_attempts: 5,
            valid_from: UtcBucket {
                ticks_ns: 1_000,
                step_ns: 1,
            },
            valid_until: UtcBucket {
                ticks_ns: 2_000,
                step_ns: 1,
            },
            admits_risk_budgeted: true,
            risk_budget_limit: Q::from_u64(20),
        },
    };
    let good_utc = UtcBucket {
        ticks_ns: 1_500,
        step_ns: 1,
    };

    // 1. $20.01 mandate exceeds $20 hard cap -> RefusedInvalidBounds
    let mut bad_cap = base_mandate.clone();
    bad_cap.bounds.max_loss = rat(2001, 100);
    assert!(
        check_live_dispatch_authorized(
            42,
            &[bad_cap],
            &[],
            &[],
            act_kalshi,
            120,
            good_utc,
            &Q::from_u64(5),
            &Q::from_u64(5),
            &ClaimBasis::Certified,
            &[1],
            &[999],
            &hard_cap,
        ) == AuthorityVerdict::RefusedInvalidBounds
    );

    // 2. Coarse straddling dispatch instant (step_ns=600 -> 1500+600=2100 > 2001) -> RefusedOutsideTimeWindow
    let straddling_utc = UtcBucket {
        ticks_ns: 1_500,
        step_ns: 600,
    };
    assert!(
        check_live_dispatch_authorized(
            42,
            core::slice::from_ref(&base_mandate),
            &[],
            &[],
            act_kalshi,
            120,
            straddling_utc,
            &Q::from_u64(5),
            &Q::from_u64(5),
            &ClaimBasis::Certified,
            &[1],
            &[999],
            &hard_cap,
        ) == AuthorityVerdict::RefusedOutsideTimeWindow
    );

    // 3. PMUS Rule 5.3(n)(vii) barred lineage class -> RefusedBarredLineage
    assert!(
        check_live_dispatch_authorized(
            42,
            core::slice::from_ref(&base_mandate),
            &[],
            &[],
            act_kalshi,
            120,
            good_utc,
            &Q::from_u64(5),
            &Q::from_u64(5),
            &ClaimBasis::Certified,
            &[1, 999],
            &[999],
            &hard_cap,
        ) == AuthorityVerdict::RefusedBarredLineage
    );

    // 4. Exercise without mandate coverage -> RefusedNoMatchingMandate (no Option bypass!)
    assert!(
        check_live_dispatch_authorized(
            42,
            core::slice::from_ref(&base_mandate),
            &[],
            &[],
            act_exercise,
            120,
            good_utc,
            &Q::from_u64(5),
            &Q::from_u64(5),
            &ClaimBasis::Certified,
            &[1],
            &[999],
            &hard_cap,
        ) == AuthorityVerdict::RefusedNoMatchingMandate
    );

    // 5. Active stop blocks dispatch -> RefusedStopped
    let stop = StopInstruction {
        stop_id: 7,
        issuer_id: 42,
        issued_at_cut: 110,
        scope: StopScope::Account { account_id: 2 },
    };
    assert!(
        check_live_dispatch_authorized(
            42,
            core::slice::from_ref(&base_mandate),
            &[stop],
            &[],
            act_kalshi,
            120,
            good_utc,
            &Q::from_u64(5),
            &Q::from_u64(5),
            &ClaimBasis::Certified,
            &[1],
            &[999],
            &hard_cap,
        ) == AuthorityVerdict::RefusedStopped
    );

    // 6. Clean dispatch under $20 cap -> AuthorizedLive
    let usage = MandateUsage {
        mandate_id: 1,
        attempts_used: 1,
        cumulative_worst_loss: Q::from_u64(5),
    };
    assert!(
        check_live_dispatch_authorized(
            42,
            core::slice::from_ref(&base_mandate),
            &[],
            &[usage],
            act_kalshi,
            120,
            good_utc,
            &Q::from_u64(5),
            &Q::from_u64(5),
            &ClaimBasis::RiskBudgeted {
                downside_budget: Q::from_u64(5),
            },
            &[1],
            &[999],
            &hard_cap,
        ) == AuthorityVerdict::AuthorizedLive { mandate_id: 1 }
    );

    // 7. Distressed recovery mandate authorizes exercise reduction explicitly
    let rec = DistressedRecoveryMandate {
        mandate_id: 9,
        issuer_id: 42,
        account_id: 2,
        issued_at_cut: 105,
        permitted_reductions: vec![act_exercise],
        max_recovery_loss: Q::from_u64(2),
        valid_until: UtcBucket {
            ticks_ns: 2_000,
            step_ns: 1,
        },
    };
    assert!(
        check_recovery_dispatch_authorized(42, &[rec], 2, act_exercise, 120, good_utc, &Q::one())
            == AuthorityVerdict::AuthorizedRecovery { mandate_id: 9 }
    );

    // 8. Kalshi KXMVE two-pass prefix trap ($5.10 cash, 10 ct @ $0.50 -> pass0 fee $0.175 -> $5.175 > $5.10!)
    let kxmve_step = FundingStep {
        buy_only_venue: false,
        side: Side::Buy,
        limit_price: rat(50, 100),
        qty: Q::from_u64(10),
        schedule: FeeSchedule::TwoPassQuadraticRoundUp {
            pass0_coeff: rat(7, 100),
            pass1_coeff: rat(7, 200),
            quantum: q_centicent.clone(),
        },
    };
    assert!(matches!(
        check_prefix_funded(&rat(510, 100), &kxmve_step),
        PrefixFundingVerdict::RefusedPrefixCashDeficit { .. }
    ));

    // 9. ForecastEx buy-only SELL rejected
    let fx_sell = FundingStep {
        buy_only_venue: true,
        side: Side::Sell,
        limit_price: rat(50, 100),
        qty: Q::from_u64(5),
        schedule: FeeSchedule::Zero,
    };
    assert!(
        check_prefix_funded(&Q::from_u64(59), &fx_sell)
            == PrefixFundingVerdict::RefusedBuyOnlyVenue
    );

    // 10. Clean multi-leg sequence funded through every prefix
    let leg_buy = FundingStep {
        buy_only_venue: false,
        side: Side::Buy,
        limit_price: rat(45, 100),
        qty: Q::from_u64(10),
        schedule: FeeSchedule::Zero,
    };
    let seq = check_sequence_prefix_funded(&rat(226911, 10000), &[leg_buy.clone(), leg_buy]);
    assert!(matches!(seq, SequenceFundingVerdict::FundedSequence { .. }));

    // 11. Certificate: empty worlds rejected; non-exhaustive 0-payout basket refuted with counterexample idx!
    assert!(
        check_certified_floor(&[], &rat(95, 100), &Q::zero())
            == CheckerVerdict::RejectedMissingEvidence {
                reason_code: REASON_EMPTY_WORLDS,
            }
    );
    assert!(
        check_certified_floor(&[Q::one(), Q::one(), Q::zero()], &rat(95, 100), &Q::zero())
            == CheckerVerdict::Refuted {
                counterexample_idx: 2,
                realized_or_worst_net: Q::zero().sub(&rat(95, 100)),
                worst_case_downside: rat(95, 100),
            }
    );
    assert!(
        check_certified_floor(&[Q::one(), Q::one()], &rat(95, 100), &rat(1, 100))
            == CheckerVerdict::CertifiedEstablished {
                certified_floor: rat(5, 100),
            }
    );

    // 12. KL-ball risk-budgeted check: p_emp=0.70, outer_d=0.10 -> p_lo=0.60 > limit=0.50, fee=0 -> edge=+$1.00 on 10 ct!
    assert!(
        check_binary_kl_risk_budget(
            &rat(70, 100),
            &rat(10, 100),
            Side::Buy,
            &rat(50, 100),
            &Q::from_u64(10),
            &Q::zero(),
            &rat(1, 10),
            &Q::from_u64(6),
        ) == CheckerVerdict::RiskBudgetedEstablished {
            min_expected_net: Q::one(),
            worst_case_downside: Q::from_u64(5),
        }
    );

    // 13. sierra-prelive-0f4e914 §4 control: Kalshi 2 ct @ $0.47 (M=0.07) under 200 x 0.01-ct
    //     microdollar-rounded fills incurs >= $0.9750 total debit -> $0.9749 cash MUST be refused!
    let kalshi_frac_step = FundingStep {
        buy_only_venue: false,
        side: Side::Buy,
        limit_price: rat(47, 100),
        qty: Q::from_u64(2),
        schedule: FeeSchedule::QuadraticRoundUp {
            coeff: rat(7, 100),
            quantum: q_centicent,
        },
    };
    assert!(matches!(
        check_prefix_funded(&rat(9749, 10_000), &kalshi_frac_step),
        PrefixFundingVerdict::RefusedPrefixCashDeficit { .. }
    ));
    assert!(matches!(
        check_prefix_funded(&rat(9751, 10_000), &kalshi_frac_step),
        PrefixFundingVerdict::Funded { .. }
    ));

    // 14. sierra-prelive-0f4e914 §4 control: PMUS gross taker 5 ct @ $0.50 incurs $0.09 gross debit
    //     upfront -> worst_prefix_fee MUST be >= $0.09 ($0.18 partition bound)!
    let pmus_gross_step = FundingStep {
        buy_only_venue: false,
        side: Side::Buy,
        limit_price: rat(50, 100),
        qty: Q::from_u64(5),
        schedule: FeeSchedule::QuadraticCappedBankers {
            coeff: rat(695, 10_000),
            quantum: Quantum::unit_fraction(PosMag::from_u64(100).unwrap()),
        },
    };
    match check_prefix_funded(&Q::from_u64(10), &pmus_gross_step) {
        PrefixFundingVerdict::Funded {
            expected_fee,
            worst_prefix_fee,
            ..
        } => {
            assert!(expected_fee == rat(9, 100));
            assert!(matches!(worst_prefix_fee.compare(&rat(9, 100)), Cmp::Greater | Cmp::Equal));
        }
        PrefixFundingVerdict::RefusedBuyOnlyVenue
        | PrefixFundingVerdict::RefusedInvalidPrice
        | PrefixFundingVerdict::RefusedNonPositiveQty
        | PrefixFundingVerdict::RefusedPrefixCashDeficit { .. } => panic!("expected Funded"),
    }
}
