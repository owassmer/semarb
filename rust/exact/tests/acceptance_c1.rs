//! Locked `docs/ACCEPTANCE.md` §C1 executable acceptance suite for the pure `#![no_std]`
//! exact-rational kernel (`exact::{certificate, funding, fees, payout}`).
//!
//! Covers every positive completeness control, every adversarial forgery control, real recorded
//! contract/fee controls, and release-mode ns-to-us p99.9 verification latency bounds.

use std::time::Instant;

use exact::amount::Rounding;
use exact::certificate::{
    budget_risk_of_bounds, check_cancel_relief, check_clearing_margin, check_disjoint_rfq_exit,
    check_executable_grid, check_fills_against_fee_schedules, check_grow_step, check_lp_solution,
    check_multi_basis_payoff_infimum, check_multi_numeraire_pool_funding,
    check_multi_underlying_additive_infimum, check_partial_fill_exposure, check_pathwise_solvency,
    check_phase2_prefix_release, check_piecewise_infimum, check_piecewise_infimum_on_domain,
    check_pool_funding, check_sequential_prefix_exposure, check_tier1_bracket, check_tier2_credal,
    check_tier2_credal_on_worlds, check_treasury_transfer, check_treasury_transition,
    check_voi_claim, directional_ladder_margin, mutually_exclusive_margin, CertAffinePiece,
    CertBookLevel, CertBudget, CertClearingRule, CertCollateralAsset, CertConditioningWitness,
    CertDual, CertDualEntry, CertEscrowStatus, CertFill, CertInstrumentBook, CertLpWitness,
    CertMultiNumerairePool, CertPathStep, CertPathTrajectory, CertPayoffBasis, CertPoolBalance,
    CertPoolEntry, CertPrimal, CertTier1Bracket, CertTier2Credal, CertTreasuryOp, RejectReason,
    UnderlyingDomain, Verdict, WitnessKind, WitnessLoc,
};
use exact::fees::{fill_fee, FeeSchedule, FeeTier};
use exact::funding::{
    binary_order_debit, check_cumulative_loss_admission, fill_debit, funded, linear_order_bounds,
    quote_buy_order_bounds, tighten_loss_bound, Funded, FundingInvalid, LossInvalid, LossRoom,
    OrderSpec,
};
use exact::num::{Cmp, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::Side;

fn q_pos(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        numer,
        PosMag::from_u64(denom).expect("non-zero denominator"),
    )
}

fn q_neg(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Neg,
        numer,
        PosMag::from_u64(denom).expect("non-zero denominator"),
    )
}

fn unit_q(denom: u64) -> PosQ {
    PosQ::unit_fraction(PosMag::from_u64(denom).expect("non-zero denominator"))
}

fn ask_book(price: Q, qty: Q, fee: Q, flat_ticket_fee: Q) -> CertInstrumentBook {
    CertInstrumentBook {
        asks: vec![CertBookLevel {
            price,
            qty,
            max_fee_per_ct: fee,
        }],
        bids: Vec::new(),
        flat_ticket_fee,
    }
}

fn bid_book(price: Q, qty: Q, fee: Q, flat_ticket_fee: Q) -> CertInstrumentBook {
    CertInstrumentBook {
        asks: Vec::new(),
        bids: vec![CertBookLevel {
            price,
            qty,
            max_fee_per_ct: fee,
        }],
        flat_ticket_fee,
    }
}

#[test]
fn c1_tier1_bracket_positive_and_adversarial_controls() {
    // 1. Positive certified surplus on a 2-leg mutually-exclusive short basket (bids 0.60 + 0.55 = 1.15 > 1.00).
    let books = vec![
        bid_book(q_pos(60, 100), Q::from_u64(10), q_pos(1, 100), Q::zero()),
        bid_book(q_pos(55, 100), Q::from_u64(10), q_pos(1, 100), Q::zero()),
    ];
    let worlds = vec![
        vec![Q::zero(), Q::zero()],
        vec![Q::one(), Q::zero()],
        vec![Q::zero(), Q::one()],
    ];
    // Sell 10 of each: receipts 10*(0.59 + 0.54) = 11.30 (cost = -11.30), worst payoff = -10, L = 1.30.
    // Dual: alpha_1 = 0.59, alpha_2 = 0.41 -> shadow_prices = [0.59, 0.41];
    // conjugate_0(0.59) = 0, conjugate_1(0.41) = 10 * (0.54 - 0.41) = 1.30 -> U = 1.30 == L!
    let bracket = CertTier1Bracket {
        primal: CertPrimal {
            weights: vec![q_neg(10, 1), q_neg(10, 1)],
            fills: vec![
                CertFill {
                    instrument: 0,
                    is_buy: false,
                    level_index: 0,
                    qty: Q::from_u64(10),
                },
                CertFill {
                    instrument: 1,
                    is_buy: false,
                    level_index: 0,
                    qty: Q::from_u64(10),
                },
            ],
            execution_cost: q_neg(113, 10),
            worst_world_payoff: q_neg(10, 1),
            lower_bound: q_pos(13, 10),
        },
        dual: CertDual {
            support: vec![
                CertDualEntry {
                    index: 1,
                    weight: q_pos(59, 100),
                },
                CertDualEntry {
                    index: 2,
                    weight: q_pos(41, 100),
                },
            ],
            tail_multipliers: Vec::new(),
            shadow_prices: vec![q_pos(59, 100), q_pos(41, 100)],
            budget_multiplier: Q::zero(),
            upper_bound: q_pos(13, 10),
        },
    };
    let Verdict::Established { checked } =
        check_tier1_bracket(&books, &worlds, &[], &Opt::None, &bracket)
    else {
        panic!("valid Tier-1 bracket must establish");
    };
    assert!(checked.certified_surplus && !checked.provably_dead);
    assert!(checked.lower_bound == q_pos(13, 10) && checked.upper_bound == q_pos(13, 10));

    // 2. Adversarial world-payoff forgery: claim worst_world_payoff = -9 when world #1 pays -10.
    let mut forged_pay = bracket.clone();
    forged_pay.primal.worst_world_payoff = q_neg(9, 1);
    forged_pay.primal.lower_bound = q_pos(23, 10);
    assert!(matches!(
        check_tier1_bracket(&books, &worlds, &[], &Opt::None, &forged_pay),
        Verdict::Refuted {
            kind: WitnessKind::WorldPayoff,
            loc: WitnessLoc::Index { index: 1 },
            violation,
        } if violation == Q::one()
    ));

    // 3. Adversarial right-tail-ray forgery: unbounded downward ray refutes with RightTailRay.
    let bad_tail = vec![vec![Q::one(), Q::zero()]]; // (-10)*1 + (-10)*0 = -10 < 0
    assert!(matches!(
        check_tier1_bracket(&books, &worlds, &bad_tail, &Opt::None, &bracket),
        Verdict::Refuted {
            kind: WitnessKind::RightTailRay,
            loc: WitnessLoc::Index { index: 0 },
            violation,
        } if violation == Q::from_u64(10)
    ));

    // 3b. Verifier Counterexample #3: unbounded tail ray + short fill under `CertBudget` MUST REFUTE
    //     with `Refuted(PayoutCap, Pair { primary: 0, secondary: 1 })` (never bypassing budget!).
    let call_pair_books = vec![
        ask_book(Q::from_u64(10), Q::one(), Q::zero(), Q::zero()),
        bid_book(Q::from_u64(15), Q::one(), Q::zero(), Q::zero()),
    ];
    let call_pair_bracket = CertTier1Bracket {
        primal: CertPrimal {
            weights: vec![Q::one(), q_neg(1, 1)],
            fills: vec![
                CertFill {
                    instrument: 0,
                    is_buy: true,
                    level_index: 0,
                    qty: Q::one(),
                },
                CertFill {
                    instrument: 1,
                    is_buy: false,
                    level_index: 0,
                    qty: Q::one(),
                },
            ],
            execution_cost: q_neg(5, 1),
            worst_world_payoff: Q::zero(),
            lower_bound: Q::from_u64(5),
        },
        dual: CertDual {
            support: vec![CertDualEntry {
                index: 0,
                weight: Q::one(),
            }],
            tail_multipliers: Vec::new(),
            shadow_prices: vec![Q::zero(), Q::zero()],
            budget_multiplier: Q::zero(),
            upper_bound: Q::from_u64(15),
        },
    };
    let unbounded_budget = Opt::Some {
        value: CertBudget {
            loss: Q::zero(),
            payout_floors: vec![Q::zero(), Q::zero()],
            payout_caps: vec![Q::zero(), Q::zero()],
        },
    };
    assert!(matches!(
        check_tier1_bracket(
            &call_pair_books,
            &[vec![Q::zero(), Q::zero()]],
            &[vec![Q::one(), Q::one()]],
            &unbounded_budget,
            &call_pair_bracket,
        ),
        Verdict::Refuted {
            kind: WitnessKind::PayoutCap,
            loc: WitnessLoc::Pair {
                primary: 0,
                secondary: 1,
            },
            violation,
        } if violation == Q::one()
    ));

    // 3c. Negative-payoff future/perp under `CertBudget` (`payout_floors = [-50]`, `payout_caps = [50]`):
    let fut_books = vec![ask_book(Q::from_u64(10), Q::one(), Q::zero(), Q::zero())];
    let fut_worlds = vec![vec![q_neg(50, 1)], vec![Q::from_u64(50)]];
    let fut_zero = CertTier1Bracket {
        primal: CertPrimal {
            weights: vec![Q::zero()],
            fills: Vec::new(),
            execution_cost: Q::zero(),
            worst_world_payoff: Q::zero(),
            lower_bound: Q::zero(),
        },
        dual: CertDual {
            support: vec![
                CertDualEntry {
                    index: 0,
                    weight: q_pos(1, 2),
                },
                CertDualEntry {
                    index: 1,
                    weight: q_pos(1, 2),
                },
            ],
            tail_multipliers: Vec::new(),
            shadow_prices: vec![Q::zero()],
            budget_multiplier: Q::zero(),
            upper_bound: Q::zero(),
        },
    };
    let fut_budget = Opt::Some {
        value: CertBudget {
            loss: Q::from_u64(100),
            payout_floors: vec![q_neg(50, 1)],
            payout_caps: vec![Q::from_u64(50)],
        },
    };
    assert!(matches!(
        check_tier1_bracket(&fut_books, &fut_worlds, &[], &fut_budget, &fut_zero),
        Verdict::Established { .. }
    ));

    // 4. Adversarial wash-fill flat_ticket_fee evasion MUST be rejected (`CostMismatch`), AND
    //    2-sided buy+sell wash fills pay `2 * flat_ticket_fee` (once per order side)!
    let crossed_with_ticket = vec![CertInstrumentBook {
        asks: vec![CertBookLevel {
            price: q_pos(40, 100),
            qty: Q::from_u64(10),
            max_fee_per_ct: Q::zero(),
        }],
        bids: vec![CertBookLevel {
            price: q_pos(50, 100),
            qty: Q::from_u64(10),
            max_fee_per_ct: Q::zero(),
        }],
        flat_ticket_fee: Q::from_u64(5),
    }];
    let wash_fills = vec![
        CertFill {
            instrument: 0,
            is_buy: true,
            level_index: 0,
            qty: Q::from_u64(10),
        },
        CertFill {
            instrument: 0,
            is_buy: false,
            level_index: 0,
            qty: Q::from_u64(10),
        },
    ];
    let evaded = CertTier1Bracket {
        primal: CertPrimal {
            weights: vec![Q::zero()],
            fills: wash_fills.clone(),
            execution_cost: Q::from_u64(4), // only 1x $5 ticket fee (-1 + 5 = 4) instead of 2x (-1 + 10 = 9)!
            worst_world_payoff: Q::zero(),
            lower_bound: q_neg(4, 1),
        },
        dual: CertDual {
            support: vec![CertDualEntry {
                index: 0,
                weight: Q::one(),
            }],
            tail_multipliers: Vec::new(),
            shadow_prices: vec![Q::zero()],
            budget_multiplier: Q::zero(),
            upper_bound: Q::zero(),
        },
    };
    assert!(matches!(
        check_tier1_bracket(&crossed_with_ticket, &[vec![Q::zero()]], &[], &Opt::None, &evaded),
        Verdict::Rejected {
            reason: RejectReason::CostMismatch
        }
    ));
    // Budget risk MUST include 2 * flat_ticket_fee = 10 on top of linear ask+bid risk (4 + 5 = 9 -> 19).
    assert!(
        budget_risk_of_bounds(&crossed_with_ticket, &[Q::zero()], &[Q::one()], &wash_fills)
            == Q::from_u64(19)
    );

    // 4b. In-kernel post-grid (`check_executable_grid`) and declarative `FeeSchedule`
    //     (`check_fills_against_fee_schedules`) verification!
    let off_grid_fill = vec![CertFill {
        instrument: 0,
        is_buy: false,
        level_index: 0,
        qty: q_pos(1, 3),
    }];
    assert!(matches!(
        check_executable_grid(&books, &off_grid_fill, &[PosQ::one(), PosQ::one()], &[unit_q(100), unit_q(100)]),
        Verdict::Refuted {
            kind: WitnessKind::GridQty,
            loc: WitnessLoc::Index { index: 0 },
            ..
        }
    ));
    let kalshi_sched = vec![FeeSchedule::Quadratic {
        rate: q_pos(7, 100),
        rounding: Rounding::Up,
        quantum: unit_q(100),
    }];
    // At price 0.60, qty 10: Kalshi fee = ceil(0.07 * 10 * 0.60 * 0.40) = ceil(0.168) = $0.17;
    // booked = 10 * 0.01 = $0.10 < $0.17 -> Refuted(FeeUnderstated, Index { 0 })!
    assert!(matches!(
        check_fills_against_fee_schedules(
            &books,
            &bracket.primal.fills,
            &[Q::one(), Q::one()],
            &[kalshi_sched.clone(), kalshi_sched],
        ),
        Verdict::Refuted {
            kind: WitnessKind::FeeUnderstated,
            loc: WitnessLoc::Index { index: 0 },
            violation,
        } if violation == q_pos(7, 100)
    ));

    // 5. Adversarial understated payout_caps (`payout_caps[0] = 1/2` when world #1 pays `1`) MUST REFUTE!
    let bad_budget = Opt::Some {
        value: CertBudget {
            loss: Q::from_u64(100),
            payout_floors: vec![Q::zero(), Q::zero()],
            payout_caps: vec![q_pos(1, 2), Q::one()],
        },
    };
    assert!(matches!(
        check_tier1_bracket(&books, &worlds, &[], &bad_budget, &bracket),
        Verdict::Refuted {
            kind: WitnessKind::PayoutCap,
            loc: WitnessLoc::Pair {
                primary: 1,
                secondary: 0,
            },
            violation,
        } if violation == q_pos(1, 2)
    ));

    // 6. Real recorded non-exhaustive Kalshi basket (`KXRPRESPRIMARY-28NV`, 5 legs, unit ask cost
    //    1060461/1250000 ~= $0.8484 < $1): under true governing terms `AtMostOne` (admitting the
    //    all-NO world `[0,0,0,0,0]`), `alpha = [1, 0, 0, 0, 0, 0]` proves `DEAD U = 0`!
    let leg_cost = q_pos(1_060_461, 6_250_000);
    let real_books: Vec<CertInstrumentBook> = (0..5)
        .map(|_| ask_book(leg_cost.clone(), Q::from_u64(9_155), Q::zero(), Q::zero()))
        .collect();
    let mut at_most_one_worlds = vec![vec![Q::zero(); 5]];
    for i in 0..5 {
        let mut row = vec![Q::zero(); 5];
        row[i] = Q::one();
        at_most_one_worlds.push(row);
    }
    let dead_bracket = CertTier1Bracket {
        primal: CertPrimal {
            weights: vec![Q::zero(); 5],
            fills: Vec::new(),
            execution_cost: Q::zero(),
            worst_world_payoff: Q::zero(),
            lower_bound: Q::zero(),
        },
        dual: CertDual {
            support: vec![CertDualEntry {
                index: 0,
                weight: Q::one(),
            }],
            tail_multipliers: Vec::new(),
            shadow_prices: vec![Q::zero(); 5],
            budget_multiplier: Q::zero(),
            upper_bound: Q::zero(),
        },
    };
    let Verdict::Established { checked: dead_c } = check_tier1_bracket(
        &real_books,
        &at_most_one_worlds,
        &[],
        &Opt::None,
        &dead_bracket,
    ) else {
        panic!("non-exhaustive real Kalshi basket must certify DEAD");
    };
    assert!(dead_c.provably_dead && !dead_c.certified_surplus);
}

#[test]
fn c1_global_payoff_infima_full_line_and_multi_basis_controls() {
    // 1. Non-negative domain call vertical (capped option): inf = 0.
    let call_vert = vec![
        CertAffinePiece {
            start_knot: Q::zero(),
            at_knot: Q::zero(),
            right_limit: Q::zero(),
            slope: Q::zero(),
        },
        CertAffinePiece {
            start_knot: Q::from_u64(100),
            at_knot: Q::zero(),
            right_limit: Q::zero(),
            slope: Q::one(),
        },
        CertAffinePiece {
            start_knot: Q::from_u64(110),
            at_knot: Q::from_u64(10),
            right_limit: Q::from_u64(10),
            slope: Q::zero(),
        },
    ];
    assert!(matches!(
        check_piecewise_infimum(&call_vert),
        Verdict::Established { checked } if checked.is_zero()
    ));

    // 2. Full-line domain (`S in Q`, e.g., negative CPI YoY or temperature spreads):
    //    Left tail with positive slope (`+2`) diverges to `-infty` as `S -> -infty` -> Refuted(LeftTailRay)!
    let cpi_pieces = vec![CertAffinePiece {
        start_knot: q_neg(2, 1),
        at_knot: q_neg(1, 1),
        right_limit: q_neg(1, 1),
        slope: Q::one(),
    }];
    assert!(matches!(
        check_piecewise_infimum_on_domain(
            UnderlyingDomain::FullLine,
            &Opt::Some { value: Q::from_u64(2) },
            &Opt::Some { value: q_neg(1, 1) },
            &cpi_pieces,
        ),
        Verdict::Refuted {
            kind: WitnessKind::LeftTailRay,
            loc: WitnessLoc::Index { index: 0 },
            violation,
        } if violation == Q::from_u64(2)
    ));
    // Left tail with flat slope `0` and left limit `-3` attains exact global infimum `-3`.
    assert!(matches!(
        check_piecewise_infimum_on_domain(
            UnderlyingDomain::FullLine,
            &Opt::Some { value: Q::zero() },
            &Opt::Some { value: q_neg(3, 1) },
            &cpi_pieces,
        ),
        Verdict::Established { checked } if checked == q_neg(3, 1)
    ));

    // 2b. Barrier / path-dependent knock-out payoff + multi-underlying additive combination +
    //     non-colliding `WitnessLoc::Pair { primary: basis, secondary: piece }`!
    let barrier_basis = CertPayoffBasis::BarrierPiecewise {
        active_lo: Opt::Some {
            value: Q::from_u64(90),
        },
        active_hi: Opt::Some {
            value: Q::from_u64(120),
        },
        triggered_payoff: q_neg(2, 1),
        domain: UnderlyingDomain::NonNegative,
        left_tail_slope: Opt::None,
        left_limit_at_first_knot: Opt::None,
        pieces: call_vert.clone(),
    };
    assert!(matches!(
        check_multi_basis_payoff_infimum(core::slice::from_ref(&barrier_basis)),
        Verdict::Established { checked } if checked == q_neg(2, 1)
    ));
    // Multi-underlying additive infimum: barrier (-2) + discrete worlds (-3) = -5!
    assert!(matches!(
        check_multi_underlying_additive_infimum(&[
            vec![barrier_basis],
            vec![CertPayoffBasis::DiscreteWorlds {
                payoffs: vec![Q::one(), q_neg(3, 1), Q::zero()],
            }],
        ]),
        Verdict::Established { checked } if checked == q_neg(5, 1)
    ));
    // Refutation on basis #1, piece #0 preserves BOTH indices in `WitnessLoc::Pair { 1, 0 }`!
    let bad_multi = vec![
        CertPayoffBasis::Interval {
            low: Q::zero(),
            high: Q::one(),
        },
        CertPayoffBasis::Piecewise {
            domain: UnderlyingDomain::NonNegative,
            left_tail_slope: Opt::None,
            left_limit_at_first_knot: Opt::None,
            pieces: vec![CertAffinePiece {
                start_knot: Q::zero(),
                at_knot: Q::zero(),
                right_limit: Q::zero(),
                slope: q_neg(3, 1),
            }],
        },
    ];
    assert!(matches!(
        check_multi_basis_payoff_infimum(&bad_multi),
        Verdict::Refuted {
            kind: WitnessKind::RightTailRay,
            loc: WitnessLoc::Pair {
                primary: 1,
                secondary: 0,
            },
            violation,
        } if violation == Q::from_u64(3)
    ));

    // 3. Multi-basis rule completion (nominal + fallback + exchange review band + void):
    //    review band `[-5, +1]` strictly governs worst-case infimum `-5` even if nominal >= 0!
    let bases = vec![
        CertPayoffBasis::Piecewise {
            domain: UnderlyingDomain::NonNegative,
            left_tail_slope: Opt::None,
            left_limit_at_first_knot: Opt::None,
            pieces: call_vert,
        },
        CertPayoffBasis::Interval {
            low: q_neg(5, 1),
            high: Q::one(),
        },
        CertPayoffBasis::Interval {
            low: Q::zero(),
            high: Q::zero(),
        },
    ];
    assert!(matches!(
        check_multi_basis_payoff_infimum(&bases),
        Verdict::Established { checked } if checked == q_neg(5, 1)
    ));
    assert!(matches!(
        check_multi_basis_payoff_infimum(&[]),
        Verdict::Rejected {
            reason: RejectReason::EmptyInput
        }
    ));
    assert!(matches!(
        check_multi_basis_payoff_infimum(&[CertPayoffBasis::Interval {
            low: Q::one(),
            high: Q::zero(),
        }]),
        Verdict::Rejected {
            reason: RejectReason::InvalidBasis
        }
    ));
}

#[test]
fn c1_tier2_credal_causal_coupling_and_hard_solvency_controls() {
    let valid = CertTier2Credal {
        anchors: vec![vec![q_pos(7, 8), q_pos(1, 8)]],
        kl_budget_rho: q_pos(1, 32),
        outward_tv_radius_d: q_pos(1, 8), // 2 * (1/8)^2 = 1/32 >= rho
        payoff_vec: vec![Q::one(), q_neg(1, 1)],
        downside_vec: vec![Q::zero(), Q::one()],
        pay_lo: q_neg(1, 1),
        pay_hi: Q::one(),
        down_lo: Q::zero(),
        down_hi: Q::one(),
        min_anchor_pay: q_pos(3, 4),
        max_anchor_down: q_pos(1, 8),
        transported_pay_floor: q_pos(1, 2),
        transported_downside_ceil: q_pos(1, 4),
        conditioning: CertConditioningWitness {
            conditioning_event_worlds: vec![0, 1],
            conditioning_mass_floor: Q::one(),
            model_training_cut: 100,
            issued_cut: 200,
            determination_cut: Opt::Some { value: 300 },
        },
    };
    assert!(matches!(
        check_tier2_credal(&valid, &q_pos(1, 4), &q_pos(1, 2), &Q::one()),
        Verdict::Established { checked }
            if checked.transported_pay_floor == q_pos(1, 2)
                && checked.worst_world_downside == Q::one()
    ));

    // Full-Gamma world binding: `check_tier2_credal_on_worlds` rejects any shrunk/forged payoff_vec!
    let full_worlds = vec![vec![Q::from_u64(2)], vec![Q::zero()]];
    assert!(matches!(
        check_tier2_credal_on_worlds(
            &full_worlds,
            &[Q::one()],
            &Q::one(),
            &valid,
            &q_pos(1, 4),
            &q_pos(1, 2),
            &Q::one(),
        ),
        Verdict::Established { .. }
    ));
    assert!(matches!(
        check_tier2_credal_on_worlds(
            &[vec![Q::from_u64(2)], vec![q_neg(1, 1)]], // actual world #1 pays -2 != -1!
            &[Q::one()],
            &Q::one(),
            &valid,
            &q_pos(1, 4),
            &q_pos(1, 2),
            &Q::one(),
        ),
        Verdict::Rejected {
            reason: RejectReason::PayoffWorldMismatch
        }
    ));

    // Adversarial 0: insufficient conditioning-event support mass refutes with `ConditioningSupport`!
    let mut weak_cond = valid.clone();
    weak_cond.conditioning.conditioning_event_worlds = vec![1]; // anchor mass = 1/8 < floor 1/2!
    weak_cond.conditioning.conditioning_mass_floor = q_pos(1, 2);
    assert!(matches!(
        check_tier2_credal(&weak_cond, &q_pos(1, 4), &q_pos(1, 2), &Q::one()),
        Verdict::Refuted {
            kind: WitnessKind::ConditioningSupport,
            loc: WitnessLoc::Index { index: 0 },
            violation,
        } if violation == q_pos(3, 8)
    ));

    // Adversarial 1: decoupled downside (`downside[1] = 0` when `payoff[1] = -1`) MUST REFUTE with world #1!
    let mut uncoupled = valid.clone();
    uncoupled.downside_vec = vec![Q::zero(), Q::zero()];
    uncoupled.down_hi = Q::zero();
    uncoupled.max_anchor_down = Q::zero();
    uncoupled.transported_downside_ceil = Q::zero();
    assert!(matches!(
        check_tier2_credal(&uncoupled, &Q::zero(), &Q::one(), &Q::one()),
        Verdict::Refuted {
            kind: WitnessKind::DownsideUncoupled,
            loc: WitnessLoc::Index { index: 1 },
            violation,
        } if violation == Q::one()
    ));

    // Adversarial 2: future model_training_cut (> issued_cut) MUST REJECT (`ConditioningCausalLeak`)!
    let mut leaked_train = valid.clone();
    leaked_train.conditioning.model_training_cut = 201;
    assert!(matches!(
        check_tier2_credal(&leaked_train, &Q::zero(), &Q::one(), &Q::one()),
        Verdict::Rejected {
            reason: RejectReason::ConditioningCausalLeak
        }
    ));

    // Adversarial 3: post-determination issuance (`issued_cut >= determination_cut`) MUST REJECT!
    let mut leaked_det = valid.clone();
    leaked_det.conditioning.determination_cut = Opt::Some { value: 200 };
    assert!(matches!(
        check_tier2_credal(&leaked_det, &Q::zero(), &Q::one(), &Q::one()),
        Verdict::Rejected {
            reason: RejectReason::ConditioningCausalLeak
        }
    ));

    // Adversarial 4: `law_never_shrinks_admitted` — mandatory hard worst-case solvency cap `1/2`
    // refutes world #1 (`downside = 1 > 1/2`) EVEN THOUGH anchor expected downside `1/4 <= 1/2`!
    assert!(matches!(
        check_tier2_credal(&valid, &q_pos(1, 4), &q_pos(1, 2), &q_pos(1, 2)),
        Verdict::Refuted {
            kind: WitnessKind::HardSolvencyWorld,
            loc: WitnessLoc::Index { index: 1 },
            violation,
        } if violation == q_pos(1, 2)
    ));

    // GROW / E-SR e-process verifier inside `#![no_std]` `exact`:
    let null_anchors = vec![vec![q_pos(1, 2), q_pos(1, 2)]];
    assert!(matches!(
        check_grow_step(
            &null_anchors,
            &[q_pos(3, 2), q_pos(1, 2)],
            &q_pos(1, 4),
            0,
            &Q::from_u64(8),
            &Q::from_u64(11), // 8 * (3/4 * 3/2 + 1/4) = 8 * 11/8 = 11!
        ),
        Verdict::Established { checked } if checked.next_wealth == Q::from_u64(11)
    ));
    assert!(matches!(
        check_grow_step(
            &null_anchors,
            &[Q::from_u64(2), q_pos(1, 2)], // E_null = 5/4 > 1!
            &Q::zero(),
            0,
            &Q::one(),
            &Q::from_u64(2),
        ),
        Verdict::Refuted {
            kind: WitnessKind::GrowMartingale,
            loc: WitnessLoc::Index { index: 0 },
            violation,
        } if violation == q_pos(1, 4)
    ));
}

#[test]
fn c1_pathwise_solvency_clearing_partial_fill_pools_cancel_transfer_voi_and_lp() {
    // 1. Path-wise intermediate solvency (MTM computed strictly from positions & mark_prices inside
    //    `exact`, returning non-colliding `WitnessLoc::Pair { primary: traj, secondary: step }`):
    //    Long 10 @ entry $100 -> drops to $93 at step 1 (mtm = -70) + -10 funding + 5 VM call
    //    against $100 equity & $20 maint+buffer -> eq = 15 < 20 -> REFUTED at Pair(0, 1)!
    let positions = vec![Q::from_u64(10)];
    let entry_prices = vec![Q::from_u64(100)];
    let trajectories = vec![CertPathTrajectory {
        steps: vec![
            CertPathStep {
                mark_prices: vec![Q::from_u64(99)],
                cumulative_funding_and_carry: Q::zero(),
                variation_margin_call: Q::zero(),
                maintenance_margin_req: Q::from_u64(15),
                liquidation_buffer: Q::from_u64(5),
            },
            CertPathStep {
                mark_prices: vec![Q::from_u64(93)],
                cumulative_funding_and_carry: q_neg(10, 1),
                variation_margin_call: Q::from_u64(5),
                maintenance_margin_req: Q::from_u64(15),
                liquidation_buffer: Q::from_u64(5),
            },
            CertPathStep {
                mark_prices: vec![Q::from_u64(105)],
                cumulative_funding_and_carry: q_neg(10, 1),
                variation_margin_call: Q::zero(),
                maintenance_margin_req: Q::zero(),
                liquidation_buffer: Q::zero(),
            },
        ],
    }];
    assert!(matches!(
        check_pathwise_solvency(&Q::from_u64(100), &positions, &entry_prices, &trajectories),
        Verdict::Refuted {
            kind: WitnessKind::PathStep,
            loc: WitnessLoc::Pair {
                primary: 0,
                secondary: 1,
            },
            violation,
        } if violation == Q::from_u64(5)
    ));
    assert!(matches!(
        check_pathwise_solvency(&Q::from_u64(110), &positions, &entry_prices, &trajectories),
        Verdict::Established { checked } if checked == Q::from_u64(5)
    ));

    // 2. Generalized declarative clearing portfolio-margin rules (bound to positions & strikes inside `exact`):
    assert!(matches!(
        check_clearing_margin(&CertClearingRule::MutuallyExclusiveShorts {
            short_sizes: vec![Q::from_u64(3), Q::from_u64(9), Q::from_u64(5)],
        }),
        Verdict::Established { checked } if checked == Q::from_u64(9)
    ));
    assert!(matches!(
        check_clearing_margin(&CertClearingRule::DirectionalLadder {
            signed_positions: vec![q_neg(4, 1), Q::from_u64(2), q_neg(5, 1)],
        }),
        Verdict::Established { checked } if checked == Q::from_u64(7)
    ));
    // OriginatingEventReturn computes event exposures inside `exact` from positions & world_payoffs!
    assert!(matches!(
        check_clearing_margin(&CertClearingRule::OriginatingEventReturn {
            event_positions: vec![vec![q_neg(20, 1)], vec![q_neg(30, 1)]],
            event_world_payoffs: vec![
                vec![vec![Q::zero()], vec![Q::one()]],
                vec![vec![Q::zero()], vec![Q::one()]],
            ],
            returned_by_event: vec![Q::from_u64(15), Q::from_u64(25)],
            gross_required: Q::from_u64(60),
        }),
        Verdict::Established { checked } if checked == Q::from_u64(20)
    ));
    assert!(matches!(
        check_clearing_margin(&CertClearingRule::OriginatingEventReturn {
            event_positions: vec![vec![q_neg(20, 1)]],
            event_world_payoffs: vec![vec![vec![Q::zero()], vec![Q::one()]]],
            returned_by_event: vec![Q::from_u64(25)], // exceeds actual exposure 20!
            gross_required: Q::from_u64(60),
        }),
        Verdict::Rejected {
            reason: RejectReason::InvalidClearingRule
        }
    ));
    // Atomic BAG credit vertical (strikes 500/501 * qty 100 -> $100 width derived inside `exact`, $30 credit):
    assert!(matches!(
        check_clearing_margin(&CertClearingRule::AtomicBagVertical {
            is_debit: false,
            long_strike: Q::from_u64(501),
            short_strike: Q::from_u64(500),
            qty: Q::from_u64(100),
            debit_cost_or_credit_proceeds: Q::from_u64(30),
            credit_offsets_margin: true,
        }),
        Verdict::Established { checked } if checked == Q::from_u64(70)
    ));
    assert!(matches!(
        check_clearing_margin(&CertClearingRule::AtomicBagVertical {
            is_debit: false,
            long_strike: Q::from_u64(501),
            short_strike: Q::from_u64(500),
            qty: Q::from_u64(100),
            debit_cost_or_credit_proceeds: Q::from_u64(30),
            credit_offsets_margin: false,
        }),
        Verdict::Established { checked } if checked == Q::from_u64(100)
    ));
    assert!(matches!(
        check_clearing_margin(&CertClearingRule::DeclaredWorstScenario {
            positions: vec![q_neg(42, 1), Q::from_u64(10)],
            world_payoffs: vec![
                vec![Q::zero(), Q::one()],
                vec![Q::one(), Q::zero()],
                vec![q_pos(1, 2), q_pos(4, 10)],
            ],
        }),
        Verdict::Established { checked } if checked == Q::from_u64(42)
    ));
    assert!(
        mutually_exclusive_margin(&[Q::from_u64(3), Q::from_u64(9)])
            == Verdict::Established {
                checked: Q::from_u64(9)
            }
    );
    assert!(directional_ladder_margin(&[q_neg(4, 1), Q::from_u64(2), q_neg(5, 1)]) == Q::from_u64(7));

    // 3. Verifier Counterexample #4: Exact O(|Gamma|*M) fractional partial-fill exposure over
    //    `theta in [0, 1]^M x Gamma`:
    //    - 2 independent long legs costing $50 each in world [0, 0] -> fractional fill (1, 0.99)
    //      loses -$99.50, global infimum = -$100 (NOT -$50!);
    //    - Mutually exclusive shorts (bid 0.60, 0.55) -> worst world is [-0.40, 0] / [0, -0.45] -> -$0.45!
    //    - 256 legs execute in microseconds with zero 2^M enumeration and zero 64-leg cutoff!
    assert!(matches!(
        check_partial_fill_exposure(
            &[vec![Q::zero(), Q::zero()], vec![Q::one(), Q::one()]],
            &[Q::from_u64(100), Q::from_u64(100)],
            &[Q::from_u64(50), Q::from_u64(50)],
            &[Q::zero(), Q::zero()],
            &Opt::Some { value: Q::from_u64(99) },
        ),
        Verdict::Refuted {
            kind: WitnessKind::PartialFillExposure,
            loc: WitnessLoc::Pair { primary: 0, .. },
            violation,
        } if violation == Q::one()
    ));
    assert!(matches!(
        check_partial_fill_exposure(
            &[
                vec![Q::zero(), Q::zero()],
                vec![Q::one(), Q::zero()],
                vec![Q::zero(), Q::one()],
            ],
            &[q_neg(1, 1), q_neg(1, 1)],
            &[q_neg(60, 100), q_neg(55, 100)],
            &[Q::zero(), Q::zero()],
            &Opt::None,
        ),
        Verdict::Established { checked } if checked == q_neg(45, 100)
    ));
    assert!(matches!(
        check_sequential_prefix_exposure(
            &[vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]],
            &[Q::one(), Q::one()],
            &[q_pos(45, 100), q_pos(45, 100)],
            &[q_pos(1, 100), q_pos(1, 100)],
            &Opt::None,
        ),
        Verdict::Established { checked } if checked == q_neg(47, 100)
    ));
    let big_worlds = vec![vec![Q::zero(); 256]];
    let big_qtys = vec![Q::one(); 256];
    let big_costs: Vec<Q> = (0..256)
        .map(|i| if i % 2 == 0 { Q::one() } else { q_neg(2, 1) })
        .collect();
    let big_flats = vec![Q::zero(); 256];
    assert!(matches!(
        check_partial_fill_exposure(&big_worlds, &big_qtys, &big_costs, &big_flats, &Opt::None),
        Verdict::Established { checked } if checked == q_neg(128, 1)
    ));

    // 4. Multi-pool coupled post-cancel + cancel relief at $0 headroom + multi-numeraire FX/haircut:
    let pools = vec![CertPoolBalance {
        pool_id: 1,
        cash: Q::from_u64(100),
        existing_encumbrance: Q::from_u64(40),
    }];
    // Coupled check: max(40, 80) + 25 = 105 > 100 -> REFUTED with `PoolShortfall`, `Pool { 1 }`, `5`!
    assert!(matches!(
        check_pool_funding(
            &pools,
            &[CertPoolEntry {
                pool_id: 1,
                amount: Q::from_u64(25),
            }],
            &[CertPoolEntry {
                pool_id: 1,
                amount: Q::from_u64(80),
            }],
        ),
        Verdict::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: WitnessLoc::Pool { pool_id: 1 },
            violation,
        } if violation == Q::from_u64(5)
    ));
    // Risk-reducing cancel at $0 free headroom (cash=100, existing=100, post=60) -> ADMITTED!
    assert!(matches!(
        check_cancel_relief(&Q::from_u64(100), &Q::from_u64(100), &Q::from_u64(60)),
        Verdict::Established { checked } if checked == Q::from_u64(40)
    ));
    // Exposure-increasing cancel exceeding cash -> REJECTED (`CancelIncreasesExposure`)!
    assert!(matches!(
        check_cancel_relief(&Q::from_u64(100), &Q::from_u64(80), &Q::from_u64(105)),
        Verdict::Rejected {
            reason: RejectReason::CancelIncreasesExposure
        }
    ));
    // Multi-numeraire: 100 EUR (haircut 10%, fx_lo=1.05, fx_hi=1.10 -> 94.50 USD) - 20 GBP
    // (short valued at fx_hi=1.30 -> -26.00 USD) = 68.50 USD collateral.
    let mn_pools = vec![CertMultiNumerairePool {
        pool_id: 1,
        assets: vec![
            CertCollateralAsset {
                asset_id: 1,
                balance: Q::from_u64(100),
                haircut: q_pos(1, 10),
                fx_lo: q_pos(105, 100),
                fx_hi: q_pos(110, 100),
            },
            CertCollateralAsset {
                asset_id: 2,
                balance: q_neg(20, 1),
                haircut: Q::zero(),
                fx_lo: q_pos(125, 100),
                fx_hi: q_pos(130, 100),
            },
        ],
        existing_encumbrance: Q::from_u64(20),
    }];
    assert!(matches!(
        check_multi_numeraire_pool_funding(
            &mn_pools,
            &[CertPoolEntry {
                pool_id: 1,
                amount: q_pos(97, 2), // 48.50 -> exact 68.50!
            }],
            &[],
        ),
        Verdict::Established { checked } if checked.is_zero()
    ));

    // 5. Phase-2 prefix release, disjoint RFQ/exit, in-kernel treasury tombstones & destination
    //    cash conservation, zero-clamped VoI:
    assert!(matches!(
        check_phase2_prefix_release(&Q::from_u64(10), &Q::from_u64(8), &Q::from_u64(18)),
        Verdict::Established { checked } if checked.is_zero()
    ));
    assert!(matches!(
        check_disjoint_rfq_exit(&Q::from_u64(10), &Q::from_u64(6), &Q::from_u64(4)),
        Verdict::Established { checked } if checked.is_zero()
    ));
    // Transfer blocked when source pool has $100 cash but $80 encumbered (only $20 unencumbered < $25)!
    assert!(matches!(
        check_treasury_transfer(
            1,
            2,
            &Q::from_u64(100),
            &Q::from_u64(80),
            &Q::from_u64(50),
            &Q::from_u64(50),
            &Q::from_u64(200),
            &Q::from_u64(50),
            &Q::from_u64(25),
            &Q::zero(),
        ),
        Verdict::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: WitnessLoc::Pool { pool_id: 1 },
            violation,
        } if violation == Q::from_u64(5)
    ));
    // In-kernel treasury transition tombstones: Settled -> Initiate is idempotent no-op; Settled -> Settle rejected!
    assert!(matches!(
        check_treasury_transition(
            CertTreasuryOp::Settle,
            CertEscrowStatus::InTransit,
            1,
            2,
            &Q::from_u64(75),
            &Q::zero(),
            &Q::from_u64(50),
            &Q::from_u64(25),
            &Q::from_u64(150),
            &Q::zero(),
            &Q::from_u64(25),
            &Q::zero(),
        ),
        Verdict::Established { checked }
            if checked.applied
                && checked.next_status == CertEscrowStatus::Settled
                && checked.to_cash_after == Q::from_u64(75)
    ));
    assert!(matches!(
        check_treasury_transition(
            CertTreasuryOp::Settle,
            CertEscrowStatus::Settled,
            1,
            2,
            &Q::from_u64(75),
            &Q::zero(),
            &Q::from_u64(75),
            &Q::from_u64(25),
            &Q::from_u64(150),
            &Q::zero(),
            &Q::from_u64(25),
            &Q::zero(),
        ),
        Verdict::Rejected {
            reason: RejectReason::InvalidEscrowTransition
        }
    ));
    // Dead scope `[-5, -1]` has zero-clamped VoI gap `0`, rejecting any positive VoI claim!
    assert!(matches!(
        check_voi_claim(
            &q_neg(5, 1),
            &q_neg(1, 1),
            &q_pos(1, 10),
            &q_pos(1, 100),
            &Q::from_u64(50),
        ),
        Verdict::Rejected {
            reason: RejectReason::VoiExceedsGap
        }
    ));
    // Zero net value (`VoI == inquiry_cost`) rejected!
    assert!(matches!(
        check_voi_claim(
            &Q::zero(),
            &Q::one(),
            &q_pos(1, 10),
            &q_pos(1, 10),
            &Q::from_u64(50),
        ),
        Verdict::Rejected {
            reason: RejectReason::VoiNotExceedingCost
        }
    ));

    // 6. Standard-form LP witness verification with NON-COLLIDING WitnessKinds for every failure!
    let a = vec![vec![Q::one(), Q::one()]];
    let b = vec![Q::from_u64(4)];
    let c = vec![Q::from_u64(2), Q::from_u64(5)];
    assert!(matches!(
        check_lp_solution(
            &a,
            &b,
            &c,
            &CertLpWitness::Optimal {
                primal: vec![Q::from_u64(4), Q::zero()],
                dual: vec![Q::from_u64(2)],
                objective: Q::from_u64(8),
            },
        ),
        Verdict::Established { checked } if checked == Q::from_u64(8)
    ));
    // Non-colliding primal negative vs primal equality:
    assert!(matches!(
        check_lp_solution(
            &a,
            &b,
            &c,
            &CertLpWitness::Optimal {
                primal: vec![q_neg(1, 1), Q::from_u64(5)],
                dual: vec![Q::from_u64(2)],
                objective: Q::from_u64(8),
            },
        ),
        Verdict::Refuted {
            kind: WitnessKind::LpPrimalNegative,
            loc: WitnessLoc::Index { index: 0 },
            ..
        }
    ));
    assert!(matches!(
        check_lp_solution(
            &a,
            &b,
            &c,
            &CertLpWitness::Optimal {
                primal: vec![Q::from_u64(3), Q::zero()],
                dual: vec![Q::from_u64(2)],
                objective: Q::from_u64(6),
            },
        ),
        Verdict::Refuted {
            kind: WitnessKind::LpPrimalEquality,
            loc: WitnessLoc::Index { index: 0 },
            violation,
        } if violation == Q::one()
    ));
    assert!(matches!(
        check_lp_solution(
            &a,
            &b,
            &c,
            &CertLpWitness::Optimal {
                primal: vec![Q::from_u64(4), Q::zero()],
                dual: vec![Q::from_u64(3)], // violates A^T y <= c on col 0 (3 > 2)!
                objective: Q::from_u64(8),
            },
        ),
        Verdict::Refuted {
            kind: WitnessKind::LpDualInfeasible,
            loc: WitnessLoc::Index { index: 0 },
            violation,
        } if violation == Q::one()
    ));
    // Non-colliding unbounded checks (`LpUnboundedRayNegative` vs `LpUnboundedObjective`):
    assert!(matches!(
        check_lp_solution(
            &[vec![Q::one(), q_neg(1, 1)]],
            &[Q::zero()],
            &[q_neg(1, 1), Q::zero()],
            &CertLpWitness::Unbounded {
                point: vec![Q::zero(), Q::zero()],
                ray: vec![Q::one(), q_neg(1, 1)],
            },
        ),
        Verdict::Refuted {
            kind: WitnessKind::LpUnboundedRayNegative,
            loc: WitnessLoc::Index { index: 1 },
            ..
        }
    ));
    assert!(matches!(
        check_lp_solution(
            &[vec![Q::one(), q_neg(1, 1)]],
            &[Q::zero()],
            &[Q::one(), Q::zero()],
            &CertLpWitness::Unbounded {
                point: vec![Q::zero(), Q::zero()],
                ray: vec![Q::one(), Q::one()],
            },
        ),
        Verdict::Refuted {
            kind: WitnessKind::LpUnboundedObjective,
            loc: WitnessLoc::Index { index: 0 },
            violation,
        } if violation == Q::from_u64(2)
    ));
    assert!(matches!(
        check_lp_solution(
            &[vec![Q::one(), Q::one()]],
            &[q_neg(1, 1)],
            &[Q::zero(), Q::zero()],
            &CertLpWitness::Infeasible {
                farkas_ray: vec![Q::one()],
            },
        ),
        Verdict::Established { checked } if checked == q_neg(1, 1)
    ));
    assert!(matches!(
        check_lp_solution(
            &[vec![Q::one(), q_neg(1, 1)]],
            &[Q::zero()],
            &[q_neg(1, 1), Q::zero()],
            &CertLpWitness::Unbounded {
                point: vec![Q::zero(), Q::zero()],
                ray: vec![Q::one(), Q::one()],
            },
        ),
        Verdict::Established { checked } if checked == q_neg(1, 1)
    ));

    // 7. Off-tick price-improvement reserve protection, declarative fee schedules (FlatTicket,
    //    MinTicketPerContract, TieredNotional, CarryFinancing), in-kernel linear/quote order bounds,
    //    positive `Funded::Invalid`/`LossRoom::Invalid` (zero `Unshown`), and 4-bucket loss check:
    let sched = FeeSchedule::Notional {
        rate: q_pos(100, 199),
        rounding: Rounding::Up,
        quantum: unit_q(100),
    };
    let grid = unit_q(10_000);
    let sell = OrderSpec {
        side: Side::Sell,
        quantity: Q::one(),
        limit: q_pos(199, 1_000),
        least_fill: PosQ::one(),
        price_tick: unit_q(100),
    };
    let Opt::Some { value: bound } =
        binary_order_debit(&sell, &Q::one(), std::slice::from_ref(&sched), &grid)
    else {
        panic!("expected debit bound");
    };
    let Opt::Some { value: imp_fee } = fill_fee(&sched, &Q::one(), &q_pos(20, 100), &Q::one())
    else {
        panic!("expected fill fee");
    };
    let actual_debit = fill_debit(&Q::one(), &q_pos(80, 100), &imp_fee, &grid);
    assert!(matches!(bound.compare(&actual_debit), Cmp::Greater | Cmp::Equal));

    // Declarative FeeSchedule variants:
    let opra = FeeSchedule::MinTicketPerContract {
        rate: q_pos(65, 100),
        min_fee: Q::one(),
        rounding: Rounding::Up,
        quantum: unit_q(100),
    };
    assert!(fill_fee(&opra, &Q::one(), &Q::from_u64(2), &Q::from_u64(100)) == Opt::Some { value: Q::one() });
    let tiered = FeeSchedule::TieredNotional {
        tiers: vec![
            FeeTier {
                upper_notional: Opt::Some { value: Q::from_u64(10_000) },
                rate: q_pos(12, 1_000),
            },
            FeeTier {
                upper_notional: Opt::None,
                rate: q_pos(6, 1_000),
            },
        ],
        rounding: Rounding::Up,
        quantum: unit_q(100),
    };
    assert!(
        fill_fee(&tiered, &Q::from_u64(1), &Q::from_u64(1_000), &Q::one())
            == Opt::Some { value: Q::from_u64(12) }
    );
    let carry = FeeSchedule::CarryFinancing {
        rate_per_period: q_pos(1, 10_000),
        periods: Q::from_u64(3),
        rounding: Rounding::Up,
        quantum: unit_q(10_000),
    };
    assert!(
        fill_fee(&carry, &Q::from_u64(1), &Q::from_u64(10_000), &Q::one())
            == Opt::Some { value: Q::from_u64(3) }
    );
    // Short derivative without `declared_hard_loss_cap` refused inside `exact::funding::linear_order_bounds`!
    assert!(
        linear_order_bounds(
            Side::Sell,
            &Q::one(),
            &Q::from_u64(50_000),
            &Opt::Some { value: Q::from_u64(60_000) },
            true,
            &Opt::None,
            std::slice::from_ref(&tiered),
            &grid,
        ) == Opt::None
    );
    // Quote buy order bounds strictly inside `exact::funding::quote_buy_order_bounds`!
    assert!(matches!(
        quote_buy_order_bounds(&Q::from_u64(100), &[FeeSchedule::Notional {
            rate: q_pos(12, 1_000),
            rounding: Rounding::Up,
            quantum: unit_q(100),
        }], &grid),
        Opt::Some { value } if value.worst_debit == q_pos(1012, 10)
    ));
    // Positive `Funded::Invalid` and `LossRoom::Invalid` (zero `Unshown`!):
    assert!(
        funded(&Opt::None, &[], &Opt::Some { value: Q::one() })
            == Funded::Invalid {
                reason: FundingInvalid::BalanceMissing
            }
    );
    assert!(
        check_cumulative_loss_admission(
            &q_neg(1, 1),
            &Q::zero(),
            &Q::zero(),
            &Q::zero(),
            &Q::zero(),
            &Q::zero(),
        ) == LossRoom::Invalid {
            reason: LossInvalid::BoundNegative
        }
    );

    assert!(tighten_loss_bound(&Q::from_u64(50), &Q::from_u64(20)) == Opt::Some { value: Q::from_u64(20) });
    assert!(tighten_loss_bound(&Q::from_u64(20), &Q::from_u64(50)) == Opt::Some { value: Q::from_u64(20) });
    assert!(
        check_cumulative_loss_admission(
            &Q::from_u64(100),
            &Q::from_u64(10),
            &Q::from_u64(20),
            &Q::from_u64(30),
            &Q::from_u64(15),
            &Q::from_u64(25),
        ) == LossRoom::Within {
            remaining: Q::zero()
        }
    );
}

#[test]
fn c1_kernel_verification_p999_latency_in_microseconds() {
    // Measure exact per-check p50/p99/p99.9 latency across core `#![no_std]` kernel checks!
    let books = vec![
        bid_book(q_pos(60, 100), Q::from_u64(10), q_pos(1, 100), Q::zero()),
        bid_book(q_pos(55, 100), Q::from_u64(10), q_pos(1, 100), Q::zero()),
    ];
    let worlds = vec![
        vec![Q::zero(), Q::zero()],
        vec![Q::one(), Q::zero()],
        vec![Q::zero(), Q::one()],
    ];
    let bracket = CertTier1Bracket {
        primal: CertPrimal {
            weights: vec![q_neg(10, 1), q_neg(10, 1)],
            fills: vec![
                CertFill {
                    instrument: 0,
                    is_buy: false,
                    level_index: 0,
                    qty: Q::from_u64(10),
                },
                CertFill {
                    instrument: 1,
                    is_buy: false,
                    level_index: 0,
                    qty: Q::from_u64(10),
                },
            ],
            execution_cost: q_neg(113, 10),
            worst_world_payoff: q_neg(10, 1),
            lower_bound: q_pos(13, 10),
        },
        dual: CertDual {
            support: vec![
                CertDualEntry {
                    index: 1,
                    weight: q_pos(59, 100),
                },
                CertDualEntry {
                    index: 2,
                    weight: q_pos(41, 100),
                },
            ],
            tail_multipliers: Vec::new(),
            shadow_prices: vec![q_pos(59, 100), q_pos(41, 100)],
            budget_multiplier: Q::zero(),
            upper_bound: q_pos(13, 10),
        },
    };
    let big_worlds = vec![vec![Q::zero(); 128]];
    let big_qtys = vec![Q::one(); 128];
    let big_costs: Vec<Q> = (0..128)
        .map(|i| if i % 2 == 0 { Q::one() } else { q_neg(2, 1) })
        .collect();
    let big_flats = vec![Q::zero(); 128];
    let pools = vec![CertPoolBalance {
        pool_id: 1,
        cash: Q::from_u64(100),
        existing_encumbrance: Q::from_u64(40),
    }];
    let adds = vec![CertPoolEntry {
        pool_id: 1,
        amount: Q::from_u64(25),
    }];

    const ITERS: usize = 2_000;
    // Warm up allocator / caches.
    for _ in 0..100 {
        assert!(matches!(
            check_tier1_bracket(&books, &worlds, &[], &Opt::None, &bracket),
            Verdict::Established { .. }
        ));
    }

    let mut bracket_ns = Vec::with_capacity(ITERS);
    let mut partial_ns = Vec::with_capacity(ITERS);
    let mut pool_ns = Vec::with_capacity(ITERS);

    for _ in 0..ITERS {
        let t0 = Instant::now();
        let v = check_tier1_bracket(&books, &worlds, &[], &Opt::None, &bracket);
        bracket_ns.push(t0.elapsed().as_nanos());
        assert!(matches!(v, Verdict::Established { .. }));

        let t1 = Instant::now();
        let v2 = check_partial_fill_exposure(&big_worlds, &big_qtys, &big_costs, &big_flats, &Opt::None);
        partial_ns.push(t1.elapsed().as_nanos());
        assert!(matches!(v2, Verdict::Established { .. }));

        let t2 = Instant::now();
        let v3 = check_pool_funding(&pools, &adds, &[]);
        pool_ns.push(t2.elapsed().as_nanos());
        assert!(matches!(v3, Verdict::Established { .. }));
    }

    bracket_ns.sort_unstable();
    partial_ns.sort_unstable();
    pool_ns.sort_unstable();
    let p50 = |v: &[u128]| v[v.len() / 2];
    let p999 = |v: &[u128]| v[(v.len() * 999) / 1_000];

    eprintln!(
        "C1 kernel latency (ns): tier1_bracket p50={} p99.9={} | partial_fill_128 p50={} p99.9={} | pool_funding p50={} p99.9={}",
        p50(&bracket_ns),
        p999(&bracket_ns),
        p50(&partial_ns),
        p999(&partial_ns),
        p50(&pool_ns),
        p999(&pool_ns),
    );

    // Locked C1 bar: nanoseconds to microseconds per check at p99.9 in release builds!
    #[cfg(not(debug_assertions))]
    {
        assert!(
            p999(&bracket_ns) < 250_000,
            "tier1_bracket p99.9={}ns exceeded 250us budget",
            p999(&bracket_ns)
        );
        assert!(
            p999(&partial_ns) < 250_000,
            "partial_fill_128 p99.9={}ns exceeded 250us budget",
            p999(&partial_ns)
        );
        assert!(
            p999(&pool_ns) < 100_000,
            "pool_funding p99.9={}ns exceeded 100us budget",
            p999(&pool_ns)
        );
    }
}
