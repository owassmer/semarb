//! Paired positive execution-completeness tests and negative wrong-system controls mirroring
//! EVERY mathematical pillar in `docs/mathematics.md` (Pillars 1 through 9.2) plus all 22 newly
//! proved theorems in `lean/SemArb/World/Statement.lean` and `lean/SemArb/World/Query.lean`.

use std::collections::BTreeMap;

use exact::amount::{Rounding, ScalarExpr};
use exact::num::{Mag, PosMag, PosQ, Q};
use proposer::{
    adaptive_recourse_value, allocate_across_pools, build_and_verify_funding_witness,
    call_vertical_payoff, censoring_brier_bracket, certify_dated_calendar_arb,
    clears_davis_norman_transfer_wedge, compile_semantic_factor_graph, compile_semantic_scope,
    counterfactual_pool_shadow_price, directional_ladder_margin, enumerate_admissible_worlds,
    evaluate_fee_expr, evaluate_inventory_next_actions, evaluate_pbox_short_basket,
    evaluate_semantic_scope, evaluate_separator_lower_bound, evalue_alarm_bound,
    exact_bss_stopping_upper_bound, grow_floored_step,
    joint_cash_inventory_min_pnl, linear_payoff_clique_costs, mag_isqrt_ceil,
    marshall_olkin_renewal_rate, min_sum_ve, model_free_put_strip_es_bound,
    mutually_exclusive_short_margin, online_dual_mirror_descent_step, optimal_fragility_order,
    optimize_separator_messages, order_polytope_handelman_bound, plan_originating_event_capacity,
    plan_self_financing_tranches, propose_credal_transport, propose_desk_work_voi,
    propose_piecewise_replication_bracket, propose_semantic_reading_voi, propose_treasury_transfer,
    put_vertical_payoff, q_from_i64, q_from_u64, q_ln_bracket, q_outward_pinsker_tv, q_ratio_i64,
    q_ratio_u64, rank_candidates_by_growth_rate, run_cegis_bracket, shrunk_lr_evalue,
    solve_credal_kelly_log_growth_lp, solve_dinkelbach_optimal_quote_set,
    solve_joint_dealership_packing_lp, solve_semi_markov_log_growth, solve_standard_form,
    solve_tier1_bracket, solve_topk_cvar_subbasket, solve_unified_fill_collateral_lp,
    try_reuse_basis, universal_causal_mixture_wealth, verify_disjoint_rfq_exit_partition,
    verify_funding_witness, verify_lp_solution, verify_partial_fill_exposure,
    verify_phase2_prefix_release, verify_tier1_bracket,
    AsyncLegFundingSpec, BookLevel, CandidateMove, CegisOutcome, CollateralFillLevel,
    CommonShockSpec, ConstraintAuthority, CredalTransportRequest, DealershipClaimSpec,
    DealershipParentSpec, DeskWorkVoiRequest, DiscreteLaw, FactorClique, FactorGraph, FeeInput,
    FocalCapElement, FundedTicketLedger, FundingSpec, InstrumentBook, InventoryNextAction,
    LpSolution, OrderFeeEnv, OriginatingEventSpec, OwnedLotContext, PendingOrderInterval,
    PiecewiseAffinePayoff, PoolBalance, PoolKey, ProposalTier, ProposerError, PutStripQuote,
    RenewalOpportunity, SemanticClause, SemanticConstraint, SemanticReadingVoiRequest,
    SemiMarkovAction, SequentialLegSpec, StandardFormLp, ThreeWayReading, TreasuryState,
    TreasuryTransferRequest,
};

fn qr(n: i64, d: u64) -> Q {
    q_ratio_i64(n, d).expect("valid rational")
}

fn qu(n: u64, d: u64) -> Q {
    q_ratio_u64(n, d).expect("valid rational")
}

fn pos_q(n: u64, d: u64) -> PosQ {
    PosQ::of(
        PosMag::from_u64(n).expect("n > 0"),
        PosMag::from_u64(d).expect("d > 0"),
    )
}

// =================================================================================================
// 1. Exact Integer Sqrt, Zero-Float Outward Pinsker, & Zero-Float Rational `q_ln_bracket`
// =================================================================================================

#[test]
fn qmath_pinsker_wide_isqrt_and_exact_ln_brackets() {
    let big_root = Mag::from_limbs(vec![0x1234_5678_9abc_def0, 0x0fed_cba9_8765_4321, 5]);
    let exact_sq = big_root.mul(&big_root);
    assert!(mag_isqrt_ceil(&exact_sq) == big_root);
    let plus_one = exact_sq.add(&Mag::one());
    assert!(mag_isqrt_ceil(&plus_one) == big_root.add(&Mag::one()));

    let grid = PosMag::from_u64(10_000).expect("10000 > 0");
    for (num, den) in [(0u64, 1u64), (1, 8), (1, 100), (7, 33), (13, 17)] {
        let rho = qu(num, den);
        let d = q_outward_pinsker_tv(&rho, &grid).expect("valid rho");
        let two_d_sq = q_from_u64(2).mul(&d).mul(&d);
        assert!(!two_d_sq.sub(&rho).is_negative());
    }
    assert!(matches!(
        q_outward_pinsker_tv(&qr(-1, 10), &grid),
        Err(ProposerError::InvalidInput(_))
    ));

    // Exact rational `q_ln_bracket` checks (zero floats!):
    // ln(1) == [0, 0]; ln(2) in [0.69314, 0.69316]; ln(1/2) = -ln(2); ln(9/8) > 0.1177!
    let (l1, u1) = q_ln_bracket(&PosQ::one(), 5);
    assert!(l1.is_zero() && u1.is_zero());

    let (l2, u2) = q_ln_bracket(&pos_q(2, 1), 5);
    assert!(l2.sub(&qu(69314, 100_000)).is_positive());
    assert!(qu(69316, 100_000).sub(&u2).is_positive());

    let (lh, uh) = q_ln_bracket(&pos_q(1, 2), 5);
    assert!(lh == u2.neg());
    assert!(uh == l2.neg());

    let (l98, _u98) = q_ln_bracket(&pos_q(9, 8), 5);
    assert!(l98.sub(&qu(1177, 10_000)).is_positive());
}

// =================================================================================================
// 2. Pillar 1: Exact Simplex, Structural `RA=0` Reduction, 0-Pivot Reuse, L2 Fees, Dual Forgery
//    Rejection, CEGIS Non-Exhaustive Trap, Wave 3A Dated Calendar & Wave 3B Put-Strip ES Bound
// =================================================================================================

#[test]
fn pillar1_simplex_l2_expr_fees_dual_forgery_cegis_calendar_and_put_strip() {
    // A. Exact simplex + structural reduction + 0-pivot basis reuse.
    let a = vec![
        vec![q_from_u64(1), q_from_u64(1), q_from_u64(1), Q::zero()],
        vec![q_from_u64(2), q_from_u64(1), Q::zero(), q_from_u64(1)],
        vec![q_from_u64(3), q_from_u64(2), q_from_u64(1), q_from_u64(1)],
    ];
    let b = vec![q_from_u64(4), q_from_u64(6), q_from_u64(10)];
    let c = vec![q_from_i64(-3), q_from_i64(-2), Q::zero(), Q::zero()];
    let lp = StandardFormLp::build(a.clone(), b, c.clone()).expect("valid LP");
    let sol = solve_standard_form(&lp).expect("solves");
    verify_lp_solution(&lp, &sol).expect("strong duality verified");

    let basis = match &sol {
        LpSolution::Optimal {
            primal,
            objective,
            basis,
            dual: _,
            pivots: _,
        } => {
            assert!(*objective == q_from_i64(-10));
            assert!(primal[0] == q_from_u64(2) && primal[1] == q_from_u64(2));
            basis.clone()
        }
        LpSolution::Infeasible {
            farkas_ray: _,
            from_structural_reduction: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => panic!("expected optimal"),
    };
    let lp2 = StandardFormLp::build(
        a.clone(),
        vec![q_from_u64(5), q_from_u64(7), q_from_u64(12)],
        c.clone(),
    )
    .expect("LP2");
    let reused = try_reuse_basis(&lp2, &basis)
        .expect("reuse")
        .expect("0-pivot hit");
    verify_lp_solution(&lp2, &reused).expect("reused verified");
    match reused {
        LpSolution::Optimal {
            objective,
            pivots,
            primal: _,
            dual: _,
            basis: _,
        } => {
            assert_eq!(pivots, 0);
            assert!(objective == q_from_i64(-12));
        }
        LpSolution::Infeasible {
            farkas_ray: _,
            from_structural_reduction: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => panic!("expected 0-pivot optimal"),
    }

    // 0-pivot structural Farkas ray when `RA = 0` identity is violated (`Rb != 0`).
    let lp_bad = StandardFormLp::build(a, vec![q_from_u64(4), q_from_u64(6), q_from_u64(11)], c)
        .expect("bad LP");
    let bad_sol = solve_standard_form(&lp_bad).expect("infeasible");
    verify_lp_solution(&lp_bad, &bad_sol).expect("Farkas verified");
    match bad_sol {
        LpSolution::Infeasible {
            from_structural_reduction,
            farkas_ray: _,
        } => assert!(from_structural_reduction),
        LpSolution::Optimal {
            primal: _,
            dual: _,
            objective: _,
            basis: _,
            pivots: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => panic!("expected structural infeas"),
    }

    // B. Exact `exact::amount::ScalarExpr` quadratic rounded exchange fee:
    //    ceil_cent(0.035 * qty * price * (1 - price / payout)) at qty=100, price=0.50, payout=1 -> $0.88!
    let fee_expr = ScalarExpr::Round {
        mode: Rounding::Up,
        quantum: pos_q(1, 100),
        a: Box::new(ScalarExpr::Mul {
            a: Box::new(ScalarExpr::Mul {
                a: Box::new(ScalarExpr::Mul {
                    a: Box::new(ScalarExpr::Const { value: qu(7, 200) }),
                    b: Box::new(ScalarExpr::Input {
                        name: FeeInput::Quantity,
                    }),
                }),
                b: Box::new(ScalarExpr::Input {
                    name: FeeInput::Price,
                }),
            }),
            b: Box::new(ScalarExpr::Add {
                a: Box::new(ScalarExpr::Const { value: Q::one() }),
                b: Box::new(ScalarExpr::Neg {
                    a: Box::new(ScalarExpr::DivOr {
                        a: Box::new(ScalarExpr::Input {
                            name: FeeInput::Price,
                        }),
                        b: Box::new(ScalarExpr::Input {
                            name: FeeInput::Payout,
                        }),
                        otherwise: Box::new(ScalarExpr::Const { value: Q::zero() }),
                    }),
                }),
            }),
        }),
    };
    let fee_val = evaluate_fee_expr(
        &fee_expr,
        &OrderFeeEnv {
            quantity: q_from_u64(100),
            price: qu(1, 2),
            payout: Q::one(),
        },
    );
    assert!(fee_val == qu(88, 100));

    // C. Tier-1 L2 bracket + non-convex `flat_ticket_fee` control + dual shadow-price forgery rejection!
    let books = vec![
        InstrumentBook::new(
            vec![BookLevel::new(qu(45, 100), q_from_u64(10), qu(1, 100)).expect("lvl")],
            vec![BookLevel::new(qu(40, 100), q_from_u64(10), qu(1, 100)).expect("lvl")],
        ),
        InstrumentBook::new(
            vec![BookLevel::new(qu(50, 100), q_from_u64(6), qu(1, 100)).expect("lvl")],
            vec![BookLevel::new(qu(45, 100), q_from_u64(6), qu(1, 100)).expect("lvl")],
        ),
    ];
    let exhaustive_worlds = vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]];
    let bracket = solve_tier1_bracket(&books, &exhaustive_worlds, &[], None).expect("bracket");
    assert!(bracket.is_certified_surplus());
    assert!(bracket.primal.lower_bound == qu(18, 100));
    assert!(bracket.gap().is_zero());

    // Negative control: forging `dual.shadow_prices` to claim a live arb is dead MUST FAIL!
    let mut forged = bracket.clone();
    forged.dual.shadow_prices = vec![qu(45, 100), qu(50, 100)];
    forged.dual.upper_bound = Q::zero();
    assert!(verify_tier1_bracket(&books, &exhaustive_worlds, &[], None, &forged).is_err());

    // Non-convex flat ticket fee control: $2.00 brokerage ticket minimum kills a $0.18 gross spread!
    let books_with_ticket = vec![
        InstrumentBook::with_ticket_fee(
            books[0].asks.clone(),
            books[0].bids.clone(),
            q_from_u64(2),
        )
        .expect("ticket book"),
        books[1].clone(),
    ];
    let ticket_bracket = solve_tier1_bracket(&books_with_ticket, &exhaustive_worlds, &[], None)
        .expect("ticket solved");
    assert!(
        !ticket_bracket.is_certified_surplus() && ticket_bracket.primal.lower_bound.is_zero(),
        "non-convex $2.00 ticket fee must suppress $0.18 gross spread"
    );

    // CEGIS control: injecting non-exhaustive all-NO world collapses surplus to 0!
    let mut injected = false;
    let outcome = run_cegis_bracket(&books, exhaustive_worlds, &[], None, 5, |weights| {
        if !injected && weights.iter().any(Q::is_positive) {
            injected = true;
            Ok(Some(vec![Q::zero(), Q::zero()]))
        } else {
            Ok(None)
        }
    })
    .expect("CEGIS");
    match outcome {
        CegisOutcome::PrunedNoArb {
            bracket: b_after,
            iterations,
            working_worlds,
        } => {
            assert_eq!(iterations, 2);
            assert_eq!(working_worlds, 3);
            assert!(b_after.dual.upper_bound.is_zero());
        }
        CegisOutcome::Certified {
            bracket: _,
            iterations: _,
            working_worlds: _,
        }
        | CegisOutcome::MaxIterationsReached {
            last_bracket: _,
            iterations: _,
        } => panic!("CEGIS must prune non-exhaustive basket"),
    }

    // D. Wave 3A Dated Calendar-Arbitrage Funding (`dated_calendar_funded_npv_sound`):
    //    c_NO1 = 0.45, c_YES2 = 0.50, d_02 = 0.99, R_12 >= 1.10 -> n = 10/11, cost = 0.45*10/11 + 0.50 = 100/110 < 0.99!
    let cal =
        certify_dated_calendar_arb(&qu(45, 100), &qu(50, 100), &pos_q(99, 100), &pos_q(11, 10))
            .expect("cal")
            .expect("positive dated calendar arb");
    assert!(cal.early_no1_ratio == qu(10, 11));
    assert!(cal.certified_funded_npv.is_positive());

    // E. Wave 3B Model-Free Put-Strip ES Bound (`model_free_option_es_bound`):
    let puts = vec![
        PutStripQuote {
            strike: q_from_u64(95),
            forward_put_price: q_from_u64(1),
        },
        PutStripQuote {
            strike: q_from_u64(90),
            forward_put_price: qu(1, 5),
        },
    ];
    // At S_0 = 100, Lambda = 1, beta = 1/10 (ratio 10):
    // K=95 -> 5 + 10*1 = 15; K=90 -> 10 + 10*0.2 = 12 (optimal!).
    let es_b = model_free_put_strip_es_bound(&q_from_u64(100), &PosQ::one(), &pos_q(1, 10), &puts)
        .expect("put strip ES");
    assert_eq!(es_b.optimal_strike_index, 1);
    assert!(es_b.upper_bound == q_from_u64(12));
}

// =================================================================================================
// 3. Pillars 1, 7, 9, 9.2: Factor-Graph Separator Optimizer & Clique Merge, Universal
//    `PiecewiseAffinePayoff` Algebra (incl. Scalar & Box & Digital Jump), Top-k CVaR Sub-Basket,
//    Joint Dealership 3-Cycle Super-Additive Packing, Handelman Sharp Cuts, Dual Mirror Descent & PBox
// =================================================================================================

#[test]
fn pillars_1_7_9_replication_factor_graph_dealership_handelman_and_pbox() {
    // A. FactorGraph: Min-Sum VE catches locally-consistent globally-empty odd 3-cycle!
    let neq = vec![vec![0, 1], vec![1, 0]];
    let odd_cycle = FactorGraph::build(
        vec![2, 2, 2],
        vec![
            FactorClique {
                vars: vec![0, 1],
                allowed_tuples: neq.clone(),
            },
            FactorClique {
                vars: vec![1, 2],
                allowed_tuples: neq.clone(),
            },
            FactorClique {
                vars: vec![2, 0],
                allowed_tuples: neq,
            },
        ],
    )
    .expect("odd cycle");
    let zero_costs = vec![vec![Q::zero(), Q::zero()]; 3];
    assert!(min_sum_ve(&odd_cycle, &zero_costs).expect("ve").is_none());

    // Frustrated-cycle clique merge closes odd-cycle emptiness directly!
    let (merged1, costs1) = odd_cycle
        .merge_cliques(&zero_costs, 0, 1)
        .expect("merge 0,1");
    let (merged2, costs2) = merged1
        .merge_cliques(&costs1, 0, 1)
        .expect("merge remaining");
    assert!(merged2.cliques[0].allowed_tuples.is_empty());
    assert!(costs2[0].is_empty());

    // Monotone coordinate-ascent separator optimizer closes chain gap automatically from 2 -> 5!
    let eq = vec![vec![0, 0], vec![1, 1]];
    let chain = FactorGraph::build(
        vec![2, 2],
        vec![
            FactorClique {
                vars: vec![0, 1],
                allowed_tuples: eq,
            },
            FactorClique {
                vars: vec![1],
                allowed_tuples: vec![vec![0], vec![1]],
            },
        ],
    )
    .expect("chain");
    let costs = vec![
        vec![q_from_u64(5), q_from_u64(1)],
        vec![q_from_u64(1), q_from_u64(4)],
    ];
    let (best_w, best_c) = min_sum_ve(&chain, &costs).expect("ve").expect("feasible");
    assert_eq!(best_w, vec![1, 1]);
    assert!(best_c == q_from_u64(5));
    let (msgs, opt_lb) = optimize_separator_messages(&chain, &costs, 3)
        .expect("opt")
        .expect("consistent");
    assert!(opt_lb == q_from_u64(5));
    assert!(evaluate_separator_lower_bound(&chain, &costs, &msgs).expect("eval") == q_from_u64(5));

    // B. Universal closed `PiecewiseAffinePayoff` algebra (ZERO closed instrument enum!):
    //    Verify CallVertical + PutVertical == Constant(100) across ALL S in Q_{>=0}, plus Scalar linear band!
    let k_lo = q_from_u64(100);
    let k_hi = q_from_u64(101);
    let mult = q_from_u64(100);
    for spot in [q_from_u64(0), q_from_u64(90), qu(201, 2), q_from_u64(150)] {
        assert!(
            call_vertical_payoff(&mult, &k_lo, &k_hi, &spot)
                .add(&put_vertical_payoff(&mult, &k_lo, &k_hi, &spot))
                == q_from_u64(100)
        );
    }
    let cv =
        PiecewiseAffinePayoff::call_vertical(k_lo.clone(), k_hi.clone(), mult.clone()).expect("cv");
    let pv = PiecewiseAffinePayoff::put_vertical(k_lo.clone(), k_hi.clone(), mult).expect("pv");
    assert!(cv.add(&pv).exact_infimum_over_nonneg_q().expect("inf") == q_from_u64(100));

    let box_books = vec![
        InstrumentBook::new(
            vec![BookLevel::new(q_from_u64(48), q_from_u64(5), Q::zero()).expect("l")],
            vec![],
        ),
        InstrumentBook::new(
            vec![BookLevel::new(q_from_u64(50), q_from_u64(5), Q::zero()).expect("l")],
            vec![],
        ),
    ];
    let (_, box_b) = propose_piecewise_replication_bracket(&[cv, pv], &box_books).expect("box arb");
    assert!(box_b.is_certified_surplus() && box_b.primal.lower_bound == q_from_u64(10));

    // Scalar linear band vs digital jump control (Triplet 5 P0 #1):
    // ScalarLinearBand[100, 101] (payout 1) does NOT dominate Digital(>= 100), DOES dominate Digital(>= 101)!
    let scalar = PiecewiseAffinePayoff::scalar_linear_band(k_lo.clone(), k_hi.clone(), Q::one())
        .expect("scalar");
    let dig100 = PiecewiseAffinePayoff::digital_at_or_above(k_lo, Q::one()).expect("d100");
    let dig101 = PiecewiseAffinePayoff::digital_at_or_above(k_hi, Q::one()).expect("d101");
    let trap_books = vec![
        InstrumentBook::new(
            vec![BookLevel::new(qu(40, 100), q_from_u64(10), Q::zero()).expect("l")],
            vec![],
        ),
        InstrumentBook::new(
            vec![],
            vec![BookLevel::new(qu(60, 100), q_from_u64(10), Q::zero()).expect("l")],
        ),
    ];
    let (_, trap_b) = propose_piecewise_replication_bracket(&[scalar.clone(), dig100], &trap_books)
        .expect("trap");
    assert!(trap_b.is_provably_dead());
    let (_, valid_b) =
        propose_piecewise_replication_bracket(&[scalar, dig101], &trap_books).expect("valid");
    assert!(valid_b.is_certified_surplus() && valid_b.primal.lower_bound == q_from_u64(2));

    // C. Pillar 7 Variable-Quantity Top-k / CVaR L2 Sub-Basket Superhedging LP:
    //    k = 1 exclusive set with 3 legs bidding 0.50 (qty 10), 0.40 (qty 10), 0.30 (qty 10):
    //    Shorting all 3 at qty 10 collects 12.00 against max liability 10.00 -> certified +$2.00 surplus!
    let sub_books = vec![
        InstrumentBook::new(
            vec![],
            vec![BookLevel::new(qu(50, 100), q_from_u64(10), Q::zero()).expect("l")],
        ),
        InstrumentBook::new(
            vec![],
            vec![BookLevel::new(qu(40, 100), q_from_u64(10), Q::zero()).expect("l")],
        ),
        InstrumentBook::new(
            vec![],
            vec![BookLevel::new(qu(30, 100), q_from_u64(10), Q::zero()).expect("l")],
        ),
    ];
    let topk = solve_topk_cvar_subbasket(&sub_books, &Q::one(), None).expect("topk");
    assert!(topk.bid_proceeds == q_from_u64(12));
    assert!(topk.max_settlement_liability == q_from_u64(10));
    assert!(topk.certified_surplus == q_from_u64(2));

    // D. Pillar 9 Boolean 3-Cycle Super-Additive Dealership Packing (`exploit_boolean_3cycle_packing_beats_all_singles_and_pairs`):
    //    8 worlds of (x1, x2, x3) in {0,1}^3 conditioned on A=1:
    //    H1 = (1-x1)x2, H2 = (1-x2)x3, H3 = (1-x3)x1 => H1+H2+H3 <= 1 everywhere!
    //    Parent A costs $0.70, each claim sells for $0.30:
    //      any singleton loses -$0.40, any pair loses -$0.10, ALL 3 packed onto 1 A locks +$0.20!
    let mut h1 = Vec::new();
    let mut h2 = Vec::new();
    let mut h3 = Vec::new();
    for x1 in [0u64, 1] {
        for x2 in [0u64, 1] {
            for x3 in [0u64, 1] {
                h1.push(q_from_u64((1 - x1) * x2));
                h2.push(q_from_u64((1 - x2) * x3));
                h3.push(q_from_u64((1 - x3) * x1));
            }
        }
    }
    let parent_a = DealershipParentSpec {
        world_payoffs: vec![Q::one(); 8],
        unit_cost: qu(70, 100),
        max_qty: Q::one(),
    };
    let claims = vec![
        DealershipClaimSpec {
            world_liabilities: h1,
            net_sale_price: qu(30, 100),
            unit_collateral: Q::zero(),
            max_qty: Q::one(),
        },
        DealershipClaimSpec {
            world_liabilities: h2,
            net_sale_price: qu(30, 100),
            unit_collateral: Q::zero(),
            max_qty: Q::one(),
        },
        DealershipClaimSpec {
            world_liabilities: h3,
            net_sale_price: qu(30, 100),
            unit_collateral: Q::zero(),
            max_qty: Q::one(),
        },
    ];
    let pack = solve_joint_dealership_packing_lp(
        &vec![Q::zero(); 8],
        &q_from_u64(10),
        &[parent_a],
        &claims,
    )
    .expect("3-cycle packing");
    assert!(pack.parent_buys[0] == Q::one());
    assert!(pack.claim_sales == vec![Q::one(), Q::one(), Q::one()]);
    assert!(pack.net_surplus == qu(20, 100)); // +$0.20 exact super-additive profit!

    // E. Pillar 9 Order-Polytope Bernstein-Handelman exact rational sharp bounds:
    assert!(order_polytope_handelman_bound(1, 1).expect("1,1") == qu(1, 4));
    assert!(order_polytope_handelman_bound(2, 1).expect("2,1") == qu(4, 27));
    assert!(order_polytope_handelman_bound(3, 1).expect("3,1") == qu(27, 256));

    // F. Pillar 9 Online Dual Mirror Descent exact projected step:
    let next_theta = online_dual_mirror_descent_step(
        &[qu(1, 2), qu(1, 10)],
        &pos_q(1, 5),
        &[qu(1, 2), q_from_u64(2)],
        &[Q::one(), Q::zero()],
    )
    .expect("mirror step");
    // idx 0: 1/2 - 1/5*(1/2 - 1) = 3/5; idx 1: max(0, 1/10 - 2/5) = 0!
    assert!(next_theta[0] == qu(3, 5));
    assert!(next_theta[1].is_zero());

    // G. Pillar 9.2 Non-Convex RandomSet / PBox Short-Basket Valuation (no premature [1,5] -> 1 collapse!):
    let pbox = evaluate_pbox_short_basket(
        &qu(25, 10),
        &Q::one(),
        &[
            FocalCapElement {
                sup_cap: q_from_u64(1),
                mass: qu(3, 4),
            },
            FocalCapElement {
                sup_cap: q_from_u64(5),
                mass: qu(1, 4),
            },
        ],
    )
    .expect("pbox");
    assert!(pbox.global_sup_cap == q_from_u64(5));
    assert!(pbox.unconditional_structural_floor == qr(-25, 10)); // 2.5 - 5 = -2.5 (catches multi-winner!)
    assert!(pbox.choquet_lower_expected_surplus == qu(5, 10)); // 2.5 - (0.75*1 + 0.25*5) = +0.5!
}

// =================================================================================================
// 4. Pillars 2, 3, 4, 6, 8, 9.2 + Query.lean §6: Execution Truth, Clearing Margin, Tranche
//    Recycling (`$10 -> $1,000` in 1,003 tranches!), 4-Account Treasury & Segregated-Pool Funded
// =================================================================================================

#[test]
fn pillars_2_3_4_6_8_execution_tranche_100x_treasury_and_segregated_funding() {
    // A. Pillar 2 `jointCashInventory_min_exact` (`counterexample_naive_max_understates_loss`):
    //    Confirmed qty = 20 @ mark 0.50 -> y = 0 gives -$10.00 mark loss; pending buy [0, 10] @ 0.49
    //    gives additional -$4.90 -> exact joint worst-case = -$14.90 (NOT naive max = -$10.00!).
    let pending = vec![
        PendingOrderInterval::new(0, true, qu(49, 100), Q::zero(), q_from_u64(10)).expect("int"),
    ];
    let (worst_pnl, worst_f) =
        joint_cash_inventory_min_pnl(&[q_from_u64(20)], &[qu(50, 100)], &[Q::zero()], &pending)
            .expect("joint");
    assert!(worst_pnl == qr(-149, 10));
    assert!(worst_f[0] == q_from_u64(10));

    // B. Pillar 2 Exact O(|Gamma|*M) fractional partial-fill worst-case exposure (multi-world):
    //    7 negative standalone legs [-10c]*6 + [-5c] -> global fractional partial-fill infimum = -65c!
    let seven_worlds = vec![vec![Q::zero(); 7]];
    let seven_qtys = vec![Q::one(); 7];
    let seven_costs = vec![
        qu(10, 100),
        qu(10, 100),
        qu(10, 100),
        qu(10, 100),
        qu(10, 100),
        qu(10, 100),
        qu(5, 100),
    ];
    let seven_flats = vec![Q::zero(); 7];
    assert!(
        verify_partial_fill_exposure(&seven_worlds, &seven_qtys, &seven_costs, &seven_flats, None)
            .expect("partial fill min")
            == qr(-65, 100)
    );

    // C. Pillar 2 Global n!-optimal fragility ordering (`certain_leg_strictly_last`) & adaptive recourse:
    let legs = vec![
        SequentialLegSpec {
            id: 0,
            fill_prob: Q::one(),
            unwind_cost: qu(5, 100),
        },
        SequentialLegSpec {
            id: 1,
            fill_prob: qu(1, 2),
            unwind_cost: qu(10, 100),
        },
        SequentialLegSpec {
            id: 2,
            fill_prob: qu(1, 4),
            unwind_cost: qu(10, 100),
        },
    ];
    let (order, _exp_u) = optimal_fragility_order(&legs).expect("fragility");
    assert_eq!(order, vec![2, 1, 0]); // guaranteed-fill leg 0 strictly last!
    assert!(adaptive_recourse_value(&qu(45, 100), &qu(50, 100), &qu(48, 100)) == qu(5, 100));

    // D. Pillar 4 Clearing margin & tranche-chunked recycling (`checked_tranche_recycling_witness`):
    assert!(
        mutually_exclusive_short_margin(&[q_from_u64(4), q_from_u64(9), q_from_u64(2)]).expect("m")
            == q_from_u64(9)
    );
    assert!(directional_ladder_margin(&[q_from_u64(10), q_from_i64(-10)]).is_zero()); // buy lower, sell higher -> $0 margin!
    assert!(directional_ladder_margin(&[q_from_i64(-10), q_from_u64(10)]) == q_from_u64(10));
    // $10 clears 10-lot tranche on 45c/50c (c_peak = 0.95) and exits at $10.50!
    let (tranches, final_b) = plan_self_financing_tranches(
        &q_from_u64(10),
        &qu(45, 100),
        &qu(50, 100),
        &q_from_u64(10),
        true,
    )
    .expect("tranche");
    assert_eq!(tranches.len(), 1);
    assert!(tranches[0] == q_from_u64(10));
    assert!(final_b == qu(105, 10));

    // E. Pillar 6 Exact 100x Whole-Contract Originating-Event Tranche Construction
    //    (`whole_contract_100x_exact_1003_tranches`: $10 -> $1,000 in EXACTLY 1,003 tranches across 20 events!):
    let twenty_events = vec![
        OriginatingEventSpec {
            depth: q_from_u64(990),
            net_edge_per_unit: qu(5, 100),
            returned_collateral_per_unit: Q::one(),
        };
        20
    ];
    let cap_plan =
        plan_originating_event_capacity(&q_from_u64(10), &twenty_events, 5_000).expect("100x plan");
    assert!(cap_plan.fixed_point_cash_ceiling == q_from_u64(1_000));
    assert!(cap_plan.realized_final_cash == q_from_u64(1_000));
    assert!(cap_plan.total_units_executed == q_from_u64(19_800));
    assert_eq!(cap_plan.tranches_executed, 1_003); // EXACT Lean theorem match!

    // F. Pillar 3 Canonical 4-Account Treasury Conservation & Anti-Martingale Guard:
    let pool_a = PoolKey::of(b"clearing-a", b"main");
    let pool_b = PoolKey::of(b"clearing-b", b"shard-2");
    let mut cash_map = BTreeMap::new();
    cash_map.insert(pool_a.clone(), q_from_u64(100));
    cash_map.insert(pool_b.clone(), q_from_u64(50));
    let mut tr = TreasuryState::new(cash_map, BTreeMap::new());
    let eq0 = tr.total_credal_equity();
    assert!(eq0 == q_from_u64(150));
    // Negative control: Martingale refill WITHOUT provenance-matched `mig_avail` MUST FAIL!
    assert!(tr
        .initiate_transfer(
            "bad-refill".to_owned(),
            &pool_a,
            &pool_b,
            &pos_q(25, 1),
            &Q::zero(),
            &q_from_u64(100)
        )
        .is_err());
    // Positive: credit verified migration -> initiate (idempotent) -> settle -> exact conservation!
    tr.credit_verified_migration(pool_a.clone(), pool_b.clone(), &pos_q(20, 1))
        .expect("credit mig");
    assert!(tr
        .initiate_transfer(
            "tx-1".to_owned(),
            &pool_a,
            &pool_b,
            &pos_q(20, 1),
            &qu(1, 2),
            &q_from_u64(100)
        )
        .expect("init"));
    assert!(!tr
        .initiate_transfer(
            "tx-1".to_owned(),
            &pool_a,
            &pool_b,
            &pos_q(20, 1),
            &qu(1, 2),
            &q_from_u64(100)
        )
        .expect("idempotent retry"));
    assert!(tr.total_credal_equity() == eq0.sub(&qu(1, 2)));
    tr.settle_transfer("tx-1").expect("settle");
    assert!(tr.total_credal_equity() == eq0.sub(&qu(1, 2)));
    assert!(tr.cash[&pool_b] == q_from_u64(70));

    // G. Pillar 8 Prefix Release Gate & Pillar 9.2 Disjoint RFQ/Passive-Exit Partition:
    assert!(
        verify_phase2_prefix_release(&q_from_u64(10), &q_from_u64(5), &q_from_u64(18)).is_err()
    );
    assert!(
        verify_phase2_prefix_release(&q_from_u64(10), &q_from_u64(8), &q_from_u64(18))
            .expect("ok")
            .is_zero()
    );
    assert!(
        verify_disjoint_rfq_exit_partition(&q_from_u64(10), &q_from_u64(7), &q_from_u64(4))
            .is_err()
    );
    assert!(
        verify_disjoint_rfq_exit_partition(&q_from_u64(10), &q_from_u64(6), &q_from_u64(4))
            .expect("ok")
            .is_zero()
    );

    // H. Query.lean §6 Segregated-Pool Positive + Wrong-System Controls:
    let healthy_pools = vec![
        PoolBalance {
            pool: pool_a.clone(),
            cash: q_from_u64(100),
            existing_encumbrance: Q::zero(),
        },
        PoolBalance {
            pool: pool_b.clone(),
            cash: q_from_u64(50),
            existing_encumbrance: Q::zero(),
        },
    ];
    let w_cash = build_and_verify_funding_witness(
        &healthy_pools,
        &FundingSpec::CashSecured {
            pool: pool_a.clone(),
            qty: q_from_u64(10),
            limit_px: qu(60, 100),
            max_fee_per_ct: qu(1, 100),
            max_flat_fee: Q::zero(),
        },
    )
    .expect("cash secured");
    assert!(w_cash.per_pool_additional_reserve[&pool_a] == qu(61, 10));

    let w_cred = build_and_verify_funding_witness(
        &healthy_pools,
        &FundingSpec::AtomicCreditVertical {
            pool: pool_a.clone(),
            qty: Q::one(),
            k_lo: q_from_u64(500),
            k_hi: q_from_u64(501),
            multiplier: q_from_u64(100),
            min_credit: q_from_u64(30),
            max_fee_per_ct: Q::zero(),
            max_flat_fee: q_from_u64(2),
        },
    )
    .expect("credit vertical");
    assert!(w_cred.per_pool_additional_reserve[&pool_a] == q_from_u64(72));

    let impaired = vec![
        PoolBalance {
            pool: pool_a.clone(),
            cash: q_from_u64(10_000),
            existing_encumbrance: Q::zero(),
        },
        PoolBalance {
            pool: pool_b.clone(),
            cash: q_from_u64(10),
            existing_encumbrance: q_from_u64(11),
        },
    ];
    assert!(verify_funding_witness(&impaired, &w_cash).is_err());

    let underfunded_a = vec![
        PoolBalance {
            pool: pool_a.clone(),
            cash: q_from_u64(50),
            existing_encumbrance: Q::zero(),
        },
        PoolBalance {
            pool: pool_b.clone(),
            cash: q_from_u64(200),
            existing_encumbrance: Q::zero(),
        },
    ];
    assert!(build_and_verify_funding_witness(
        &underfunded_a,
        &FundingSpec::MultiLegAsync {
            legs: vec![
                AsyncLegFundingSpec {
                    pool: pool_a.clone(),
                    qty: q_from_u64(100),
                    limit_px: qu(3, 5),
                    max_fee_per_ct: Q::zero(),
                    post_fill_collateral_per_ct: Q::zero(),
                    max_flat_fee: Q::zero(),
                },
                AsyncLegFundingSpec {
                    pool: pool_b,
                    qty: q_from_u64(100),
                    limit_px: qu(7, 20),
                    max_fee_per_ct: Q::zero(),
                    post_fill_collateral_per_ct: Q::zero(),
                    max_flat_fee: Q::zero(),
                },
            ],
        },
    )
    .is_err());

    let hedge_pools = vec![PoolBalance {
        pool: pool_a.clone(),
        cash: q_from_u64(2),
        existing_encumbrance: Q::one(),
    }];
    assert!(build_and_verify_funding_witness(
        &hedge_pools,
        &FundingSpec::CancelOrder {
            pool: pool_a,
            post_cancel_encumbrance: q_from_u64(5),
        },
    )
    .is_err());
}

// =================================================================================================
// 5. Credal KR / GROW / Censoring / FundedTicketLedger / Brown-Smith-Sun / Universal Mixture /
//    Whittle Inventory Next-Action Controls
// =================================================================================================

#[test]
fn credal_grow_kr_escrow_bss_universal_mixture_and_toxicity_controls() {
    let grid = PosMag::from_u64(1000).expect("1000 > 0");
    let p_mkt = DiscreteLaw::of(vec![qu(1, 2), qu(1, 2)]).expect("mkt");
    let p_model = DiscreteLaw::of(vec![qu(7, 8), qu(1, 8)]).expect("model");
    let (e_vals, e_exp) = grow_floored_step(&p_mkt, &p_model, &grid).expect("grow");
    assert_eq!(e_vals.len(), 2);
    assert!(!e_exp.sub(&Q::one()).is_positive());
    let (_lr, lr_exp) = shrunk_lr_evalue(&p_mkt, &p_model, &qu(1, 2)).expect("shrunk lr");
    assert!(lr_exp == Q::one());
    assert!(evalue_alarm_bound(&pos_q(20, 1)) == qu(1, 20));

    let (b_lo, b_hi) = censoring_brier_bracket(&[qu(1, 10), qu(1, 5)], 1).expect("brier");
    assert!(b_lo == qu(1, 10) && b_hi == qu(13, 30));

    // KR transport controls (with checked conditioning-event support + mandatory hard solvency):
    let causal_cond = exact::certificate::CertConditioningWitness {
        conditioning_event_worlds: vec![0, 1],
        conditioning_mass_floor: Q::one(),
        model_training_cut: 10,
        issued_cut: 20,
        determination_cut: exact::opt::Opt::Some { value: 30 },
    };
    let uncovered_cond = exact::certificate::CertConditioningWitness {
        conditioning_event_worlds: Vec::new(),
        conditioning_mass_floor: Q::zero(),
        model_training_cut: 10,
        issued_cut: 20,
        determination_cut: exact::opt::Opt::Some { value: 30 },
    };
    let payoff = vec![Q::one(), q_from_i64(-1)];
    let downside = vec![Q::zero(), Q::one()];
    assert!(propose_credal_transport(CredalTransportRequest {
        anchors: vec![p_mkt.clone()],
        kl_budget_rho: qu(1, 8),
        grid_scale: grid.clone(),
        payoff_vec: payoff.clone(),
        downside_vec: downside.clone(),
        min_expected: Q::zero(),
        loss_budget: Q::one(),
        hard_solvency_cap: Q::one(),
        conditioning: causal_cond.clone(),
    })
    .is_err());

    let cert = propose_credal_transport(CredalTransportRequest {
        anchors: vec![p_model.clone()],
        kl_budget_rho: qu(1, 32),
        grid_scale: grid.clone(),
        payoff_vec: payoff.clone(),
        downside_vec: downside.clone(),
        min_expected: qu(1, 4),
        loss_budget: qu(1, 2),
        hard_solvency_cap: Q::one(),
        conditioning: causal_cond,
    })
    .expect("Tier-2 KR transport certifies");
    assert!(cert.transported_pay_floor == qu(1, 2));
    assert!(cert.transported_downside_ceil == qu(1, 4));

    // Unconditioned transport MUST FAIL!
    assert!(propose_credal_transport(CredalTransportRequest {
        anchors: vec![p_model],
        kl_budget_rho: qu(1, 32),
        grid_scale: grid,
        payoff_vec: payoff,
        downside_vec: downside,
        min_expected: qu(1, 4),
        loss_budget: qu(1, 2),
        hard_solvency_cap: Q::one(),
        conditioning: uncovered_cond,
    })
    .is_err());

    // Opening-time escrowed `FundedTicketLedger` (`ESREscrowState`):
    let mut ledger = FundedTicketLedger::new(q_from_u64(4)).expect("ledger");
    ledger
        .open_ticket(1, q_from_u64(3), Q::one())
        .expect("open 1");
    assert!(*ledger.avail_wealth() == Q::one() && *ledger.gross_funding() == q_from_u64(5));
    ledger.refund_ticket(1).expect("refund 1");
    // Refund returns ONLY `r=3` to `avail_wealth` (back to 4) while `gross_funding` stays 5!
    assert!(*ledger.avail_wealth() == q_from_u64(4) && *ledger.gross_funding() == q_from_u64(5));
    ledger
        .open_ticket(2, q_from_u64(4), Q::one())
        .expect("open 2");
    ledger.settle_ticket(2, &q_from_u64(2)).expect("settle 2");
    assert!(*ledger.avail_wealth() == q_from_u64(10));
    assert!(ledger.alarm_triggered(&pos_q(10, 1)));

    // Exact Brown-Smith-Sun Information-Relaxation Upper Bound (`info_relaxation_weak_duality`):
    // 2-step stopping tree with 2 states: evaluating at `v_hat == V*` gives EXACT 0-gap equality!
    let t0 = vec![
        DiscreteLaw::of(vec![qu(1, 2), qu(1, 2)]).expect("l"),
        DiscreteLaw::of(vec![qu(1, 4), qu(3, 4)]).expect("l"),
    ];
    let rewards = vec![
        vec![qu(5, 10), qu(5, 10)],
        vec![q_from_u64(1), Q::zero()],
        vec![q_from_u64(2), Q::zero()],
    ];
    // True V*: t=2 [2, 0], t=1: s0=max(1, 1)=1, s1=max(0, 1/2)=1/2; t=0: s0=max(0.5, 0.75)=0.75!
    let v_star = vec![
        vec![qu(3, 4), qu(5, 8)],
        vec![Q::one(), qu(1, 2)],
        vec![q_from_u64(2), Q::zero()],
    ];
    let (v0_opt, ir_exact) =
        exact_bss_stopping_upper_bound(&[t0.clone(), t0.clone()], &rewards, &v_star, 0)
            .expect("bss");
    assert!(v0_opt == qu(3, 4));
    assert!(ir_exact == qu(3, 4)); // Exact zero-variance equality at V*!
                                   // Zero penalty (`v_hat = 0`) yields strictly looser foresight bound >= V*!
    let zero_v = vec![vec![Q::zero(); 2]; 3];
    let (_, ir_zero) =
        exact_bss_stopping_upper_bound(&[t0.clone(), t0], &rewards, &zero_v, 0).expect("bss0");
    assert!(ir_zero.sub(&v0_opt).is_positive());

    // Pillar 5 Universal Causal Mixture telescoping:
    let (w_univ, w_exp) = universal_causal_mixture_wealth(
        &p_mkt,
        &[vec![qu(3, 2), qu(1, 2)], vec![qu(4, 3), q_from_u64(2)]],
    )
    .expect("univ");
    // Expert 0: 3/2 * 4/3 = 2; Expert 1: 1/2 * 2 = 1 -> 1/2 * (2 + 1) = 3/2!
    assert!(w_exp[0] == q_from_u64(2) && w_exp[1] == Q::one());
    assert!(w_univ == qu(3, 2));

    // Inventory next-action toxicity tie-breaker: CancelRestingOnToxicity MUST rank strictly #1!
    let lot_calm = OwnedLotContext {
        qty: pos_q(10, 1),
        kr_hold_value_per_unit: qu(60, 100),
        time_to_settlement_secs: pos_q(3600, 1),
        immediate_exit_net_per_unit: qu(55, 100),
        passive_exit_net_per_unit: qu(62, 100),
        passive_fill_prob: qu(1, 2),
        passive_expected_wait_secs: pos_q(60, 1),
        passive_lip_reward_per_unit: qu(1, 100),
        alt_capital_velocity_per_sec: qu(1, 100_000),
        esr_toxicity_alarm: false,
        has_resting_quote: true,
    };
    assert_eq!(
        evaluate_inventory_next_actions(&lot_calm).expect("calm")[0].action,
        InventoryNextAction::PostPassiveReduce
    );
    let mut lot_toxic = lot_calm;
    lot_toxic.esr_toxicity_alarm = true;
    let toxic_ranked = evaluate_inventory_next_actions(&lot_toxic).expect("toxic");
    assert_eq!(
        toxic_ranked[0].action,
        InventoryNextAction::CancelRestingOnToxicity
    );
    assert!(toxic_ranked
        .iter()
        .all(|r| r.action != InventoryNextAction::PostPassiveReduce));
}

// =================================================================================================
// 6. Pillars 2, 3, 4, 5, 8: Dinkelbach Optimal Quote Set, Marshall-Olkin Common-Shock Offset
//    Maker, Semi-Markov Endogenous 4.5x Teleportation & Davis-Norman Wedge, Unified Fill-Coupled
//    Signed-Collateral LP (Cov(phi,Y) & Cash-Releasing Exit), Credal Kelly Hypograph LP vs Linear
//    EV Overbetting, Shadow Prices, Anti-Martingale Transfer & Funded VoI
// =================================================================================================

#[test]
fn pillars_2_3_4_5_8_growth_dinkelbach_semi_markov_fill_tilt_kelly_and_voi() {
    // A. Pillar 4 Dinkelbach Optimal Quote Set (`dinkelbach_optimal_quote_set_exact`):
    //    Opp 0: alpha=1, g=2, tau=1 (ratio 2); Opp 1: alpha=1, g=1, tau=2 (ratio 0.5 < rho*=1) -> drops Opp 1!
    let dink = solve_dinkelbach_optimal_quote_set(&[
        RenewalOpportunity {
            id: "fast".to_owned(),
            intensity_alpha: Q::one(),
            log_gain_g: q_from_u64(2),
            occupation_tau: Q::one(),
        },
        RenewalOpportunity {
            id: "slow".to_owned(),
            intensity_alpha: Q::one(),
            log_gain_g: Q::one(),
            occupation_tau: q_from_u64(2),
        },
    ])
    .expect("dinkelbach");
    assert_eq!(dink.selected_indices, vec![0]);
    assert!(dink.optimal_growth_rate_rho == Q::one()); // 2 / (1 + 1) = 1 > (2+1)/(1+1+2) = 3/4!

    // B. Pillar 5 Marshall-Olkin Common-Shock Shared BP (`exploit_simultaneous_sweep_offset_maker` +
    //    `counterexample_correlated_shock_destroys_naive_breadth`):
    let zero_edge_opps = vec![
        RenewalOpportunity {
            id: "low".to_owned(),
            intensity_alpha: Q::one(),
            log_gain_g: Q::zero(),
            occupation_tau: Q::one(),
        },
        RenewalOpportunity {
            id: "high".to_owned(),
            intensity_alpha: Q::one(),
            log_gain_g: Q::zero(),
            occupation_tau: Q::one(),
        },
    ];
    let offset_shock = vec![CommonShockSpec {
        rate_beta: Q::one(),
        footprint: vec![0, 1],
        joint_collision_gain: qu(5, 100), // zero-margin simultaneous sweep harvests +5% even at g_L = g_H = 0!
        joint_collision_tau: Q::zero(),
    }];
    let offset_rate =
        marshall_olkin_renewal_rate(&zero_edge_opps, &offset_shock, &[0, 1]).expect("mo");
    assert!(offset_rate.is_positive());

    let toxic_shock = vec![CommonShockSpec {
        rate_beta: q_from_u64(2),
        footprint: vec![0, 1],
        joint_collision_gain: qr(-10, 100),
        joint_collision_tau: Q::one(),
    }];
    let naive_pos_opps = vec![
        RenewalOpportunity {
            id: "a".to_owned(),
            intensity_alpha: Q::one(),
            log_gain_g: qu(2, 100),
            occupation_tau: Q::one(),
        },
        RenewalOpportunity {
            id: "b".to_owned(),
            intensity_alpha: Q::one(),
            log_gain_g: qu(2, 100),
            occupation_tau: Q::one(),
        },
    ];
    assert!(
        marshall_olkin_renewal_rate(&naive_pos_opps, &toxic_shock, &[0, 1])
            .expect("toxic mo")
            .is_negative()
    );

    // C. Pillar 5 Endogenous Multi-Venue Semi-Markov Log-Growth LP (`exploit_endogenous_two_office_teleportation`):
    //    3 funding states: 0=bal, 1=officeA, 2=officeB.
    //    In `bal`: arb gains +10% (tau=1), moving 50/50 to officeA or officeB.
    //    In `officeA`/`officeB`: physical bridge takes tau=9, g=0 back to `bal` -> growth = 10% / 10 = 1%/step!
    //    Adding a `-1%` NEGATIVE-static-spread synthetic teleportation (tau=1) back to `bal` lifts growth
    //    4.5x from `1%/step` to `4.5%/step` AND derives `h*(bal) - h*(officeA) = +5.5%`!
    let base_actions = vec![
        SemiMarkovAction {
            name: "arb".to_owned(),
            from_state: 0,
            expected_log_gain: qu(10, 100),
            duration_tau: PosQ::one(),
            next_state_law: DiscreteLaw::of(vec![Q::zero(), qu(1, 2), qu(1, 2)]).expect("law"),
        },
        SemiMarkovAction {
            name: "bridgeA".to_owned(),
            from_state: 1,
            expected_log_gain: Q::zero(),
            duration_tau: pos_q(9, 1),
            next_state_law: DiscreteLaw::of(vec![Q::one(), Q::zero(), Q::zero()]).expect("law"),
        },
        SemiMarkovAction {
            name: "bridgeB".to_owned(),
            from_state: 2,
            expected_log_gain: Q::zero(),
            duration_tau: pos_q(9, 1),
            next_state_law: DiscreteLaw::of(vec![Q::one(), Q::zero(), Q::zero()]).expect("law"),
        },
    ];
    let sm_phys = solve_semi_markov_log_growth(3, &base_actions).expect("sm phys");
    assert!(sm_phys.optimal_growth_rho == qu(1, 100)); // 1%/step!

    let mut tele_actions = base_actions;
    tele_actions.push(SemiMarkovAction {
        name: "teleA".to_owned(),
        from_state: 1,
        expected_log_gain: qr(-1, 100), // NEGATIVE -1% static spread!
        duration_tau: PosQ::one(),
        next_state_law: DiscreteLaw::of(vec![Q::one(), Q::zero(), Q::zero()]).expect("law"),
    });
    tele_actions.push(SemiMarkovAction {
        name: "teleB".to_owned(),
        from_state: 2,
        expected_log_gain: qr(-1, 100),
        duration_tau: PosQ::one(),
        next_state_law: DiscreteLaw::of(vec![Q::one(), Q::zero(), Q::zero()]).expect("law"),
    });
    let sm_tele = solve_semi_markov_log_growth(3, &tele_actions).expect("sm tele");
    assert!(sm_tele.optimal_growth_rho == qu(9, 200)); // EXACT 4.5%/step (4.5x lift!)
    let bias_spread = sm_tele.bias_potential_h[0].sub(&sm_tele.bias_potential_h[1]);
    assert!(bias_spread == qu(11, 200)); // EXACT +5.5% endogenous bias potential!
                                         // Davis-Norman wedge check: expensive 2% fee + tau=2 bridge stays strictly INSIDE no-trade wedge!
    let (clears_expensive, _) =
        clears_davis_norman_transfer_wedge(&sm_tele, 1, 0, &qu(2, 100), &q_from_u64(2))
            .expect("dn");
    assert!(!clears_expensive);
    // Cheap 0% fee + tau=1 bridge CLEARS the Davis-Norman wedge (`0.055 > 0.045`)!
    let (clears_cheap, _) =
        clears_davis_norman_transfer_wedge(&sm_tele, 1, 0, &Q::zero(), &Q::one()).expect("dn2");
    assert!(clears_cheap);

    // D. Pillar 2 + 3 + 8 Unified Non-Atomic Fill-Coupled + Signed Collateral LP:
    //    1. Favorable fill-tilt covariance (`Cov(phi, Y) = +0.16`) turns `-2c` static edge into `+14c` profit!
    //    2. Cash-releasing exit (`signed_lockup = -$10`, standalone loss `-$1`) unlocks a `+$5` entry on a `$0`-cash pool!
    let pool_a = PoolKey::of(b"venue-a", b"main");
    let pool_b = PoolKey::of(b"venue-b", b"shard-2");
    let zero_cash_pool = vec![PoolBalance {
        pool: pool_a.clone(),
        cash: Q::zero(),
        existing_encumbrance: Q::zero(),
    }];
    let mut release_lock = BTreeMap::new();
    release_lock.insert(pool_a.clone(), q_from_i64(-10)); // RELEASES $10!
    let mut entry_lock = BTreeMap::new();
    entry_lock.insert(pool_a.clone(), q_from_u64(10)); // CONSUMES $10!
    let coupled_levels = vec![
        CollateralFillLevel {
            id: "cash-releasing-exit".to_owned(),
            depth: Q::one(),
            direction_sign: Q::one(),
            price: q_from_u64(1),
            expected_fill_by_law: vec![Q::one()],
            expected_payoff_by_law: vec![Q::zero()], // standalone -$1
            fill_payoff_cov_by_law: vec![Q::zero()],
            signed_pool_lockup: release_lock,
        },
        CollateralFillLevel {
            id: "fill-tilt-entry".to_owned(),
            depth: q_from_u64(100),
            direction_sign: Q::one(),
            price: qu(52, 100), // -2c static edge vs E[Y]=0.50
            expected_fill_by_law: vec![Q::one()],
            expected_payoff_by_law: vec![qu(50, 100)],
            fill_payoff_cov_by_law: vec![qu(16, 100)], // +16c favorable fill-tilt -> +14c/unit * 100 = +$14!
            signed_pool_lockup: entry_lock,
        },
    ];
    let u_sol =
        solve_unified_fill_collateral_lp(&zero_cash_pool, &coupled_levels, 1).expect("unified");
    assert!(u_sol.fractions == vec![Q::one(), Q::one()]);
    assert!(u_sol.guaranteed_worst_law_profit == q_from_u64(13)); // -$1 + $14 = +$13 unlocked from $0 cash!

    // E. Pillar 4 Exact Rational Concave-Log Credal Kelly Hypograph LP (`counterexample_linear_ev_vs_kelly_log_growth`):
    //    50/50 bet: win +100% (`r=+1`), lose -50% (`r=-1/2`).
    //    Linear EV prefers full size `f=1` (`E[W] = 1.25 > 1.125`), yet `f=1` has `E[ln W] = 0`!
    //    Exact rational Credal Kelly LP strictly selects `f = 1/2` (`W = (3/2, 3/4)`, certified `E[ln W] > 0`)!
    let fair_coin = DiscreteLaw::of(vec![qu(1, 2), qu(1, 2)]).expect("coin");
    let knots = vec![
        pos_q(1, 2),
        pos_q(3, 4),
        pos_q(1, 1),
        pos_q(3, 2),
        pos_q(2, 1),
    ];
    let kelly = solve_credal_kelly_log_growth_lp(
        &[fair_coin],
        &[vec![Q::one(), qr(-1, 2)]],
        &[Q::one()],
        &knots,
        5,
    )
    .expect("kelly");
    assert!(kelly.fractions[0] == qu(1, 2)); // Refutes linear-EV full-size f=1!
    assert!(kelly.certified_log_growth_lower_bound.is_positive());

    // F. Unified multi-pool allocation + joint `aggregate_funding` + counterfactual shadow prices + VoI:
    let pools = vec![
        PoolBalance {
            pool: pool_a.clone(),
            cash: q_from_u64(100),
            existing_encumbrance: Q::zero(),
        },
        PoolBalance {
            pool: pool_b.clone(),
            cash: q_from_u64(10),
            existing_encumbrance: Q::zero(),
        },
    ];
    let mut lock1 = BTreeMap::new();
    lock1.insert(pool_b.clone(), q_from_u64(20));
    let mut f1_map = BTreeMap::new();
    f1_map.insert(pool_b.clone(), q_from_u64(20));
    let cand1 = CandidateMove {
        id: "arb-pool-b".to_owned(),
        tier: ProposalTier::Tier1CertifiedSurplus,
        net_gain: q_from_u64(4),
        recovery_seconds: pos_q(10, 1),
        pool_lockup: lock1,
        funding: proposer::FundingWitness {
            per_pool_additional_reserve: f1_map,
            per_pool_post_encumbrance_floor: BTreeMap::new(),
        },
    };
    let mut lock2 = BTreeMap::new();
    lock2.insert(pool_a.clone(), q_from_u64(10));
    let cand2 = CandidateMove {
        id: "mm-pool-a".to_owned(),
        tier: ProposalTier::Tier2RiskBudgeted,
        net_gain: Q::one(),
        recovery_seconds: pos_q(10, 1),
        pool_lockup: lock2,
        funding: build_and_verify_funding_witness(
            &pools,
            &FundingSpec::CashSecured {
                pool: pool_a.clone(),
                qty: q_from_u64(10),
                limit_px: Q::one(),
                max_fee_per_ct: Q::zero(),
                max_flat_fee: Q::zero(),
            },
        )
        .expect("funded"),
    };
    let candidates = vec![cand1, cand2];
    let alloc = allocate_across_pools(&pools, &candidates).expect("alloc");
    assert!(alloc.fractions[0] == qu(1, 2) && alloc.fractions[1] == Q::one());
    assert!(alloc.total_gain_per_second == qu(3, 10));
    assert!(alloc.aggregate_funding.per_pool_additional_reserve[&pool_a] == q_from_u64(10));
    assert!(alloc.aggregate_funding.per_pool_additional_reserve[&pool_b] == q_from_u64(10));
    verify_funding_witness(&pools, &alloc.aggregate_funding).expect("agg funding verified");

    let cf_lam_b =
        counterfactual_pool_shadow_price(&pools, &candidates, &pool_b, &PosQ::one()).expect("cf");
    assert!(cf_lam_b == alloc.pool_shadow_prices_per_sec[&pool_b]);
    assert_eq!(rank_candidates_by_growth_rate(&candidates), vec![0, 1]);

    // Anti-Martingale transfer blocked at 0 migration, approved with verified migration:
    assert!(propose_treasury_transfer(
        &pools,
        &alloc.pool_shadow_prices_per_sec,
        TreasuryTransferRequest {
            id: "xfer-blocked".to_owned(),
            from_pool: pool_a.clone(),
            to_pool: pool_b.clone(),
            amount: pos_q(5, 1),
            transfer_fee: Q::zero(),
            transit_secs: q_from_u64(22),
            horizon_secs: pos_q(100, 1),
            verified_equity_migration: Q::zero(),
        },
    )
    .expect("check")
    .is_none());

    let xfer = propose_treasury_transfer(
        &pools,
        &alloc.pool_shadow_prices_per_sec,
        TreasuryTransferRequest {
            id: "xfer-ok".to_owned(),
            from_pool: pool_a.clone(),
            to_pool: pool_b,
            amount: pos_q(5, 1),
            transfer_fee: Q::zero(),
            transit_secs: q_from_u64(22),
            horizon_secs: pos_q(100, 1),
            verified_equity_migration: q_from_u64(5),
        },
    )
    .expect("check")
    .expect("transfer proposed");
    assert!(xfer.tier == ProposalTier::TreasuryTransfer && xfer.net_gain == q_from_u64(10));

    // Funded VoI DeskWork (`bison-1` minute-one read) + negative VoI cap control:
    let voi_move = propose_desk_work_voi(
        &pools,
        DeskWorkVoiRequest {
            id: "bison-read-1".to_owned(),
            cost_pool: pool_a.clone(),
            current_lower_bound: Q::zero(),
            current_upper_bound: Q::one(),
            expected_voi_gain: qu(20, 100),
            liquidity_decay_cost: qu(2, 100),
            max_cost: qu(25, 100_000),
            expected_latency_secs: pos_q(1, 2),
        },
    )
    .expect("voi")
    .expect("proposed");
    assert!(voi_move.tier == ProposalTier::FundedDeskWork && voi_move.net_gain.is_positive());

    assert!(propose_desk_work_voi(
        &pools,
        DeskWorkVoiRequest {
            id: "bison-bad-voi".to_owned(),
            cost_pool: pool_a,
            current_lower_bound: Q::zero(),
            current_upper_bound: qu(10, 100),
            expected_voi_gain: qu(20, 100),
            liquidity_decay_cost: Q::zero(),
            max_cost: qu(1, 1000),
            expected_latency_secs: pos_q(1, 2),
        },
    )
    .is_err());
}

// =================================================================================================
// Suite 7: clauses over claims to world sets, brackets and the value of a reading (constructed cases)
// =================================================================================================

#[test]
fn suite_7_semantic_clauses_to_world_sets_brackets_and_reading_voi() {
    // Every case here is constructed. No reading is taken from a record and no book from a tape:
    // the clauses are built by hand and the books are made up.
    //
    // 1. An 8-leg basket that is not exhaustive. The exhaustiveness and void figures are the
    //    recorded bison read of KXNEXTNATOSECGEN-99 (model/artifacts/bison_live_reads_20261207.json,
    //    reply 50d82d0b), rounded by hand to 1/10000: p_exh = 56/10000 (p_all_no = 9347/10000,
    //    unsettled = 597/10000), p_void = 19/10000 (unsettled = 330/10000). The eight books are
    //    identical and made up, with the read's ask sum of 0.96. Mutual exclusivity is tagged
    //    established here, which that read does not say (it gave 9465/10000).
    //    Both tiers must refuse to buy the 0.96 basket.
    let nat_books: Vec<InstrumentBook> = (0..8)
        .map(|_| {
            InstrumentBook::new(
                vec![BookLevel::new(qu(12, 100), Q::one(), Q::zero()).expect("ask")],
                vec![BookLevel::new(qu(8, 100), Q::one(), Q::zero()).expect("bid")],
            )
        })
        .collect();
    let all_idx: Vec<usize> = (0..8).collect();
    let nat_clauses = vec![
        SemanticClause {
            constraint: SemanticConstraint::AtMostOne(all_idx.clone()),
            authority: ConstraintAuthority::Established,
        },
        SemanticClause {
            constraint: SemanticConstraint::AtLeastOne(all_idx.clone()),
            authority: ConstraintAuthority::Probabilistic(Box::new(
                ThreeWayReading::of(
                    qu(56, 10_000),
                    qu(9_347, 10_000),
                    qu(597, 10_000),
                    qu(188, 1_000_000),
                    "bison:50d82d0b".to_owned(),
                )
                .expect("3-way"),
            )),
        },
        SemanticClause {
            constraint: SemanticConstraint::VoidOrDiscretionAdmitted {
                indices: all_idx,
                void_payoff: Q::zero(),
            },
            authority: ConstraintAuthority::Probabilistic(Box::new(
                ThreeWayReading::of(
                    qu(19, 10_000),
                    qu(9_651, 10_000),
                    qu(330, 10_000),
                    qu(188, 1_000_000),
                    "bison:50d82d0b:void".to_owned(),
                )
                .expect("3-way"),
            )),
        },
    ];
    let grid = PosMag::from_u64(10_000).expect("grid");
    let sem_cond = exact::certificate::CertConditioningWitness {
        conditioning_event_worlds: vec![0, 1, 2, 3],
        conditioning_mass_floor: Q::one(),
        model_training_cut: 100,
        issued_cut: 200,
        determination_cut: exact::opt::Opt::None,
    };
    let nat_val = evaluate_semantic_scope(
        &nat_books,
        &nat_clauses,
        qu(1, 10_000),
        grid.clone(),
        qu(5, 1),
        1024,
        sem_cond.clone(),
    )
    .expect("eval nat");
    assert!(nat_val.tier1_certified.primal.lower_bound == Q::zero());
    assert!(nat_val.tier2_candidate.is_none());

    // 2. A made-up 16-claim monotone ladder (no reading of a ladder is recorded anywhere):
    //    2^16 = 65,536 naive worlds are exactly 17, and the same clause compiles to a 15-clique
    //    FactorGraph whose min_sum_ve gives the same number.
    let ladder_idx: Vec<usize> = (0..16).collect();
    let ladder_clauses = vec![SemanticClause {
        constraint: SemanticConstraint::MonotoneLadder {
            ordered_claims: ladder_idx.clone(),
        },
        authority: ConstraintAuthority::Established,
    }];
    let compiled_ladder = compile_semantic_scope(16, &ladder_clauses, 64).expect("16-leg ladder");
    assert_eq!(compiled_ladder.certified_worlds.len(), 17);
    let fg_ladder = compile_semantic_factor_graph(16, &ladder_clauses).expect("fg ladder");
    assert_eq!(fg_ladder.cliques.len(), 15);

    // Monotone pricing: bids that sum past 1 are no arbitrage on a ladder.
    let mut normal_ladder_books = Vec::with_capacity(16);
    for k in 0..16u64 {
        let mid = qu(70 - k * 4, 100);
        normal_ladder_books.push(InstrumentBook::new(
            vec![BookLevel::new(mid.add(&qu(2, 100)), Q::one(), Q::zero()).expect("ask")],
            vec![BookLevel::new(mid.sub(&qu(2, 100)), Q::one(), Q::zero()).expect("bid")],
        ));
    }
    let normal_val = evaluate_semantic_scope(
        &normal_ladder_books,
        &ladder_clauses,
        Q::zero(),
        grid.clone(),
        qu(10, 1),
        64,
        sem_cond.clone(),
    )
    .expect("eval normal ladder");
    assert!(normal_val.tier1_certified.primal.lower_bound == Q::zero());

    // Genuine ladder inversion on legs 5 (easier) & 6 (harder): ask(5)=0.42 < bid(6)=0.51!
    let mut inverted_books = normal_ladder_books;
    inverted_books[5] = InstrumentBook::new(
        vec![BookLevel::new(qu(42, 100), Q::one(), Q::zero()).expect("ask5")],
        vec![BookLevel::new(qu(40, 100), Q::one(), Q::zero()).expect("bid5")],
    );
    inverted_books[6] = InstrumentBook::new(
        vec![BookLevel::new(qu(53, 100), Q::one(), Q::zero()).expect("ask6")],
        vec![BookLevel::new(qu(51, 100), Q::one(), Q::zero()).expect("bid6")],
    );
    let inv_val = evaluate_semantic_scope(
        &inverted_books,
        &ladder_clauses,
        Q::zero(),
        grid.clone(),
        qu(10, 1),
        64,
        sem_cond.clone(),
    )
    .expect("eval inverted ladder");
    assert!(inv_val.tier1_certified.primal.lower_bound == qu(9, 100));
    let clq_costs = linear_payoff_clique_costs(&fg_ladder, &inv_val.tier1_certified.primal.weights)
        .expect("clique costs");
    let (_, ve_min) = min_sum_ve(&fg_ladder, &clq_costs)
        .expect("min_sum_ve ok")
        .expect("inhabited");
    assert!(ve_min.sub(&inv_val.tier1_certified.primal.execution_cost) == qu(9, 100));

    // 3. Cross-venue probabilistic equivalence (`law_never_shrinks_admitted` + Tier-2 Credal KR):
    //    Two contracts quoted 0.40 ask vs 0.55 bid (15c dislocation), bison reads equivalence at
    //    (995/1000 holds, 2/1000 violated, 3/1000 unsettled).
    //    - Tier-1 MUST stay 0 (probabilistic reading NEVER shrinks Gamma_cert!).
    //    - Tier-2 emits a verified credal KR certificate strictly accounting for 5/1000 adversarial
    //      violation mass + KL radius.
    let xv_books = vec![
        InstrumentBook::new(
            vec![BookLevel::new(qu(40, 100), Q::one(), Q::zero()).expect("a0")],
            vec![BookLevel::new(qu(38, 100), Q::one(), Q::zero()).expect("b0")],
        ),
        InstrumentBook::new(
            vec![BookLevel::new(qu(57, 100), Q::one(), Q::zero()).expect("a1")],
            vec![BookLevel::new(qu(55, 100), Q::one(), Q::zero()).expect("b1")],
        ),
    ];
    let xv_clauses = vec![SemanticClause {
        constraint: SemanticConstraint::Equivalent { left: 0, right: 1 },
        authority: ConstraintAuthority::Probabilistic(Box::new(
            ThreeWayReading::of(
                qu(995, 1000),
                qu(2, 1000),
                qu(3, 1000),
                qu(2, 10_000),
                "bison:xv-equiv".to_owned(),
            )
            .expect("3-way"),
        )),
    }];
    let xv_val = evaluate_semantic_scope(
        &xv_books,
        &xv_clauses,
        qu(1, 2000), // outward Pinsker d <= ~0.016
        grid.clone(),
        qu(2, 1), // max risk budget covers worst-case 0.85 mismatch downside
        32,
        sem_cond.clone(),
    )
    .expect("eval xv");
    assert!(xv_val.tier1_certified.primal.lower_bound == Q::zero());
    assert!(xv_val.hypothesized_upper_bound == qu(15, 100));
    let (_, t2_cert) = xv_val
        .tier2_candidate
        .as_ref()
        .expect("verified Tier-2 credal candidate");
    assert!(t2_cert.transported_pay_floor.is_positive());

    // Negative control A: risk budget too tight (< worst-case mismatch downside) rejects Tier-2!
    let xv_tight = evaluate_semantic_scope(
        &xv_books,
        &xv_clauses,
        qu(1, 2000),
        grid.clone(),
        qu(50, 100), // below 0.85 downside
        32,
        sem_cond.clone(),
    )
    .expect("eval tight");
    assert!(xv_tight.tier2_candidate.is_none());

    // Negative control B: wide `not_settled_by_text` (20%) routed adversarially kills Tier-2 EV!
    let xv_ambiguous = vec![SemanticClause {
        constraint: SemanticConstraint::Equivalent { left: 0, right: 1 },
        authority: ConstraintAuthority::Probabilistic(Box::new(
            ThreeWayReading::of(
                qu(79, 100),
                qu(1, 100),
                qu(20, 100),
                qu(2, 10_000),
                "bison:xv-ambig".to_owned(),
            )
            .expect("3-way"),
        )),
    }];
    let xv_amb_val = evaluate_semantic_scope(
        &xv_books,
        &xv_ambiguous,
        qu(1, 2000),
        grid.clone(),
        qu(2, 1),
        32,
        sem_cond.clone(),
    )
    .expect("eval ambig");
    assert!(xv_amb_val.tier2_candidate.is_none());

    // 4. Monotone void/discretion widening destroys phantom partition arbitrage:
    let part_books = vec![
        InstrumentBook::new(
            vec![BookLevel::new(qu(45, 100), Q::one(), Q::zero()).expect("a")],
            vec![],
        ),
        InstrumentBook::new(
            vec![BookLevel::new(qu(45, 100), Q::one(), Q::zero()).expect("a")],
            vec![],
        ),
    ];
    let strict_clauses = vec![SemanticClause {
        constraint: SemanticConstraint::ExactSum {
            indices: vec![0, 1],
            target: 1,
        },
        authority: ConstraintAuthority::Established,
    }];
    let strict_val = evaluate_semantic_scope(
        &part_books,
        &strict_clauses,
        Q::zero(),
        grid.clone(),
        qu(2, 1),
        32,
        sem_cond.clone(),
    )
    .expect("strict");
    assert!(strict_val.tier1_certified.primal.lower_bound == qu(10, 100));

    let mut void_clauses = strict_clauses;
    void_clauses.push(SemanticClause {
        constraint: SemanticConstraint::VoidOrDiscretionAdmitted {
            indices: vec![0, 1],
            void_payoff: Q::zero(),
        },
        authority: ConstraintAuthority::Probabilistic(Box::new(
            ThreeWayReading::of(
                qu(1, 100),
                qu(99, 100),
                Q::zero(),
                Q::zero(),
                "bison:void".to_owned(),
            )
            .expect("3-way"),
        )),
    });
    let void_val = evaluate_semantic_scope(
        &part_books,
        &void_clauses,
        Q::zero(),
        grid,
        qu(2, 1),
        32,
        sem_cond,
    )
    .expect("void");
    assert!(void_val.tier1_certified.primal.lower_bound == Q::zero());

    // 5. Fail-closed enumeration guard: unconstrained 20-claim scope NEVER truncates Gamma!
    assert!(enumerate_admissible_worlds(20, &[], 64).is_err());

    // 6. Funded pre-read VoI filter (`propose_semantic_reading_voi`):
    let api_pool = PoolKey::of(b"desk", b"api");
    let pools = vec![PoolBalance {
        pool: api_pool.clone(),
        cash: qu(50, 1),
        existing_encumbrance: Q::zero(),
    }];
    // Dead scope (ask_sum = 1.05): pruned at $0 API cost!
    let dead_books = vec![
        InstrumentBook::new(
            vec![BookLevel::new(qu(55, 100), Q::one(), Q::zero()).expect("a")],
            vec![],
        ),
        InstrumentBook::new(
            vec![BookLevel::new(qu(50, 100), Q::one(), Q::zero()).expect("a")],
            vec![],
        ),
    ];
    let dead_voi = propose_semantic_reading_voi(
        &pools,
        &dead_books,
        SemanticReadingVoiRequest {
            id: "dead-read".to_owned(),
            cost_pool: api_pool.clone(),
            current_clauses: vec![],
            candidate_constraints: vec![SemanticConstraint::ExactSum {
                indices: vec![0, 1],
                target: 1,
            }],
            prior_hold_prob: qu(1, 2),
            reading_cost: qu(25, 100_000),
            liquidity_decay_cost: Q::zero(),
            expected_latency_secs: pos_q(1, 2),
            max_worlds: 64,
        },
    )
    .expect("dead voi");
    assert!(dead_voi.is_none());

    // Live dislocation candidate (ask_sum = 0.90, prior 1/5 => expected VoI = 2c >> 0.025c cost):
    let live_voi = propose_semantic_reading_voi(
        &pools,
        &part_books,
        SemanticReadingVoiRequest {
            id: "live-read".to_owned(),
            cost_pool: api_pool,
            current_clauses: vec![],
            candidate_constraints: vec![SemanticConstraint::ExactSum {
                indices: vec![0, 1],
                target: 1,
            }],
            prior_hold_prob: qu(1, 5),
            reading_cost: qu(25, 100_000),
            liquidity_decay_cost: qu(1, 1000),
            expected_latency_secs: pos_q(1, 2),
            max_worlds: 64,
        },
    )
    .expect("live voi")
    .expect("funded reading ticket");
    assert!(live_voi.tier == ProposalTier::FundedDeskWork && live_voi.net_gain.is_positive());
}
