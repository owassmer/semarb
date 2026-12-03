"""Wave 3A verification suite:
1. Dated calendar-arbitrage funding (02-mathematics.md §5.2 deterministic & stochastic reinvestment)
   + Perp / Atomic OPRA COB multi-asset instruments + PM_INTL_SIGNAL non-executable enforcement.
2. Finite Fact-Collapse Dynamic Filtration Arbitrage (certifying dynamic arbitrage where every
   individual static time slice is arbitrage-free, exact Martingale dual zero gap).
3. 3-Venue 7-Way Order-Symmetric Discovery Bridge (catching 5–12% residual wording traps &
   venue dispute asymmetries missed by raw KNEE bars, plus PM_INTL read-only signal gating).
4. Combinatorial Semantic Market Maker (passive cross-contract shadow-quote assembly of
   zero-taker-fee synthetic arbitrage + simultaneous-fill equity-floor invariant + E-SR pullback).
5. Sequential Multi-Leg Execution Controller (fragility ordering, partial-fill scaling, and
   optimal emergency unwind vs slipped hedge).
6. Multi-Horizon Capital-Velocity & Early-Unwind Allocator (reproducing W-wave recycling gain
   and exact dual shadow price of cash).
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from semarb.bridge import (
    SEVEN_KEYS,
    audit_seven_way_pair,
    read_order_symmetric,
)
from semarb.core.clash_duality import ClashMarket, Instrument, OrderBookLadder, PriceLevel
from semarb.core.epistemic import PayoffInterval
from semarb.core.factor_graph import SemanticFactorGraph
from semarb.dynamic import (
    CapitalVelocityAllocator,
    CollateralMode,
    CombinatorialMarketMaker,
    DatedClashMarket,
    DatedInstrument,
    ExistingPosition,
    FactCollapseFiltration,
    FiltrationNode,
    OpportunityProposal,
    SequentialLegger,
    VenueKind,
    solve_dated_clash,
    solve_dynamic_filtration,
    verify_dated_certificate,
    verify_dynamic_certificate,
)


def _book(ask: Fraction, bid: Fraction, qty: Fraction = Fraction(10)) -> OrderBookLadder:
    return OrderBookLadder(asks=(PriceLevel(ask, qty),), bids=(PriceLevel(bid, qty),))


def test_dated_calendar_arbitrage_reproduces_stage11_exact_funding() -> None:
    """Reproduce scenario-ledger 02-mathematics.md §5.2 deterministic AND stochastic reinvestment!

    E1 => E2 settle at T1=1 < T2=2 under 100% zero-yield collateral:
      - Worlds: (0, 0), (0, 1), (1, 1) (E1=1, E2=0 excluded by implication!).
      - Case 1 (Deterministic R = 1.033436, b1 = 0.375, a2 = 0.34, d02 = 0.953173):
        Equal-unit (n=1, y=1) loses -$0.0118, while exact funded ratio n = 1/R, y = 1
        earns exact +$0.008395 per unit of late YES!
      - Case 2 (Stochastic reinvestment (0,0)->1.04, (0,1)->1.001, (1,1)->1.05;
        c_NO1 = 0.44 => b1 = 0.56, c_YES2 = 0.505 => a2 = 0.505, d02 = 0.94):
        Flooring over E2=0 ONLY gives n = 25/26, y = 1 earning exact +$0.011923/unit!
    """
    graph = SemanticFactorGraph((2, 2), ((0, 1),), (((0, 0), (0, 1), (1, 1)),))
    pay_e1 = tuple(PayoffInterval(r[0], r[0]) for r in graph.tables[0])
    pay_e2 = tuple(PayoffInterval(r[1], r[1]) for r in graph.tables[0])

    # Case 1: Deterministic R = 1.033436
    R_det = Fraction(1033436, 1_000_000)
    d02_1 = Fraction(953173, 1_000_000)
    b1 = Fraction(375, 1000)
    a2 = Fraction(340, 1000)
    inst1 = Instrument("kalshi_mar", 0, pay_e1, _book(Fraction(40, 100), b1, Fraction(10)))
    inst2 = Instrument("kalshi_jun", 0, pay_e2, _book(a2, Fraction(30, 100), Fraction(1)))
    mkt1 = DatedClashMarket(
        graph=graph,
        dated_instruments=(
            DatedInstrument(inst1, VenueKind.KALSHI, settlement_time=1,
                            collateral_mode=CollateralMode.FULLY_COLLATERALIZED_BINARY),
            DatedInstrument(inst2, VenueKind.KALSHI, settlement_time=2,
                            collateral_mode=CollateralMode.FULLY_COLLATERALIZED_BINARY),
        ),
        horizon=2,
        discount_0H=d02_1,
        default_reinvestment={1: R_det},
    )
    cert1 = solve_dated_clash(mkt1)
    verify_dated_certificate(mkt1, cert1)
    assert cert1.duality_gap == 0
    expected_npv_1 = d02_1 - ((Fraction(1) - b1) / R_det + a2)
    assert cert1.funded_npv == expected_npv_1
    assert float(cert1.funded_npv) == pytest.approx(0.008395, abs=1e-5)
    # Optimal early NO quantity is exactly 1 / R_det (sell 1/R_det YES on inst1, buy 1 YES on inst2)!
    assert cert1.net_positions[0] == -Fraction(1) / R_det
    assert cert1.net_positions[1] == Fraction(1)

    # Case 2: Stochastic reinvestment (0,0)->1.04, (0,1)->1.001, (1,1)->1.05
    d02_2 = Fraction(94, 100)
    inst1_s = Instrument("kalshi_mar_s", 0, pay_e1, _book(Fraction(60, 100), Fraction(56, 100), Fraction(10)))
    inst2_s = Instrument("kalshi_jun_s", 0, pay_e2, _book(Fraction(505, 1000), Fraction(48, 100), Fraction(1)))
    mkt2 = DatedClashMarket(
        graph=graph,
        dated_instruments=(
            DatedInstrument(inst1_s, VenueKind.KALSHI, settlement_time=1,
                            collateral_mode=CollateralMode.FULLY_COLLATERALIZED_BINARY),
            DatedInstrument(inst2_s, VenueKind.KALSHI, settlement_time=2,
                            collateral_mode=CollateralMode.FULLY_COLLATERALIZED_BINARY),
        ),
        horizon=2,
        discount_0H=d02_2,
        state_reinvestment={
            (1, (0, 0)): Fraction(104, 100),
            (1, (0, 1)): Fraction(1001, 1000),
            (1, (1, 1)): Fraction(105, 100),
        },
    )
    cert2 = solve_dated_clash(mkt2)
    verify_dated_certificate(mkt2, cert2)
    assert cert2.duality_gap == 0
    expected_npv_2 = d02_2 - (Fraction(44, 100) / Fraction(104, 100) + Fraction(505, 1000))
    assert cert2.funded_npv == expected_npv_2
    assert float(cert2.funded_npv) == pytest.approx(0.01192307, abs=1e-6)
    assert cert2.net_positions[0] == -Fraction(25, 26)
    assert cert2.net_positions[1] == Fraction(1)


def test_multi_asset_perp_opra_cob_and_pm_intl_non_executable_enforcement() -> None:
    """Verify signed Perp + funding + atomic OPRA COB + strict 0-fill enforcement on PM_INTL_SIGNAL."""
    # World 0: quiet (stock +0%, event=0); World 1: shock (stock -10%, event=1)
    graph = SemanticFactorGraph((2,), ((0,),), (((0,), (1,)),))
    # Perp pays -10 in shock, +5 in quiet, with funding +1/period over 1 period (so net +4 / -11)
    perp = DatedInstrument(
        Instrument("BTC_PERP", 0, (PayoffInterval(5, 5), PayoffInterval(-10, -10)),
                   _book(Fraction(-1, 1), Fraction(-2, 1), Fraction(5))),
        venue=VenueKind.PERP,
        settlement_time=1,
        collateral_mode=CollateralMode.MARGINED_SIGNED,
        funding_per_period=Fraction(1),
    )
    # Atomic OPRA COB put spread pays 0 in quiet, +15 in shock, ask = 5
    cob = DatedInstrument(
        Instrument("SPY_PUT_SPREAD_COB", 0, (PayoffInterval(0, 0), PayoffInterval(15, 15)),
                   _book(Fraction(5, 1), Fraction(4, 1), Fraction(5))),
        venue=VenueKind.OPRA_COB,
        settlement_time=1,
        collateral_mode=CollateralMode.ATOMIC_COB,
    )
    # Non-executable PM_INTL_SIGNAL offering a tempting fake free lunch at ask=0.05 (MUST get 0 fills!)
    pm_intl = DatedInstrument(
        Instrument("PM_INTL_SHOCK", 0, (PayoffInterval(1, 1), PayoffInterval(1, 1)),
                   _book(Fraction(5, 100), Fraction(4, 100), Fraction(100))),
        venue=VenueKind.PM_INTL_SIGNAL,
        settlement_time=1,
        collateral_mode=CollateralMode.FULLY_COLLATERALIZED_BINARY,
        executable=False,
    )
    mkt = DatedClashMarket(graph, (perp, cob, pm_intl), horizon=1)
    cert = solve_dated_clash(mkt)
    verify_dated_certificate(mkt, cert)
    assert cert.duality_gap == 0
    # 1 long Perp (cost -1, net pay +4 / -11) + 1 long COB (cost +5, pay 0 / +15) -> total cost +4, pay +4 / +4 -> 0 arb;
    # wait: buying 5 Perp @ -1 (receive +5) + 5 COB @ +5 (pay 25) -> cost +20, pay +20/+20 => 0!
    # Check PM_INTL_SIGNAL strictly has ZERO fills even though ask=0.05 pays 1.00!
    assert cert.net_positions[2] == 0
    assert all(f == 0 for f in cert.fills[2][0]) and all(f == 0 for f in cert.fills[2][1])

    # Confirm PM_INTL_SIGNAL raises if someone tries to mark it executable=True!
    with pytest.raises(ValueError, match="non-executable"):
        DatedInstrument(pm_intl.instrument, VenueKind.PM_INTL_SIGNAL, 1, executable=True)


def test_dynamic_filtration_arbitrage_beats_static_zero_arb() -> None:
    """Staggered catalyst chain: EVERY individual static node is arbitrage-free, yet an
    F-adapted dynamic strategy certifies strictly positive riskless profit with 0 duality gap!
    """
    # 4 worlds (c, f) in {0, 1}^2: c = CPI hot at t=1, f = FOMC hike at t=2.
    # Instrument 0: FOMC hike binary (pays f).
    # Instrument 1: CPI hot binary (pays c).
    worlds = ((0, 0), (0, 1), (1, 0), (1, 1))
    payoffs = {
        (0, 0): (PayoffInterval(0, 0), PayoffInterval(0, 0)),
        (0, 1): (PayoffInterval(1, 1), PayoffInterval(0, 0)),
        (1, 0): (PayoffInterval(0, 0), PayoffInterval(1, 1)),
        (1, 1): (PayoffInterval(1, 1), PayoffInterval(1, 1)),
    }
    # At t=0 (root): FOMC trades at [0.49, 0.51], CPI trades at [0.49, 0.51] -> statically arb-free!
    root = FiltrationNode(
        node_id="t0_root",
        time_step=0,
        worlds=worlds,
        books=(
            _book(Fraction(51, 100), Fraction(49, 100), Fraction(10)),
            _book(Fraction(51, 100), Fraction(49, 100), Fraction(10)),
        ),
        executable_mask=(True, True),
    )
    # At t=1, CPI resolves!
    # In BOTH post-CPI branches, the conditional FOMC book stands HIGHER than t=0's ask (0.51):
    #   - If CPI=0: FOMC bid = 0.58 (ask 0.62) — statically consistent with [0, 1]!
    #   - If CPI=1: FOMC bid = 0.64 (ask 0.68) — statically consistent with [0, 1]!
    # Every single node (t0_root, t1_cpi0, t1_cpi1) is individually arbitrage-free,
    # YET buying FOMC at t=0 for 0.51 and selling it at t=1 in whichever branch occurs (0.58 or 0.64)
    # locks in a guaranteed dynamic Dutch book of at least +0.07/unit (+0.70 on 10 units)!!
    t1_c0 = FiltrationNode(
        node_id="t1_cpi0",
        time_step=1,
        worlds=((0, 0), (0, 1)),
        books=(
            _book(Fraction(62, 100), Fraction(58, 100), Fraction(10)),
            _book(Fraction(1, 100), Fraction(0, 1), Fraction(0)),
        ),
        executable_mask=(True, False),
        parent_id="t0_root",
    )
    t1_c1 = FiltrationNode(
        node_id="t1_cpi1",
        time_step=1,
        worlds=((1, 0), (1, 1)),
        books=(
            _book(Fraction(68, 100), Fraction(64, 100), Fraction(10)),
            _book(Fraction(1, 1), Fraction(99, 100), Fraction(0)),
        ),
        executable_mask=(True, False),
        parent_id="t0_root",
    )
    filt = FactCollapseFiltration(
        worlds=worlds,
        instrument_ids=("FOMC_HIKE", "CPI_HOT"),
        payoffs=payoffs,
        nodes=(root, t1_c0, t1_c1),
    )
    # Confirm static t=0 alone has 0 arbitrage!
    static_only = FactCollapseFiltration(worlds=worlds, instrument_ids=("FOMC_HIKE", "CPI_HOT"), payoffs=payoffs, nodes=(root,))
    cert_static = solve_dynamic_filtration(static_only)
    assert cert_static.dynamic_surplus == 0

    # Dynamic filtration not only locks in the naive +0.70 (10 * (0.58 - 0.51)), it ALSO
    # synthesizes a cross-instrument equalizer by selling 3/5 units of CPI_HOT @ 0.49 at t=0
    # to equalize the CPI=0 (+0.70) and CPI=1 (+1.30) branches to exact +497/500 = +0.994 (+42% lift!)
    # with exact zero Martingale duality gap!
    cert_dyn = solve_dynamic_filtration(filt)
    verify_dynamic_certificate(filt, cert_dyn)
    assert cert_dyn.duality_gap == 0
    assert cert_dyn.dynamic_surplus == Fraction(497, 500)
    assert cert_dyn.dynamic_surplus > Fraction(7, 10)
    trades = dict(cert_dyn.node_trades)
    assert trades["t0_root"] == (Fraction(10), Fraction(-3, 5))
    assert trades["t1_cpi0"][0] == Fraction(-10)
    assert trades["t1_cpi1"][0] == Fraction(-10)


def test_seven_way_bridge_catches_knee_tail_traps_dispute_asymmetry_and_pm_intl_gate() -> None:
    """Verify 7-way order-symmetric pooling + Wave 2C guard catches traps raw KNEE misses."""
    # Case 1: Raw KNEE commits 'equivalent' (pooled=0.90 >= 0.88), BUT 9% mass sits on 'b_implies_a'!
    # If A trades cheap (ask 0.44) and B trades rich (bid 0.58), buying A & selling B looks like +1.40
    # under 'equivalent', YET under 'b_implies_a' world (1, 0) pays A=1, B=0 (+1.40 fine!), whereas
    # if B is cheap (ask 0.44) and A is rich (bid 0.58), buying B & selling A loses -8.60 under 'a_implies_b'!
    ab_trap = {k: 0.002 for k in SEVEN_KEYS}
    ab_trap["equivalent"] = 0.89
    ab_trap["a_implies_b"] = 0.098
    ba_trap = {k: 0.002 for k in SEVEN_KEYS}
    ba_trap["equivalent"] = 0.89
    ba_trap["b_implies_a"] = 0.098  # in ba order, b_implies_a maps to a_implies_b after orient!

    reading = read_order_symmetric(ab_trap, ba_trap)
    assert reading.knee_relation == "equivalent"  # Raw classify.py KNEE commits equivalent!

    # Buy A @ 0.44, sell B @ 0.58 -> safe under 'a_implies_b' (A=1 => B=1)?? NO:
    # Under 'a_implies_b', (0, 1) is admissible (A=0, B=1 -> buying A pays 0, selling B pays -1 -> HUGE LOSS!).
    res_trap = audit_seven_way_pair(
        "pair_tail_trap",
        ab_trap,
        ba_trap,
        market_id_a="KALSHI_A",
        market_id_b="PMUS_B",
        venue_a=VenueKind.KALSHI,
        venue_b=VenueKind.PMUS,
        book_a=_book(Fraction(44, 100), Fraction(40, 100), Fraction(10)),
        book_b=_book(Fraction(62, 100), Fraction(58, 100), Fraction(10)),
        stress_dispute_asymmetry=False,
    )
    assert res_trap.primary_certificate.funded_npv == Fraction(14, 10)  # Raw KNEE claims +1.40!
    assert res_trap.decision == "inquire"                              # Wave 3A catches the 9.8% trap!
    assert res_trap.phantom_loss_exposed == Fraction(86, 10)
    assert res_trap.ticket is not None and res_trap.ticket.reason == "phantom_profit_trap"

    # Case 2: Clean 99.5% equivalence across same venue (no dispute asymmetry) -> certified_arb!
    ab_clean = {k: 0.0005 for k in SEVEN_KEYS}
    ab_clean["equivalent"] = 0.997
    res_clean = audit_seven_way_pair(
        "pair_clean_kalshi",
        ab_clean,
        ab_clean,
        market_id_a="KALSHI_1",
        market_id_b="KALSHI_2",
        venue_a=VenueKind.KALSHI,
        venue_b=VenueKind.KALSHI,
        book_a=_book(Fraction(44, 100), Fraction(40, 100), Fraction(10)),
        book_b=_book(Fraction(62, 100), Fraction(58, 100), Fraction(10)),
    )
    assert res_clean.decision == "certified_arb"
    assert res_clean.primary_certificate.funded_npv == Fraction(14, 10)
    assert res_clean.ticket is None

    # Case 3: Cross-venue Kalshi vs PM_INTL_SIGNAL -> strictly signal_only, 0 fills on PM Intl!
    res_sig = audit_seven_way_pair(
        "pair_pm_intl_signal",
        ab_clean,
        ab_clean,
        market_id_a="KALSHI_1",
        market_id_b="PM_INTL_1",
        venue_a=VenueKind.KALSHI,
        venue_b=VenueKind.PM_INTL_SIGNAL,
        book_a=_book(Fraction(44, 100), Fraction(40, 100), Fraction(10)),
        book_b=_book(Fraction(62, 100), Fraction(58, 100), Fraction(10)),
    )
    assert res_sig.decision == "signal_only"
    assert res_sig.primary_certificate.net_positions == (Fraction(0), Fraction(0))
    assert res_sig.signal_only_discrepancy == Fraction(14, 10)


def test_combinatorial_mm_passive_arb_assembly_and_sequential_legger_and_allocator() -> None:
    """Verify:
    1. CombinatorialMarketMaker passively skews correlated Leg B after Leg A fills to lock
       in a zero-taker-fee synthetic arbitrage while preserving equity_floor & E-SR pullback.
    2. SequentialLegger orders thinnest leg first, scales to partial fills, and executes
       emergency unwind when downstream leg slips catastrophically.
    3. CapitalVelocityAllocator unwinds a 180-day position early to redeploy into a 10-day
       catalyst, lifting total net wealth and returning exact positive shadow price of cash.
    """
    # 1. Combinatorial MM on 2 equivalent venues (Kalshi & PMUS)
    g = SemanticFactorGraph((2,), ((0,),), (((0,), (1,)),))
    pay = (PayoffInterval(0, 0), PayoffInterval(1, 1))
    mkt = ClashMarket(
        g,
        (
            Instrument("KALSHI_A", 0, pay, _book(Fraction(52, 100), Fraction(48, 100), Fraction(20))),
            Instrument("PMUS_B", 0, pay, _book(Fraction(52, 100), Fraction(48, 100), Fraction(5))),
        ),
    )
    mm = CombinatorialMarketMaker(mkt, initial_cash=Fraction(10), risk_budget=Fraction(4), target_half_spread=Fraction(2, 100))
    refs = (Fraction(50, 100), Fraction(50, 100))
    q0 = mm.compute_shadow_quotes(reference_prices=refs, quote_size=Fraction(2))
    assert q0[0].bid_price == Fraction(48, 100) and q0[0].ask_price == Fraction(52, 100)

    # Passively get filled Long 2 on KALSHI_A @ 0.48!
    eq_after_a = mm.record_fill(0, Fraction(2), Fraction(48, 100))
    assert eq_after_a >= mm.equity_floor

    # Now compute combinatorial shadow quotes: selling PMUS_B completely hedges KALSHI_A,
    # so shadow_ask_value on PMUS_B drops to 0.00 (selling 2 PMUS_B changes W from 0 to 0!),
    # skewing PMUS_B's ask down aggressively to lock in a passive synthetic arb!
    q1 = mm.compute_shadow_quotes(reference_prices=refs, quote_size=Fraction(2))
    assert q1[1].shadow_ask_value == Fraction(0)
    assert q1[1].ask_price is not None and q1[1].ask_price <= Fraction(50, 100)

    # Under E-SR toxicity alarm: risk-increasing bid on KALSHI_A is pulled, while risk-reducing
    # hedge ask on PMUS_B stays active!
    q_alarm = mm.compute_shadow_quotes(reference_prices=refs, quote_size=Fraction(2), esr_alarm=True)
    assert q_alarm[0].bid_price is None
    assert q_alarm[1].ask_price is not None

    # Fill the passive hedge Short 2 on PMUS_B @ 0.51 -> locks in +0.06 zero-taker-fee profit!
    eq_final = mm.record_fill(1, Fraction(-2), Fraction(51, 100))
    assert eq_final == Fraction(10) + Fraction(6, 100)

    # 2. SequentialLegger: PMUS_B has depth 5 (thinner) vs KALSHI_A depth 20 -> must plan leg 1 FIRST!
    arb_mkt = ClashMarket(
        g,
        (
            Instrument("KALSHI_A", 0, pay, _book(Fraction(45, 100), Fraction(42, 100), Fraction(20))),
            Instrument("PMUS_B", 0, pay, _book(Fraction(60, 100), Fraction(57, 100), Fraction(5))),
        ),
    )
    plan = SequentialLegger.plan_legging(arb_mkt, (Fraction(5), Fraction(-5)), fill_probabilities=(0.95, 0.70))
    assert plan.leg_order == (1, 0)  # Thinner / lower fill-prob PMUS_B executed FIRST!

    # Partial fill 60% on leg 1 -> leg 0 scales cleanly to 60% (3 units) preserving exact arb!
    res_part = SequentialLegger.execute_sequential(arb_mkt, plan, fill_ratios=(Fraction(1), Fraction(3, 5)))
    assert res_part.realized_portfolio == (Fraction(3), Fraction(-3))
    assert res_part.realized_worst_surplus == Fraction(36, 100)  # 3 * (0.57 - 0.45) = +0.36!

    # Catastrophic downstream miss on leg 0 (fill_ratio=0): emergency unwind on leg 1 beats holding unhedged!
    res_unwind = SequentialLegger.execute_sequential(
        arb_mkt, plan, fill_ratios=(Fraction(0), Fraction(1)),
        hedge_books_after_leg1=(
            _book(Fraction(95, 100), Fraction(90, 100), Fraction(20)),
            _book(Fraction(59, 100), Fraction(56, 100), Fraction(5)),
        ),
    )
    assert res_unwind.contingency_action == "emergency_unwind"
    assert res_unwind.realized_portfolio == (Fraction(0), Fraction(0))
    assert res_unwind.realized_worst_surplus == Fraction(-10, 100)  # Small -0.10 unwind loss vs -2.15 unhedged!

    # 3. CapitalVelocityAllocator: 180-day locked trade (+200 expiry, +160 unwind now) + 10-day catalyst (+350)
    dec = CapitalVelocityAllocator.optimize(
        free_cash=Fraction(0),
        existing_positions=(
            ExistingPosition("long_dated_180d", locked_capital=10_000, hold_to_expiry_surplus=200,
                             early_unwind_pnl=160, remaining_days=180),
        ),
        opportunities=(
            OpportunityProposal("catalyst_10d", capital_required=10_000, certified_surplus=350,
                                expected_net_value=350, duration_days=10),
        ),
    )
    assert dict(dec.unwind_fractions)["long_dated_180d"] > Fraction(9, 10)
    assert dict(dec.deploy_fractions)["catalyst_10d"] == Fraction(1)
    assert dec.net_wealth_gain > dec.hold_only_baseline_wealth
    assert dec.net_wealth_gain >= Fraction(510)  # Unwinds ~98.4% releasing $10,000 + earns $350!
    assert dec.shadow_price_of_cash > 0
