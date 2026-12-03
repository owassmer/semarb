"""Sprint 1 Verification Suite: Execution Truth Kernel, Live SettlementSpec Compiler Bridge,
Deterministic TWAP Flip Bounds, Venue Collateral Shadow Pricing, and 5-Action Inventory Pricer.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

from semarb.compiler.ir import AtomPred
from semarb.compiler.live_bridge import (
    FixingKey,
    ObservationRule,
    SettlementSpec,
    compile_and_certify_portfolio,
    compile_kalshi_contract_spec,
    compile_pmus_contract_spec,
    compute_twap_flip_bounds,
    compute_venue_collateral_shadow_price,
)
from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.dynamic.next_action_pricer import (
    ActionKind,
    HedgeLegCandidate,
    OwnedLot,
    evaluate_next_action,
)
from semarb.live.execution_state import (
    ExecutionTruthLedger,
    OrderLifecycleState,
    UncertainOrderExposure,
    compute_dual_outcome_risk,
    parse_exchange_order_state,
)
from semarb.live.fast_sniper import _parse_filled_qty_strict
from semarb.live.feeds import LiveBookSnapshot, pmus_fee_adjusted_ladder


def _book(
    venue: VenueKind,
    market_id: str,
    *,
    bid: Fraction,
    ask: Fraction,
    qty: Fraction = Fraction(20),
    fee_coeff: Fraction = Fraction(0),
) -> LiveBookSnapshot:
    raw = OrderBookLadder(asks=(PriceLevel(ask, qty),), bids=(PriceLevel(bid, qty),))
    fee_l = pmus_fee_adjusted_ladder(raw, fee_coeff) if fee_coeff > 0 else raw
    return LiveBookSnapshot(
        venue=venue,
        market_id=market_id,
        event_id=market_id,
        title=market_id,
        raw_ladder=raw,
        fee_adjusted_ladder=fee_l,
        venue_ts_ms=1_700_000_000_000,
        recv_ts_ms=1_700_000_000_000,
        mono_ns=1,
        executable=True,
    )


def test_execution_truth_exact_enum_no_partially_filled_bug_and_dual_outcome_risk(tmp_path: Path) -> None:
    # 1. Exact Codex replay: PMUS ORDER_STATE_PARTIALLY_FILLED with 8 filled and 4 outstanding MUST NOT be terminal!
    pmus_partial = {
        "order": {
            "id": "E3PARTIAL8",
            "quantity": 12,
            "cumQuantity": 8,
            "leavesQuantity": 4,
            "state": "ORDER_STATE_PARTIALLY_FILLED",
            "avgPx": {"value": "0.5200", "currency": "USD"},
            "commissionNotionalTotalCollected": {"value": "0.0800", "currency": "USD"},
        }
    }
    rep_p = parse_exchange_order_state(VenueKind.PMUS, pmus_partial, Fraction(12))
    assert rep_p.state is OrderLifecycleState.PARTIALLY_FILLED
    assert rep_p.is_terminal is False
    assert rep_p.confirmed_terminal is False
    assert rep_p.filled_qty == Fraction(8)
    assert rep_p.leaves_qty == Fraction(4)
    assert rep_p.fill_interval == (Fraction(8), Fraction(12))
    assert rep_p.avg_fill_price == Fraction(52, 100)
    assert rep_p.fee_paid_usd == Fraction(8, 100)
    # fast_sniper._parse_filled_qty_strict delegates to the exact parser -> (8, False)!
    assert _parse_filled_qty_strict(VenueKind.PMUS, pmus_partial, Fraction(12)) == (Fraction(8), False)

    # 2. Terminal PMUS ORDER_STATE_FILLED (37/37, leaves=0) & ORDER_STATE_EXPIRED (0/17, leaves=0) & ack-only UNKNOWN
    rep_f = parse_exchange_order_state(
        VenueKind.PMUS,
        {"order": {"id": "E3F37", "quantity": 37, "cumQuantity": 37, "leavesQuantity": 0, "state": "ORDER_STATE_FILLED"}},
        Fraction(37),
    )
    assert rep_f.state is OrderLifecycleState.FILLED and rep_f.confirmed_terminal is True and rep_f.fill_interval == (Fraction(37), Fraction(37))

    rep_e = parse_exchange_order_state(
        VenueKind.PMUS,
        {"order": {"id": "E3E0", "quantity": 17, "cumQuantity": 0, "leavesQuantity": 0, "state": "ORDER_STATE_EXPIRED"}},
        Fraction(17),
    )
    assert rep_e.state is OrderLifecycleState.EXPIRED and rep_e.confirmed_terminal is True and rep_e.filled_qty == Fraction(0)

    rep_u = parse_exchange_order_state(VenueKind.PMUS, {"id": "E3ACK"}, Fraction(10))
    assert rep_u.state is OrderLifecycleState.UNKNOWN and rep_u.filled_qty is None and rep_u.fill_interval == (Fraction(0), Fraction(10))

    # 3. Dual-outcome risk envelope: +10 confirmed with UNKNOWN sell_yes 10 -> safe_to_unwind_qty == 0!
    env_u = compute_dual_outcome_risk(
        instrument_id="cpc-eth",
        confirmed_net_qty=Fraction(10),
        pending_orders=[UncertainOrderExposure(VenueKind.PMUS, "cpc-eth", "sell_yes", Fraction(55, 100), rep_u)],
        yes_mark_price=Fraction(55, 100),
    )
    assert env_u.has_uncertain_orders is True
    assert env_u.min_possible_net_qty == Fraction(0)
    assert env_u.max_possible_net_qty == Fraction(10)
    assert env_u.safe_to_unwind_qty == Fraction(0)

    # +10 confirmed with PARTIALLY_FILLED sell_yes 6 (2 filled, 4 leaves) -> min=+4, max=+8 -> safe_to_unwind == 4!
    rep_part_sell = parse_exchange_order_state(
        VenueKind.PMUS,
        {"order": {"id": "E3S6", "quantity": 6, "cumQuantity": 2, "leavesQuantity": 4, "state": "ORDER_STATE_PARTIALLY_FILLED"}},
        Fraction(6),
    )
    env_p = compute_dual_outcome_risk(
        instrument_id="cpc-eth",
        confirmed_net_qty=Fraction(10),
        pending_orders=[UncertainOrderExposure(VenueKind.PMUS, "cpc-eth", "sell_yes", Fraction(55, 100), rep_part_sell)],
        yes_mark_price=Fraction(55, 100),
    )
    assert env_p.min_possible_net_qty == Fraction(4)
    assert env_p.max_possible_net_qty == Fraction(8)
    assert env_p.safe_to_unwind_qty == Fraction(4)

    # 4. Persistent SQLite ExecutionTruthLedger: idempotent FIFO + bundle + decision snapshot!
    db = tmp_path / "truth.sqlite"
    ledger = ExecutionTruthLedger(db)
    try:
        ledger.upsert_order(report=rep_p, pillar="tier1_xvenue_arb", instrument_id="cpc-eth", side="buy_yes", limit_price=Fraction(52, 100), bundle_id="b-1")
        ledger.record_bundle(bundle_id="b-1", pillar="tier1_xvenue_arb", target_legs=2, confirmed_filled_legs=1, completed=False, inter_leg_exposure_ms=420)
        # Open 10 YES @ 0.40 ($0.10 fee), close 10 YES @ 0.55 ($0.00 maker fee) -> net +$1.40!
        pnl1 = ledger.apply_exchange_fill(
            venue=VenueKind.PMUS, instrument_id="cpc-eth", exchange_trade_id="T1", order_id="E3O1",
            bundle_id="b-1", pillar="test_p", side="buy_yes", qty=10, yes_price=Fraction(40, 100), fee_usd=Fraction(10, 100),
        )
        pnl2 = ledger.apply_exchange_fill(
            venue=VenueKind.PMUS, instrument_id="cpc-eth", exchange_trade_id="T2", order_id="E3O2",
            bundle_id="b-1", pillar="test_p", side="sell_yes", qty=10, yes_price=Fraction(55, 100), fee_usd=Fraction(0),
        )
        # Idempotent replay of T2 must NOT double-count!
        _ = ledger.apply_exchange_fill(
            venue=VenueKind.PMUS, instrument_id="cpc-eth", exchange_trade_id="T2", order_id="E3O2",
            bundle_id="b-1", pillar="test_p", side="sell_yes", qty=10, yes_price=Fraction(55, 100), fee_usd=Fraction(0),
        )
        assert pnl1 == Fraction(-1, 10)
        assert pnl2 == Fraction(15, 10)
        summ = ledger.pillar_reconciled_summary()
        assert abs(summ["test_p"]["realized_pnl_usd"] - 1.40) < 1e-9
        bstats = ledger.bundle_completion_stats()
        assert bstats == {"total_bundles": 1, "completed_bundles": 0, "one_legged_bundles": 1}
    finally:
        ledger.close()


def test_live_settlement_compiler_bridge_exact_equivalence_counterexamples_and_macro_transfer() -> None:
    # 1. Exact equivalence without `.99` hacks: Kalshi strict-> 52699.99 == PMUS >= 52700.00 at 2 decimals!
    k_spec = compile_kalshi_contract_spec(
        {
            "ticker": "KXBTCD-26DEC0315-T52699.99",
            "series_ticker": "KXBTCD",
            "strike_type": "greater",
            "floor_strike": 52699.99,
            "close_time": "2026-12-03T20:00:00Z",
            "rules_primary": "If the 60 seconds simple average of BRTI is strictly greater than 52699.99.",
            "exchange_index": 2,
        }
    )
    p_spec = compile_pmus_contract_spec(
        {
            "slug": "cpc-btc-above-hr-2026-12-03-2000z-52700",
            "description": "In the last minute before 3:00PM ET, 60 BRTI prices are collected; simple average >= 52700.00.",
            "assetPriceTerms": {
                "marketType": "ASSET_PRICE_MARKET_TYPE_ABOVE_BELOW",
                "asset": {"symbol": "btc"},
                "indexSymbol": "BRTI",
                "horizon": "hourly",
                "windowEnd": "2026-12-03T20:00:00Z",
                "strike": {"value": "52700.00"},
                "priceDecimals": 2,
            },
        }
    )
    assert k_spec is not None and p_spec is not None
    assert k_spec.fixing_key == p_spec.fixing_key  # Exact shared FixingKey!

    # Buy Kalshi YES @ 0.42 + Sell PMUS YES @ 0.56 (NO @ 0.44) -> $0.86 cost -> $1.00 guaranteed (+$0.14/ct x 10 = +$1.40!)
    k_book = OrderBookLadder(asks=(PriceLevel(Fraction(42, 100), Fraction(10)),), bids=(PriceLevel(Fraction(40, 100), Fraction(10)),))
    p_book = OrderBookLadder(asks=(PriceLevel(Fraction(58, 100), Fraction(10)),), bids=(PriceLevel(Fraction(56, 100), Fraction(10)),))
    _, rep_eq = compile_and_certify_portfolio([k_spec, p_spec], [k_book, p_book])
    assert rep_eq.has_certified_arb is True
    assert rep_eq.complete_net_arb_usd == Fraction(14, 10)  # Exactly $1.40 certified!
    # Must also emit BOTH 1-leg partial-fill contingencies with decoded adversarial worlds!
    assert len(rep_eq.partial_fill_contingencies) == 2
    assert rep_eq.max_partial_fill_loss_usd == Fraction(44, 10)  # Losing unhedged PMUS short (10 * $0.44 = $4.40)

    # 2. Codex Counterexample (53005 vs 53000): compiler inserts interior world (53000, 53005) -> ZERO false arb!
    k_53005 = compile_kalshi_contract_spec(
        {
            "ticker": "KXBTCD-26DEC0315-T53005",
            "series_ticker": "KXBTCD",
            "strike_type": "greater",
            "floor_strike": 53005.00,
            "close_time": "2026-12-03T20:00:00Z",
            "rules_primary": "Final minute 60 seconds simple average.",
        }
    )
    p_53000 = compile_pmus_contract_spec(
        {
            "slug": "cpc-btc-above-2000z-53000",
            "description": "In the last minute, 60 BRTI prices simple average >= 53000.",
            "assetPriceTerms": {
                "marketType": "ASSET_PRICE_MARKET_TYPE_ABOVE_BELOW",
                "asset": {"symbol": "btc"},
                "indexSymbol": "BRTI",
                "horizon": "hourly",
                "windowEnd": "2026-12-03T20:00:00Z",
                "strike": {"value": "53000.00"},
                "priceDecimals": 2,
            },
        }
    )
    assert k_53005 is not None and p_53000 is not None
    # Note: Buy K(53005)@0.42 + Sell P(53000)@0.56 would FAIL in (53000, 53005); ONLY reverse (Buy P@0.58 + Sell K@0.40) has >=1 floor (cost 1.18 > 1 -> no arb!)
    _, rep_bad = compile_and_certify_portfolio([k_53005, p_53000], [k_book, p_book])
    assert rep_bad.has_certified_arb is False
    assert rep_bad.complete_net_arb_usd == Fraction(0)

    # 3. Zero-slug-check & zero-prose-keyword separation of PMUS 1h (`TWAP_60M_1M`) vs Kalshi hourly (`TWAP_60S_1S`)
    #    purely from typed structured `assetPriceTerms.horizon == "1h"`!
    p_1h_60m = compile_pmus_contract_spec(
        {
            "slug": "completely-arbitrary-name-no-slug-pattern",
            "description": "Unparsed verbatim prose preserved only for audit provenance.",
            "assetPriceTerms": {
                "marketType": "ASSET_PRICE_MARKET_TYPE_UP_DOWN",
                "asset": {"symbol": "btc"},
                "indexSymbol": "BRTI",
                "horizon": "1h",
                "windowEnd": "2026-12-03T20:00:00Z",
                "priceToBeat": {"value": "52700.00"},
                "priceDecimals": 2,
            },
        }
    )
    assert p_1h_60m is not None
    assert p_1h_60m.fixing_key.observation_rule is ObservationRule.TWAP_60M_1M
    assert p_1h_60m.fixing_key != k_spec.fixing_key
    _, rep_diff_obs = compile_and_certify_portfolio([k_spec, p_1h_60m], [k_book, p_book])
    assert rep_diff_obs.has_certified_arb is False  # Distinct FactVars -> ZERO false equivalence!

    # 3B. Codex Prose-Proxy Regression Test: adding "Subsequent revised estimates are disregarded." MUST NEVER
    #     invert an unregistered contract's observation rule via substring matching! Both stay UNKNOWN and
    #     receive isolated FactVars (zero phantom arb) until a semantic reader resolves them explicitly!
    u1 = compile_kalshi_contract_spec(
        {
            "ticker": "KXNEWMACRO-26DEC-T3.0",
            "series_ticker": "KXNEWMACRO",
            "strike_type": "greater_or_equal",
            "floor_strike": 3.0,
            "close_time": "2026-12-10T13:30:00Z",
            "rules_primary": "Settlement uses the first release.",
        }
    )
    u2 = compile_kalshi_contract_spec(
        {
            "ticker": "KXNEWMACRO-26DEC-T3.0-ALT",
            "series_ticker": "KXNEWMACRO",
            "strike_type": "greater_or_equal",
            "floor_strike": 3.0,
            "close_time": "2026-12-10T13:30:00Z",
            "rules_primary": "Settlement uses the first release. Subsequent revised estimates are disregarded.",
        }
    )
    assert u1 is not None and u2 is not None
    assert u1.fixing_key.observation_rule is ObservationRule.UNKNOWN
    assert u2.fixing_key.observation_rule is ObservationRule.UNKNOWN
    # Even though both are UNKNOWN on the same ticker family/date, they MUST NOT share a FactVar or emit phantom arb!
    _, rep_unk = compile_and_certify_portfolio([u1, u2], [k_book, p_book])
    assert rep_unk.has_certified_arb is False
    assert len(rep_unk.receipt.var_names) == 2
    # Once a semantic reader explicitly supplies `resolved_observation_rule`, both share one FactVar and certify!
    r1 = compile_kalshi_contract_spec(
        {
            "ticker": "KXNEWMACRO-26DEC-T3.0",
            "series_ticker": "KXNEWMACRO",
            "strike_type": "greater_or_equal",
            "floor_strike": 3.0,
            "close_time": "2026-12-10T13:30:00Z",
            "rules_primary": "Settlement uses the first release.",
        },
        resolved_observation_rule=ObservationRule.OFFICIAL_FIRST_RELEASE,
    )
    r2 = compile_kalshi_contract_spec(
        {
            "ticker": "KXNEWMACRO-26DEC-T3.0-ALT",
            "series_ticker": "KXNEWMACRO",
            "strike_type": "greater_or_equal",
            "floor_strike": 3.0,
            "close_time": "2026-12-10T13:30:00Z",
            "rules_primary": "Settlement uses the first release. Subsequent revised estimates are disregarded.",
        },
        resolved_observation_rule=ObservationRule.OFFICIAL_FIRST_RELEASE,
    )
    assert r1 is not None and r2 is not None and r1.fixing_key == r2.fixing_key
    _, rep_res = compile_and_certify_portfolio([r1, r2], [k_book, p_book])
    assert rep_res.has_certified_arb is True and rep_res.complete_net_arb_usd == Fraction(14, 10)
    # Static hygiene check: live_bridge.py MUST contain ZERO prose keyword heuristics!
    lb_src = Path("semarb/compiler/live_bridge.py").read_text(encoding="utf-8")
    for banned in ('"revised" in desc', '"first release" in desc', '"strictly greater" in desc', '"last minute" in desc'):
        assert banned not in lb_src

    # 4. Transfer to SECOND semantic family: Macro CPI First Release vs. Revised Release!
    fk_first = FixingKey("BLS:CPI_YOY", ObservationRule.OFFICIAL_FIRST_RELEASE, 1_796_400_000_000, 1)
    fk_rev = FixingKey("BLS:CPI_YOY", ObservationRule.OFFICIAL_REVISED_RELEASE, 1_796_400_000_000, 1)
    s_first = SettlementSpec("KXCPIYOY-FIRST-3.0", VenueKind.KALSHI, "CPI_YOY", fk_first, "above", lower=Fraction(30, 10))
    s_rev = SettlementSpec("PMUS-CPI-REV-3.0", VenueKind.PMUS, "CPI_YOY", fk_rev, "above", lower=Fraction(30, 10))
    # Without a linkage constraint, first release and revised release can diverge -> NO false arb!
    _, rep_macro_unlinked = compile_and_certify_portfolio([s_first, s_rev], [k_book, p_book])
    assert rep_macro_unlinked.has_certified_arb is False
    # With an explicit semantic monotonicity constraint (`revised >= first`), Buy Revised@0.42? No, Buy First@0.42 + Sell Revised@0.56 STILL locks >= $1.00!
    _, rep_macro_linked = compile_and_certify_portfolio(
        [s_first, s_rev],
        [k_book, p_book],
        fact_constraints=[AtomPred.var_le(fk_first.var_name, fk_rev.var_name)],
    )
    # Wait: if first <= revised, then (first >= 3.0) => (revised >= 3.0), so Sell First + Buy Revised pays >= 0;
    # Buy Revised@0.58 + Sell First@0.40 costs 1.18 (no arb), whereas swapping books certifies exact arb!
    assert rep_macro_linked.has_certified_arb is False
    _, rep_macro_arb = compile_and_certify_portfolio(
        [s_first, s_rev],
        [p_book, k_book],  # Sell First@0.56 (NO=0.44) + Buy Revised@0.42 -> guaranteed >= $1.00 whenever first <= revised!
        fact_constraints=[AtomPred.var_le(fk_first.var_name, fk_rev.var_name)],
    )
    assert rep_macro_arb.has_certified_arb is True and rep_macro_arb.complete_net_arb_usd == Fraction(14, 10)


def test_collateral_shadow_price_twap_flip_bounds_and_five_action_pricer() -> None:
    # 1. Counterfactual Venue Collateral Shadow Price (`exact_lp`):
    #    Basket needs $0.25 Kalshi + $0.72 PMUS per unit for +$0.03 certified profit, max 100 units.
    #    Kalshi has $10 (binding!), PMUS has $150 (slack!) -> exact shadow price = $0.03 / $0.25 = $0.12/$1 on Kalshi, $0 on PMUS!
    baskets = [({VenueKind.KALSHI: Fraction(25, 100), VenueKind.PMUS: Fraction(72, 100)}, Fraction(3, 100), Fraction(100))]
    sp_k = compute_venue_collateral_shadow_price(
        baskets=baskets,
        venue_budgets={VenueKind.KALSHI: Fraction(10), VenueKind.PMUS: Fraction(150)},
        target_venue=VenueKind.KALSHI,
        delta_usd=Fraction(1),
    )
    sp_p = compute_venue_collateral_shadow_price(
        baskets=baskets,
        venue_budgets={VenueKind.KALSHI: Fraction(10), VenueKind.PMUS: Fraction(150)},
        target_venue=VenueKind.PMUS,
        delta_usd=Fraction(1),
    )
    assert sp_k.shadow_price_per_dollar == Fraction(3, 25)  # Exactly +12c per extra $1 on Kalshi!
    assert sp_p.shadow_price_per_dollar == Fraction(0)      # Extra $1 on PMUS adds $0!

    # 2. Exact Deterministic TWAP Flip Bounds:
    #    Reproduce 18:54:48Z ETH 5m 1850z (strike=1577.70, spot=1576.80, elapsed=48s, 9 missing early high ticks!):
    obs_39 = {i: Fraction(157780, 100) for i in range(9, 48)}
    cert_gap = compute_twap_flip_bounds(
        strike=Fraction(157770, 100),
        live_spot=Fraction(157680, 100),
        observed_by_sec=obs_39,
        elapsed_samples=48,
        total_samples=60,
        missing_price_lo=Fraction(157550, 100),
        missing_price_hi=Fraction(157900, 100),
    )
    assert cert_gap.missing_samples == 9
    assert cert_gap.remaining_samples == 12
    assert cert_gap.is_missing_band_ambiguous is True
    assert cert_gap.conservative_flip_margin_bps == Fraction(0)  # Deterministically AMBIGUOUS -> DO NOT SWEEP!

    # Zero-gap clear NO lock: all 48s observed at 1575.00, strike=1577.70, spot=1575.50 -> needs R* = 1588.50 (+82.5 bps above spot!)
    obs_48 = {i: Fraction(157500, 100) for i in range(48)}
    cert_clean = compute_twap_flip_bounds(
        strike=Fraction(157770, 100),
        live_spot=Fraction(157550, 100),
        observed_by_sec=obs_48,
        elapsed_samples=48,
        total_samples=60,
    )
    assert cert_clean.missing_samples == 0
    assert cert_clean.is_missing_band_ambiguous is False
    assert cert_clean.required_remaining_avg_optimistic_yes == Fraction(158850, 100)
    assert cert_clean.required_remaining_avg_pessimistic_yes == Fraction(158850, 100)
    assert cert_clean.conservative_flip_margin_bps < Fraction(-80)

    # 3. 5-Action Inventory Pricer (`evaluate_next_action`):
    #    Case A: Stuck long 10 YES (fair 0.50) with cheap compiled complementary hedge leg (Kalshi NO @ 0.42 -> locks $0.58/ct risk-free!)
    lot_a = OwnedLot(VenueKind.PMUS, "cpc-btc-52000", Fraction(10), Fraction(50, 100), Fraction(1, 4))
    lot_bk = _book(VenueKind.PMUS, "cpc-btc-52000", bid=Fraction(45, 100), ask=Fraction(55, 100), qty=Fraction(20))
    hedge_bk = _book(VenueKind.KALSHI, "KXBTCD-51999.99", bid=Fraction(58, 100), ask=Fraction(60, 100), qty=Fraction(20))
    dec_a = evaluate_next_action(
        lot=lot_a,
        lot_book=lot_bk,
        p_fair_yes=Fraction(50, 100),
        hedge_candidate=HedgeLegCandidate(VenueKind.KALSHI, "KXBTCD-51999.99", "sell_yes", hedge_bk, Fraction(1)),
    )
    assert len(dec_a.alternatives) == 5
    assert dec_a.chosen.action is ActionKind.COMPLETE_HEDGE_LEG
    assert dec_a.chosen.worst_case_tail_loss_usd == Fraction(0)

    #    Case B: Deep ITM winner (fair 0.95, bid 0.95, 2h left, no hedge) -> CROSS_EXIT_NOW frees cash with 0 tail risk!
    lot_b = OwnedLot(VenueKind.PMUS, "cpc-btc-51000", Fraction(10), Fraction(50, 100), Fraction(2))
    bk_b = _book(VenueKind.PMUS, "cpc-btc-51000", bid=Fraction(95, 100), ask=Fraction(97, 100), qty=Fraction(20))
    dec_b = evaluate_next_action(lot=lot_b, lot_book=bk_b, p_fair_yes=Fraction(95, 100))
    assert dec_b.chosen.action is ActionKind.CROSS_EXIT_NOW

    #    Case C: Uncertain pending sell_yes 10 -> BOTH cross and passive reduce blocked (dual-outcome safety!)
    rep_unk = parse_exchange_order_state(VenueKind.PMUS, {"id": "E3UNK"}, Fraction(10))
    dec_c = evaluate_next_action(
        lot=lot_b,
        lot_book=bk_b,
        p_fair_yes=Fraction(95, 100),
        pending_orders=[UncertainOrderExposure(VenueKind.PMUS, "cpc-btc-51000", "sell_yes", Fraction(96, 100), rep_unk)],
    )
    by_kind = {a.action: a for a in dec_c.alternatives}
    assert by_kind[ActionKind.CROSS_EXIT_NOW].feasible is False
    assert by_kind[ActionKind.POST_PASSIVE_REDUCE].feasible is False
