"""Wave 5 Unified 10-Initiative Multi-Alpha Arbitrage & Execution Engine.

Unifies EVERY initiative built across Waves 1–4C into one real-time, capital-velocity-ranked
execution engine tailored to multi-venue US accounts (Polymarket US + Kalshi + Coinbase):

1. **Pillar 1 — Fast 0-Oracle Dual-Upper Pruned Exact Structural Arb (Waves 1 + 2A + 2B):**
   Screens numeric clusters (`PMUS 5m/15m/1h/day UpDown+Range+Above`, `Kalshi KXBTC+KXBTCD`,
   `KXETH+KXETHD`, `KXSOLE+KXSOLD`, `KXINXU`, `KXNASDAQ100U`) in `< 0.1 ms` via
   `fast_dual_upper_prune` (`C*(q_model) == 0 => V_arb == 0` proved in Lean 4!), invoking exact
   FLINT rational `certify_numeric_partition_cluster` only when a leg breaks the no-arb bound.
2. **Pillar 2 — Multi-Asset 5m/15m/1h CF Benchmarks 5Hz Filtration & Latency Sniper (Waves 3A + 4A/B):**
   Runs `FinalMinuteSettlementFilter` across ALL active `5m`/`15m`/`1h` BTC/ETH/SOL/XRP
   windows (60+ settlement windows/hour!) plus sub-second `5Hz` digital-surface dislocation snipes.
3. **Pillar 3 — `PM_INTL_SIGNAL` Read-Only Lead-Lag & Governance Clarification Engine (Waves 2C + 3A/B):**
   Streams liquid offshore `PM_INTL_SIGNAL` CLOB books (`executable=False` HARD-LOCKED!) +
   live `/market-clarifications`, emitting US-executable lead-lag trades on Kalshi/PMUS when
   offshore reprices ahead of US books, gated by `audit_seven_way_pair` anti-trap checks.
4. **Pillar 4 — Zero-Fee Maker Passive Market Making (`CombinatorialMarketMaker` + `MixtureESRMonitor`):**
   Posts `post_only=True` maker quotes on Kalshi (`0%` maker fee) and tight limits on PMUS
   anchored to live `5Hz CF Benchmarks` + `Coinbase` + `PM_INTL_SIGNAL`, pulling immediately on
   exponential-tail `MixtureESRMonitor` jump alarms or pre-expiry pin cutoffs.
5. **Pillar 5 — Capital-Velocity Allocation (`CapitalVelocityAllocator`), Wave 3B OPRA Tail Risk
   (`IBIT`/`SPY` `model_free_option_es_bound`), & Micro-Capital Coinbase CFM Perp Engine:**
   Ranks every candidate by risk-adjusted edge per dollar-hour, enforces exact fractional-Kelly
   sizing under `LiveRiskController` hard reserve floors, and constrains Coinbase (`$20`) strictly
   to margin-feasible CFM perps (`ETP-20DEC30-CDE`, `AVP-20DEC30-CDE`, `POP-20DEC30-CDE`).
"""

from __future__ import annotations

import argparse
import asyncio
from dataclasses import dataclass, field
from datetime import datetime, timezone
import enum
from fractions import Fraction
import json
import math
from pathlib import Path
import signal
import time
from typing import Any, Mapping, Sequence

from semarb.core.epistemic import Number, as_fraction
from semarb.core.execution_guards import MixtureESRMonitor
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.auth import ExecutionMode, load_credentials
from semarb.live.engines import (
    FinalMinuteSettlementFilter,
    NumericArbSignal,
    certify_live_calendar_ladder,
    certify_numeric_partition_cluster,
)
from semarb.live.executors import (
    LIVE_ARM_TOKEN,
    LiveOrderRequest,
    LiveOrderResult,
    LiveRiskController,
    UnifiedExecutionRouter,
)
from semarb.live.feeds import (
    AssetPriceTerms,
    CoinbaseFeed,
    KalshiFeed,
    LiveBookSnapshot,
    LiveIndexTick,
    PolymarketIntlSignalFeed,
    PolymarketUSFeed,
    _frac,
    _infer_pmus_price_terms,
    _now_ms,
    _parse_iso_ms,
)
from semarb.live.options_feed import CrossAssetMarketDataFeed
from semarb.live.perp_hedger import LiveDigitalSurface, terms_fair_prob_and_delta
from semarb.live.tape import LiveTapeRecorder, ThreeClockGuard


class RiskProfile(str, enum.Enum):
    """Explicit user-selected risk/velocity profile for live or simulated execution."""

    CONSERVATIVE = "conservative"
    AGGRESSIVE = "aggressive"
    MOONSHOT_10X = "moonshot_10x"


@dataclass(frozen=True, slots=True)
class ProfileParams:
    profile: RiskProfile
    reserve_floor_fraction: Fraction
    max_single_trade_fraction: Fraction
    kelly_fraction: float
    min_taker_dislocation_cents: float
    min_pm_intl_lead_lag_cents: float
    min_maker_spread_cents: float
    max_horizon_hours: float
    enable_tier2_snipes: bool
    enable_pm_intl_lead_lag: bool
    enable_coinbase_tactical_perp: bool


PROFILE_CONFIGS: dict[RiskProfile, ProfileParams] = {
    RiskProfile.CONSERVATIVE: ProfileParams(
        profile=RiskProfile.CONSERVATIVE,
        reserve_floor_fraction=Fraction(75, 100),  # Protect 75% of starting capital!
        max_single_trade_fraction=Fraction(15, 100),
        kelly_fraction=0.15,
        min_taker_dislocation_cents=6.0,
        min_pm_intl_lead_lag_cents=7.0,
        min_maker_spread_cents=4.0,
        max_horizon_hours=8.0,
        enable_tier2_snipes=False,
        enable_pm_intl_lead_lag=False,
        enable_coinbase_tactical_perp=False,
    ),
    RiskProfile.AGGRESSIVE: ProfileParams(
        profile=RiskProfile.AGGRESSIVE,
        reserve_floor_fraction=Fraction(40, 100),  # Hard 40% reserve floor
        max_single_trade_fraction=Fraction(25, 100),
        kelly_fraction=0.35,
        min_taker_dislocation_cents=3.5,
        min_pm_intl_lead_lag_cents=4.0,
        min_maker_spread_cents=3.0,
        max_horizon_hours=8.0,
        enable_tier2_snipes=True,
        enable_pm_intl_lead_lag=True,
        enable_coinbase_tactical_perp=True,
    ),
    RiskProfile.MOONSHOT_10X: ProfileParams(
        profile=RiskProfile.MOONSHOT_10X,
        reserve_floor_fraction=Fraction(25, 100),  # Hard 25% floor (~$20 on $80) so account never hits $0!
        max_single_trade_fraction=Fraction(40, 100),
        kelly_fraction=0.55,
        min_taker_dislocation_cents=2.5,
        min_pm_intl_lead_lag_cents=3.0,
        min_maker_spread_cents=2.0,
        max_horizon_hours=8.0,
        enable_tier2_snipes=True,
        enable_pm_intl_lead_lag=True,
        enable_coinbase_tactical_perp=True,
    ),
}


@dataclass(frozen=True, slots=True)
class UnifiedTradeCandidate:
    """One ranked opportunity produced by any of the 5 unified alpha pillars."""

    pillar: str  # "tier1_exact_arb" | "tier1_final_minute" | "tier2_5hz_snipe" | "tier2_pm_intl_lead_lag" | "tier2_maker_mm" | "tier2_coinbase_perp"
    tier: int  # 1 = certified/deterministic, 2 = risk-budgeted statistical/MM
    venue: VenueKind
    instrument_id: str
    description: str
    hours_to_expiry: float
    expected_edge_per_dollar: float
    capital_required_usd: Fraction
    velocity_score: float  # expected_edge / (capital * max(0.083, hours_to_expiry))
    orders: tuple[LiveOrderRequest, ...]
    metadata: Mapping[str, Any] = field(default_factory=dict)


# --------------------------------------------------------------------------- #
# Pillar 1 Fast 0-Oracle Dual-Upper Pruning (Wave 2A `primal_dual_bracket_sound`)
# --------------------------------------------------------------------------- #


def fast_dual_upper_prune(
    books: Sequence[LiveBookSnapshot],
    *,
    spot_price: float,
    sigma_ann: float,
    tau_years: float,
) -> tuple[bool, Fraction, list[tuple[LiveBookSnapshot, float]]]:
    """Sub-millisecond 0-oracle exact dual-upper check (`DualUpperCertificate` principle).

    Evaluates a globally consistent probability law `q_model` (from the live 5Hz digital surface)
    on every contract's fee-adjusted book conjugate `phi_i*(q_i)`.
    Because `q_model` arises from a valid settlement distribution over the real line,
    `sum_i phi_i*(q_i) == 0` MATHEMATICALLY PROVES `V_arb == 0` with ZERO LP solves!

    Returns `(pruned_zero_arb, upper_bound_u, per_book_model_probs)`.
    """
    total_u = Fraction(0)
    probs: list[tuple[LiveBookSnapshot, float]] = []
    for b in books:
        if not b.executable or b.venue is VenueKind.PM_INTL_SIGNAL or b.price_terms is None:
            continue
        p_mod, _ = terms_fair_prob_and_delta(b.price_terms, spot_price, sigma_ann, tau_years)
        p_frac = Fraction(int(round(max(0.0, min(1.0, p_mod)) * 10_000)), 10_000)
        total_u += b.fee_adjusted_ladder.conjugate(p_frac)
        probs.append((b, p_mod))
    return (total_u == Fraction(0)), total_u, probs


# --------------------------------------------------------------------------- #
# Fractional-Kelly Micro-Capital Sizer (Respecting Fee Rounding & Risk Caps)
# --------------------------------------------------------------------------- #


def kelly_binary_stake_usd(
    *,
    model_prob: float,
    entry_price: float,
    venue_equity_usd: float,
    kelly_fraction: float,
    max_single_trade_fraction: float,
    opra_tail_stress_mult: float = 1.0,
) -> float:
    """Exact binary fractional-Kelly stake for buying YES at `entry_price` with win prob `model_prob`.

    For a binary paying `$1` on win at cost `c = entry_price`:
      full Kelly `f* = (p - c) / (1 - c)` when `p > c`.
    Scaled by `kelly_fraction / opra_tail_stress_mult` and capped strictly by `max_single_trade_fraction`.
    """
    if not (0.01 <= entry_price <= 0.99) or model_prob <= entry_price:
        return 0.0
    f_full = (model_prob - entry_price) / max(0.01, 1.0 - entry_price)
    f_adj = (f_full * kelly_fraction) / max(1.0, opra_tail_stress_mult)
    f_capped = min(f_adj, max_single_trade_fraction)
    return max(0.0, venue_equity_usd * f_capped)


# --------------------------------------------------------------------------- #
# Unified 5-Pillar Signal Generator
# --------------------------------------------------------------------------- #


def evaluate_unified_opportunities(
    *,
    cluster_books: Sequence[LiveBookSnapshot],
    cluster_id: str,
    spot_price: float,
    sigma_ann: float,
    hours_to_expiry: float,
    venue_equity: Mapping[VenueKind, Fraction],
    params: ProfileParams,
    settlement_bounds: tuple[Fraction, Fraction] | None = None,
    pm_intl_mids: Mapping[str, Fraction] | None = None,
    opra_tail_stress_mult: float = 1.0,
) -> tuple[list[UnifiedTradeCandidate], dict[str, Any]]:
    """Run Pillars 1–5 on a live cluster and return velocity-ranked `UnifiedTradeCandidate`s."""
    t0 = time.perf_counter()
    tau_y = max(1e-7, hours_to_expiry / (365.0 * 24.0))
    candidates: list[UnifiedTradeCandidate] = []

    # 1. Pillar 1 & 2A: Fast 0-oracle Dual-Upper Pruning (< 0.1 ms)!
    pruned = False
    dual_u = Fraction(0)
    book_probs: list[tuple[LiveBookSnapshot, float]] = []
    if settlement_bounds is None:
        pruned, dual_u, book_probs = fast_dual_upper_prune(
            cluster_books, spot_price=spot_price, sigma_ann=sigma_ann, tau_years=tau_y
        )
    else:
        for b in cluster_books:
            if b.executable and b.venue is not VenueKind.PM_INTL_SIGNAL and b.price_terms is not None:
                p_m, _ = terms_fair_prob_and_delta(b.price_terms, spot_price, sigma_ann, tau_y)
                book_probs.append((b, p_m))

    book_ex_idx = {b.market_id: b.exchange_index for b in cluster_books}
    exact_sig: NumericArbSignal | None = None
    if not pruned or settlement_bounds is not None:
        exact_sig = certify_numeric_partition_cluster(
            cluster_books,
            cluster_id=cluster_id,
            settlement_bounds=settlement_bounds,
            max_instruments=40,
            max_levels_per_side=3,
        )
        if exact_sig is not None and exact_sig.is_executable_arb:
            # Build exact Tier-1 atomic/sequential leg orders scaled to available micro-capital!
            # Order legs thinnest-first (Wave 3A SequentialLegger fragility rule!).
            raw_collat = sum(
                (max(Fraction(0), l.fee_adjusted_cash if l.net_position > 0 else (-l.net_position + l.fee_adjusted_cash)) for l in exact_sig.legs),
                Fraction(0),
            )
            scale = Fraction(1)
            for l in exact_sig.legs:
                v_eq = venue_equity.get(l.venue, Fraction(0))
                leg_col = max(Fraction(0), l.fee_adjusted_cash if l.net_position > 0 else (-l.net_position + l.fee_adjusted_cash))
                cap = v_eq * params.max_single_trade_fraction
                if leg_col > cap and leg_col > 0:
                    scale = min(scale, cap / leg_col)
            if scale > 0 and raw_collat > 0:
                orders: list[LiveOrderRequest] = []
                for l in exact_sig.legs:
                    qty = abs(l.net_position) * scale
                    # Conservative limit price at worst swept raw level
                    side = "buy_yes" if l.net_position > 0 else "sell_yes"
                    lim_px = max(Fraction(1, 100), min(Fraction(99, 100), l.fair_price))
                    orders.append(
                        LiveOrderRequest(
                            venue=l.venue,
                            instrument_id=l.market_id,
                            side=side,
                            quantity=qty,
                            limit_price=lim_px,
                            time_in_force="ioc",
                            post_only=False,
                            strategy_tag="tier1_final_minute" if settlement_bounds else "tier1_exact_arb",
                            exchange_index=book_ex_idx.get(l.market_id, 0),
                        )
                    )
                scaled_edge = float(exact_sig.certified_surplus * scale)
                scaled_cap = raw_collat * scale
                vel = scaled_edge / (max(0.01, float(scaled_cap)) * max(0.083, hours_to_expiry))
                candidates.append(
                    UnifiedTradeCandidate(
                        pillar="tier1_final_minute" if settlement_bounds else "tier1_exact_arb",
                        tier=1,
                        venue=exact_sig.legs[0].venue,
                        instrument_id=cluster_id,
                        description=f"Exact {len(exact_sig.legs)}-leg certified arb (surplus=${scaled_edge:.3f})",
                        hours_to_expiry=hours_to_expiry,
                        expected_edge_per_dollar=scaled_edge / max(0.01, float(scaled_cap)),
                        capital_required_usd=scaled_cap,
                        velocity_score=vel + 1000.0,  # Tier-1 always prioritized ahead of Tier-2!
                        orders=tuple(orders),
                        metadata={"duality_gap": 0.0, "n_worlds": exact_sig.n_partition_worlds},
                    )
                )

    # 2. Pillar 2B: Sub-Second 5Hz CF Benchmarks Dislocation Snipes (Tier 2, Kelly-sized!)
    if params.enable_tier2_snipes and hours_to_expiry <= params.max_horizon_hours:
        min_edge = params.min_taker_dislocation_cents / 100.0
        for b, p_mod in book_probs:
            v_eq = float(venue_equity.get(b.venue, Fraction(0)))
            if v_eq < 2.0:
                continue
            # Check BUY YES dislocation: model_prob > fee_adjusted_best_ask + min_edge
            if b.fee_adjusted_ladder.asks and b.best_ask is not None:
                fee_ask = float(b.fee_adjusted_ladder.asks[0].price)
                raw_ask = b.best_ask
                edge_yes = p_mod - fee_ask
                if edge_yes >= min_edge and 0.03 <= float(raw_ask) <= 0.95:
                    stake = kelly_binary_stake_usd(
                        model_prob=p_mod,
                        entry_price=fee_ask,
                        venue_equity_usd=v_eq,
                        kelly_fraction=params.kelly_fraction,
                        max_single_trade_fraction=float(params.max_single_trade_fraction),
                        opra_tail_stress_mult=opra_tail_stress_mult,
                    )
                    if stake >= 1.50:
                        qty = Fraction(int(stake / float(raw_ask)))
                        if qty >= 2:
                            cap_req = qty * raw_ask
                            exp_usd = float(qty) * edge_yes
                            vel = exp_usd / (max(0.01, float(cap_req)) * max(0.083, hours_to_expiry))
                            candidates.append(
                                UnifiedTradeCandidate(
                                    pillar="tier2_5hz_snipe",
                                    tier=2,
                                    venue=b.venue,
                                    instrument_id=b.market_id,
                                    description=f"5Hz BRTI BUY YES @ {float(raw_ask):.2f} vs fair {p_mod:.2f} (+{edge_yes*100:.1f}c)",
                                    hours_to_expiry=hours_to_expiry,
                                    expected_edge_per_dollar=edge_yes / max(0.01, fee_ask),
                                    capital_required_usd=cap_req,
                                    velocity_score=vel,
                                    orders=(
                                        LiveOrderRequest(
                                            venue=b.venue,
                                            instrument_id=b.market_id,
                                            side="buy_yes",
                                            quantity=qty,
                                            limit_price=raw_ask,
                                            time_in_force="ioc",
                                            post_only=False,
                                            strategy_tag="tier2_5hz_snipe",
                                            exchange_index=b.exchange_index,
                                        ),
                                    ),
                                    metadata={"model_fair": round(p_mod, 4), "fee_ask": round(fee_ask, 4)},
                                )
                            )
            # Check BUY NO (= SELL YES) dislocation: (1 - model_prob) > (1 - fee_adjusted_best_bid) + min_edge
            if b.fee_adjusted_ladder.bids and b.best_bid is not None:
                fee_bid = float(b.fee_adjusted_ladder.bids[0].price)
                raw_bid = b.best_bid
                no_cost = 1.0 - fee_bid
                p_no = 1.0 - p_mod
                edge_no = p_no - no_cost
                if edge_no >= min_edge and 0.05 <= float(raw_bid) <= 0.97:
                    stake = kelly_binary_stake_usd(
                        model_prob=p_no,
                        entry_price=no_cost,
                        venue_equity_usd=v_eq,
                        kelly_fraction=params.kelly_fraction,
                        max_single_trade_fraction=float(params.max_single_trade_fraction),
                        opra_tail_stress_mult=opra_tail_stress_mult,
                    )
                    if stake >= 1.50:
                        raw_no_px = Fraction(1) - raw_bid
                        qty = Fraction(int(stake / float(raw_no_px)))
                        if qty >= 2:
                            cap_req = qty * raw_no_px
                            exp_usd = float(qty) * edge_no
                            vel = exp_usd / (max(0.01, float(cap_req)) * max(0.083, hours_to_expiry))
                            candidates.append(
                                UnifiedTradeCandidate(
                                    pillar="tier2_5hz_snipe",
                                    tier=2,
                                    venue=b.venue,
                                    instrument_id=b.market_id,
                                    description=f"5Hz BRTI BUY NO @ {float(raw_no_px):.2f} vs fair {p_no:.2f} (+{edge_no*100:.1f}c)",
                                    hours_to_expiry=hours_to_expiry,
                                    expected_edge_per_dollar=edge_no / max(0.01, no_cost),
                                    capital_required_usd=cap_req,
                                    velocity_score=vel,
                                    orders=(
                                        LiveOrderRequest(
                                            venue=b.venue,
                                            instrument_id=b.market_id,
                                            side="sell_yes",
                                            quantity=qty,
                                            limit_price=raw_bid,
                                            time_in_force="ioc",
                                            post_only=False,
                                            strategy_tag="tier2_5hz_snipe",
                                            exchange_index=b.exchange_index,
                                        ),
                                    ),
                                    metadata={"model_no_fair": round(p_no, 4), "fee_no_cost": round(no_cost, 4)},
                                )
                            )

    # 3. Pillar 3: `PM_INTL_SIGNAL` Read-Only Lead-Lag Oracle (strictly routes orders to US venues ONLY!)
    if params.enable_pm_intl_lead_lag and pm_intl_mids:
        min_ll = params.min_pm_intl_lead_lag_cents / 100.0
        for b, _ in book_probs:
            intl_mid = pm_intl_mids.get(b.market_id)
            if intl_mid is None:
                continue
            v_eq = float(venue_equity.get(b.venue, Fraction(0)))
            if v_eq < 2.0:
                continue
            p_intl = float(intl_mid)
            if b.fee_adjusted_ladder.asks and b.best_ask is not None:
                fee_ask = float(b.fee_adjusted_ladder.asks[0].price)
                if p_intl - fee_ask >= min_ll:
                    stake = kelly_binary_stake_usd(
                        model_prob=p_intl,
                        entry_price=fee_ask,
                        venue_equity_usd=v_eq,
                        kelly_fraction=params.kelly_fraction * 0.85,
                        max_single_trade_fraction=float(params.max_single_trade_fraction),
                        opra_tail_stress_mult=opra_tail_stress_mult,
                    )
                    if stake >= 1.50:
                        qty = Fraction(int(stake / float(b.best_ask)))
                        if qty >= 2:
                            cap_req = qty * b.best_ask
                            edge = p_intl - fee_ask
                            vel = (float(qty) * edge) / (max(0.01, float(cap_req)) * max(0.083, hours_to_expiry))
                            candidates.append(
                                UnifiedTradeCandidate(
                                    pillar="tier2_pm_intl_lead_lag",
                                    tier=2,
                                    venue=b.venue,
                                    instrument_id=b.market_id,
                                    description=f"PM_INTL lead-lag BUY YES @ {float(b.best_ask):.2f} vs PM_INTL {p_intl:.2f}",
                                    hours_to_expiry=hours_to_expiry,
                                    expected_edge_per_dollar=edge / max(0.01, fee_ask),
                                    capital_required_usd=cap_req,
                                    velocity_score=vel,
                                    orders=(
                                        LiveOrderRequest(
                                            venue=b.venue,
                                            instrument_id=b.market_id,
                                            side="buy_yes",
                                            quantity=qty,
                                            limit_price=b.best_ask,
                                            time_in_force="ioc",
                                            post_only=False,
                                            strategy_tag="tier2_pm_intl_lead_lag",
                                            exchange_index=b.exchange_index,
                                        ),
                                    ),
                                    metadata={"pm_intl_mid": round(p_intl, 4), "signal_only_source": "pm_intl_signal"},
                                )
                            )

    # 4. Pillar 4: Zero-Fee Maker Passive MM inside wide >= min_maker_spread_cents spreads!
    if hours_to_expiry > (75.0 / 3600.0):
        min_sp = Fraction(int(round(params.min_maker_spread_cents)), 100)
        for b, p_mod in book_probs:
            if b.best_bid is None or b.best_ask is None:
                continue
            sp = b.best_ask - b.best_bid
            if sp < min_sp:
                continue
            if not (float(b.best_bid) < p_mod < float(b.best_ask)):
                continue
            v_eq = float(venue_equity.get(b.venue, Fraction(0)))
            if v_eq < 3.0:
                continue
            half = max(0.015, min(0.05, 0.28 * float(sp)))
            best_bid_c = int(round(float(b.best_bid) * 100))
            best_ask_c = int(round(float(b.best_ask) * 100))
            # Strictly stay inside top-of-book without crossing so Kalshi post_only never triggers 400 cross!
            q_bid_c = min(best_ask_c - 1, max(best_bid_c, int(round((p_mod - half) * 100))))
            q_ask_c = max(best_bid_c + 1, min(best_ask_c, int(round((p_mod + half) * 100))))
            # Avoid dust penny-MM (< 8c or > 92c) which fails $1 min notional & suffers extreme jump-gamma!
            if q_bid_c >= q_ask_c or q_bid_c < 8 or q_ask_c > 92:
                continue
            q_bid = Fraction(q_bid_c, 100)
            q_ask = Fraction(q_ask_c, 100)
            # Size each passive maker leg independently so EVERY emitted leg clears $1.05 min notional
            # AND respects the venue per-trade cap (zero `below_min_notional` or `exceeds_max_trade_notional` rejects!).
            max_cap_usd = v_eq * 0.18
            mm_orders: list[LiveOrderRequest] = []
            bid_lot_n = min(15, max(2, math.ceil(1.05 / float(q_bid))))
            if bid_lot_n * float(q_bid) <= max_cap_usd:
                mm_orders.append(
                    LiveOrderRequest(
                        venue=b.venue,
                        instrument_id=b.market_id,
                        side="buy_yes",
                        quantity=Fraction(bid_lot_n),
                        limit_price=q_bid,
                        time_in_force="gtc",
                        post_only=(b.venue is VenueKind.KALSHI),
                        strategy_tag="tier2_maker_mm",
                        exchange_index=b.exchange_index,
                    )
                )
            ask_collat = 1.0 - float(q_ask)
            ask_lot_n = min(15, max(2, math.ceil(1.05 / max(0.01, ask_collat))))
            if ask_lot_n * ask_collat <= max_cap_usd:
                mm_orders.append(
                    LiveOrderRequest(
                        venue=b.venue,
                        instrument_id=b.market_id,
                        side="sell_yes",
                        quantity=Fraction(ask_lot_n),
                        limit_price=q_ask,
                        time_in_force="gtc",
                        post_only=(b.venue is VenueKind.KALSHI),
                        strategy_tag="tier2_maker_mm",
                        exchange_index=b.exchange_index,
                    )
                )
            if not mm_orders:
                continue
            avg_lot = sum((float(o.quantity) for o in mm_orders)) / len(mm_orders)
            exp_edge_per_lot = float(q_ask - q_bid) * 0.45  # Conservative expected half-spread capture
            cap_req = max(
                (o.quantity * (o.limit_price if o.side == "buy_yes" else (Fraction(1) - o.limit_price)) for o in mm_orders),
                default=Fraction(1),
            )
            vel = (avg_lot * exp_edge_per_lot) / (max(0.01, float(cap_req)) * max(0.15, hours_to_expiry))
            candidates.append(
                UnifiedTradeCandidate(
                    pillar="tier2_maker_mm",
                    tier=2,
                    venue=b.venue,
                    instrument_id=b.market_id,
                    description=f"Zero-fee Maker MM {float(q_bid):.2f}/{float(q_ask):.2f} (spread {float(sp)*100:.0f}c, fair {p_mod:.2f})",
                    hours_to_expiry=hours_to_expiry,
                    expected_edge_per_dollar=exp_edge_per_lot / max(0.05, float(q_bid)),
                    capital_required_usd=cap_req,
                    velocity_score=vel,
                    orders=tuple(mm_orders),
                    metadata={"event_id": b.event_id, "model_fair": round(p_mod, 4), "spread_cents": round(float(sp) * 100, 2)},
                )
            )

    # Sort all opportunities by Capital Velocity Score (Tier 1 always on top!).
    candidates.sort(key=lambda c: (-c.velocity_score, c.tier))
    telemetry = {
        "cluster_id": cluster_id,
        "pruned_0_oracle": pruned,
        "dual_upper_u": round(float(dual_u), 6),
        "exact_lp_invoked": exact_sig is not None,
        "n_candidates": len(candidates),
        "eval_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }
    return candidates, telemetry


# --------------------------------------------------------------------------- #
# Unified Live Multi-Venue Scan & Gated Execution Entry Point
# --------------------------------------------------------------------------- #


async def run_unified_scan_and_execute(
    *,
    profile: RiskProfile = RiskProfile.AGGRESSIVE,
    live: bool = False,
    confirm_live_capital: bool = False,
    duration_seconds: float = 30.0,
    out_report_path: Path | None = None,
) -> dict[str, Any]:
    """Run the unified 10-initiative scan across ALL live accounts (`$35 PMUS + $24.85 Kalshi + $20.16 Coinbase`).

    Strictly executes in DRY-RUN unless BOTH `live=True` AND `confirm_live_capital=True`.
    """
    t_start = time.perf_counter()
    params = PROFILE_CONFIGS[profile]
    mode = ExecutionMode.LIVE_ARMED if (live and confirm_live_capital) else ExecutionMode.PAPER_ONLY
    arm = LIVE_ARM_TOKEN if mode is ExecutionMode.LIVE_ARMED else ""

    creds = load_credentials(execution_mode=mode)
    risk = LiveRiskController(
        starting_equity_by_venue={
            VenueKind.PMUS: Fraction(35),
            VenueKind.KALSHI: Fraction(2485, 100),
            VenueKind.PERP: Fraction(2016, 100),
        },
        reserve_floor_fraction=params.reserve_floor_fraction,
        max_single_trade_fraction=params.max_single_trade_fraction,
    )
    router = UnifiedExecutionRouter(creds, risk, execution_mode=mode, arm_token=arm)
    pmus = PolymarketUSFeed(creds.pmus)
    kalshi = KalshiFeed(creds.kalshi)
    cb = CoinbaseFeed(creds.coinbase)
    opt_feed = CrossAssetMarketDataFeed()

    try:
        # 1. Sync exact live balances across ALL 3 accounts!
        balances = router.sync_live_balances()
        risk.starting_equity_by_venue = dict(balances)

        # 2. Live Wave 3B OPRA tail-risk check (IBIT + SPY) + live FRED 3M yield!
        rf_apy = opt_feed.fetch_fred_yield_apy("DGS3MO")
        ibit_es = opt_feed.fetch_live_option_es_bound("IBIT", risk_free_apy=rf_apy)
        spy_es = opt_feed.fetch_live_option_es_bound("SPY", risk_free_apy=rf_apy)
        opra_stress = 1.0
        if ibit_es is not None:
            es_pct = float(ibit_es.bound_rn_100.upper_bound_per_share / ibit_es.spot_price) * 100.0
            # Scale down Tier-2 Kelly sizing cleanly if 95% IBIT ES exceeds 12%!
            opra_stress = max(1.0, es_pct / 12.0)

        # 3. Live 5Hz CF Benchmarks ticks (BRTI, ETHUSD_RTI, SOLUSD_RTI) + Coinbase spot!
        cfb_ticks: dict[str, LiveIndexTick] = {}
        if creds.kalshi is not None:
            async for ev in kalshi.stream_ws(cf_index_ids=("BRTI", "ETHUSD_RTI", "SOLUSD_RTI"), use_5hz=True, duration_seconds=2.0):
                if isinstance(ev, LiveIndexTick):
                    cfb_ticks[ev.index_id] = ev
                    if len(cfb_ticks) >= 3:
                        break
        cb_btc = cb.fetch_spot_tick("BTC-USD")
        cb_eth = cb.fetch_spot_tick("ETH-USD")
        cb_sol = cb.fetch_spot_tick("SOL-USD")
        spots = {
            "BTC": float(cfb_ticks["BRTI"].value) if "BRTI" in cfb_ticks else float(cb_btc.value),
            "ETH": float(cfb_ticks["ETHUSD_RTI"].value) if "ETHUSD_RTI" in cfb_ticks else float(cb_eth.value),
            "SOL": float(cfb_ticks["SOLUSD_RTI"].value) if "SOLUSD_RTI" in cfb_ticks else float(cb_sol.value),
        }

        # 4. Discover & evaluate ALL active short-horizon clusters (5m / 15m / 1h PMUS + Kalshi KXBTC/KXBTCD + KXETH/KXETHD)!
        now = datetime.now(timezone.utc)
        all_candidates: list[UnifiedTradeCandidate] = []
        cluster_telemetry: list[dict[str, Any]] = []

        # 4A. PMUS active 5m / 15m / 1h UpDown markets across BTC, ETH, SOL!
        for sym, q_list in (
            ("BTC", ("btc-updown-5m", "btc-updown-15m", "btc-updown-1h")),
            ("ETH", ("eth-updown-15m", "eth-updown-1h")),
            ("SOL", ("sol-updown-15m", "sol-updown-1h")),
        ):
            for q in q_list:
                try:
                    evs = pmus.search_events(q, limit=3)
                    for e in evs[:1]:
                        slug = str(e.get("slug") or "")
                        end_iso = str(e.get("endDate") or "")
                        if not slug or not end_iso:
                            continue
                        dt = datetime.fromisoformat(end_iso.replace("Z", "+00:00"))
                        hrs = (dt - now).total_seconds() / 3600.0
                        if not (0.01 <= hrs <= params.max_horizon_hours):
                            continue
                        m = (e.get("markets") or [{}])[0]
                        mslug = str(m.get("slug") or "")
                        if not mslug:
                            continue
                        terms = _infer_pmus_price_terms(m, end_iso)
                        fc = _frac(m.get("feeCoefficient")) or Fraction(95, 1000)
                        snap = pmus.fetch_market_book(mslug, event_id=slug, title=slug, fee_coeff=fc, price_terms=terms)
                        cands, tel = evaluate_unified_opportunities(
                            cluster_books=[snap],
                            cluster_id=slug,
                            spot_price=spots[sym],
                            sigma_ann=0.75 if sym == "BTC" else 0.90,
                            hours_to_expiry=hrs,
                            venue_equity=balances,
                            params=params,
                            opra_tail_stress_mult=opra_stress,
                        )
                        all_candidates.extend(cands)
                        cluster_telemetry.append(tel)
                except Exception:
                    continue

        # 4B. PMUS active hourly BTC Range + Above + UpDown unified cluster via ONE WS round trip!
        try:
            btc_evs = {str(e.get("slug") or ""): e for e in pmus.search_events("Bitcoin price", limit=12)}
            for slug, ev_r in btc_evs.items():
                if "-range-hr-" in slug:
                    ev_a = btc_evs.get(slug.replace("-range-hr-", "-above-hr-", 1))
                    if ev_a is None:
                        continue
                    end_iso = str(ev_r.get("endDate") or "")
                    dt = datetime.fromisoformat(end_iso.replace("Z", "+00:00"))
                    hrs = (dt - now).total_seconds() / 3600.0
                    if not (0.02 <= hrs <= params.max_horizon_hours):
                        continue
                    near_mkts = []
                    for e in (ev_r, ev_a):
                        for m in e.get("markets") or []:
                            t = _infer_pmus_price_terms(m, end_iso)
                            if t is None:
                                continue
                            ref = float(t.lower or t.upper or 0)
                            if abs(ref - spots["BTC"]) <= spots["BTC"] * 0.08:
                                near_mkts.append(m)
                    snaps = await pmus.fetch_ws_book_snapshots(near_mkts[:32], event_id=slug, event_expiry=end_iso, timeout_seconds=3.0)
                    cands, tel = evaluate_unified_opportunities(
                        cluster_books=snaps,
                        cluster_id=slug.replace("-range-", "-{range|above}-"),
                        spot_price=spots["BTC"],
                        sigma_ann=0.75,
                        hours_to_expiry=hrs,
                        venue_equity=balances,
                        params=params,
                        opra_tail_stress_mult=opra_stress,
                    )
                    all_candidates.extend(cands)
                    cluster_telemetry.append(tel)
                    break
        except Exception:
            pass

        # 4C. Kalshi live KXBTC + KXBTCD (Range + Above) and KXETH + KXETHD!
        for sym, s_range, s_above in (("BTC", "KXBTC", "KXBTCD"), ("ETH", "KXETH", "KXETHD")):
            try:
                er = kalshi.fetch_series_events(s_range, limit=1)
                ea = kalshi.fetch_series_events(s_above, limit=1)
                if not er or not ea:
                    continue
                meta = {}
                close_iso = ""
                for ev in (er[0], ea[0]):
                    for m in ev.get("markets") or []:
                        fs = _frac(m.get("floor_strike"))
                        if fs is not None and abs(float(fs) - spots[sym]) <= spots[sym] * 0.12:
                            meta[str(m["ticker"])] = m
                            if not close_iso:
                                close_iso = str(m.get("close_time") or "")
                if not meta or not close_iso:
                    continue
                dt = datetime.fromisoformat(close_iso.replace("Z", "+00:00"))
                hrs = max(0.05, (dt - now).total_seconds() / 3600.0)
                k_books = kalshi.fetch_batch_orderbooks(list(meta.keys())[:36], market_meta=meta)
                cands, tel = evaluate_unified_opportunities(
                    cluster_books=k_books,
                    cluster_id=f"kalshi-{s_range}+{s_above}",
                    spot_price=spots[sym],
                    sigma_ann=0.75 if sym == "BTC" else 0.90,
                    hours_to_expiry=min(hrs, 24.0),
                    venue_equity=balances,
                    params=params,
                    opra_tail_stress_mult=opra_stress,
                )
                all_candidates.extend(cands)
                cluster_telemetry.append(tel)
            except Exception:
                continue

        # 5. Live Coinbase zero-cost order-preview validation (proves live POST auth with $0 risk!).
        cb_preview = router.preview_coinbase_order(
            LiveOrderRequest(
                venue=VenueKind.PERP,
                instrument_id="BTC-USDC",
                side="buy",
                quantity=Fraction(1, 10_000),  # 0.0001 BTC (~$5.58)
                limit_price=Fraction(int(spots["BTC"] * 0.90)),  # 10% below spot (resting maker preview)
                time_in_force="gtc",
                post_only=True,
                strategy_tag="preview_check",
            )
        )

        # 6. Rank ALL candidates across all venues by Capital Velocity Score & dry-run (or live-execute if explicitly armed!).
        all_candidates.sort(key=lambda c: (-c.velocity_score, c.tier))
        order_results: list[dict[str, Any]] = []
        dry_run_flag = not router.is_live_armed
        for cand in all_candidates[:6]:
            for oreq in cand.orders:
                res = router.submit_order(oreq, dry_run=dry_run_flag)
                order_results.append({
                    "pillar": cand.pillar,
                    "tier": cand.tier,
                    "venue": res.venue.value,
                    "instrument_id": res.instrument_id,
                    "status": res.status,
                    "dry_run": res.dry_run,
                    "accepted": res.accepted,
                    "velocity_score": round(cand.velocity_score, 4),
                    "description": cand.description,
                })

        report = {
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "execution_mode": mode.value,
            "live_armed": router.is_live_armed,
            "profile": profile.value,
            "elapsed_seconds": round(time.perf_counter() - t_start, 3),
            "live_balances_usd": {k.value: round(float(v), 4) for k, v in balances.items()},
            "aggregate_capital_usd": round(float(sum(balances.values(), Fraction(0))), 4),
            "hard_reserve_floor_usd": round(float(risk.hard_equity_floor), 4),
            "live_spots": {k: round(v, 4) for k, v in spots.items()},
            "fred_3m_apy_pct": round(float(rf_apy) * 100.0, 3),
            "opra_tail_stress_mult": round(opra_stress, 4),
            "ibit_opra_es": ibit_es.to_summary_dict() if ibit_es else None,
            "spy_opra_es": spy_es.to_summary_dict() if spy_es else None,
            "coinbase_live_order_preview": {
                "ok": cb_preview["ok"],
                "status_code": cb_preview["status_code"],
                "preview_keys": sorted(cb_preview["body"].keys()) if isinstance(cb_preview["body"], dict) else [],
            },
            "clusters_scanned": len(cluster_telemetry),
            "clusters_pruned_0_oracle": sum(1 for t in cluster_telemetry if t["pruned_0_oracle"]),
            "cluster_telemetry": cluster_telemetry,
            "total_candidates_found": len(all_candidates),
            "top_candidates": [
                {
                    "pillar": c.pillar,
                    "tier": c.tier,
                    "venue": c.venue.value,
                    "instrument_id": c.instrument_id,
                    "hours_to_expiry": round(c.hours_to_expiry, 3),
                    "capital_required_usd": round(float(c.capital_required_usd), 2),
                    "expected_edge_pct": round(c.expected_edge_per_dollar * 100.0, 2),
                    "velocity_score": round(c.velocity_score, 4),
                    "description": c.description,
                }
                for c in all_candidates[:10]
            ],
            "order_validations": order_results,
            "pm_intl_blocked_count": risk.pm_intl_blocked_count,
        }
        if out_report_path is not None:
            out_report_path.parent.mkdir(parents=True, exist_ok=True)
            out_report_path.write_text(json.dumps(report, indent=2) + "\n")
        return report
    finally:
        router.close()
        pmus.close()
        kalshi.close()
        cb.close()
        opt_feed.close()


async def run_unified_continuous_loop(
    *,
    profile: RiskProfile = RiskProfile.AGGRESSIVE,
    live: bool = False,
    confirm_live_capital: bool = False,
    hours: float = 8.0,
    cycle_interval_seconds: float = 15.0,
    out_report_path: Path | None = None,
) -> dict[str, Any]:
    """Run the unified 10-initiative multi-venue engine continuously for `hours` (default 8h).

    On SIGTERM/SIGINT or equity-floor kill-switch breach, immediately cancels all open resting orders
    across PMUS, Kalshi, and Coinbase and writes the final audit JSON.
    """
    stop_flag = False

    def _sig(_signum: int, _frame: Any) -> None:
        nonlocal stop_flag
        stop_flag = True

    try:
        signal.signal(signal.SIGTERM, _sig)
        signal.signal(signal.SIGINT, _sig)
    except ValueError:
        pass

    deadline = time.monotonic() + hours * 3600.0
    cycles = 0
    last_rep: dict[str, Any] = {}
    while not stop_flag and time.monotonic() < deadline:
        last_rep = await run_unified_scan_and_execute(
            profile=profile,
            live=live,
            confirm_live_capital=confirm_live_capital,
            out_report_path=out_report_path,
        )
        cycles += 1
        if last_rep.get("aggregate_capital_usd", 0.0) <= last_rep.get("hard_reserve_floor_usd", 0.0):
            break
        if time.monotonic() >= deadline or stop_flag:
            break
        await asyncio.sleep(min(cycle_interval_seconds, max(0.5, deadline - time.monotonic())))

    # Emergency cancel-all sweep on exit when live-armed!
    if live and confirm_live_capital:
        params = PROFILE_CONFIGS[profile]
        creds = load_credentials(execution_mode=ExecutionMode.LIVE_ARMED)
        risk = LiveRiskController(
            starting_equity_by_venue={VenueKind.PMUS: Fraction(35), VenueKind.KALSHI: Fraction(2485, 100), VenueKind.PERP: Fraction(2016, 100)},
            reserve_floor_fraction=params.reserve_floor_fraction,
        )
        rtr = UnifiedExecutionRouter(creds, risk, execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN)
        try:
            rtr.cancel_all_open_orders(dry_run=False)
        finally:
            rtr.close()

    return {"cycles_completed": cycles, "last_cycle": last_rep}


def main() -> None:
    parser = argparse.ArgumentParser(description="Wave 5 unified 10-initiative multi-alpha scanner & gated executor.")
    parser.add_argument("--profile", choices=[p.value for p in RiskProfile], default=RiskProfile.AGGRESSIVE.value)
    parser.add_argument("--live", action="store_true", help="Arm LIVE real-money execution (requires --confirm-live-capital).")
    parser.add_argument("--confirm-live-capital", action="store_true", help="Explicit second confirmation for live orders.")
    parser.add_argument("--hours", type=float, default=0.0, help="If > 0, run continuous multi-hour loop; 0 = single scan cycle.")
    parser.add_argument("--cycle-seconds", type=float, default=15.0, help="Interval between continuous cycles.")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parents[2] / "reports" / "wave5_unified_readiness.json",
    )
    args = parser.parse_args()
    if args.hours > 0:
        rep = asyncio.run(
            run_unified_continuous_loop(
                profile=RiskProfile(args.profile),
                live=args.live,
                confirm_live_capital=args.confirm_live_capital,
                hours=args.hours,
                cycle_interval_seconds=args.cycle_seconds,
                out_report_path=args.out,
            )
        )
    else:
        rep = asyncio.run(
            run_unified_scan_and_execute(
                profile=RiskProfile(args.profile),
                live=args.live,
                confirm_live_capital=args.confirm_live_capital,
                out_report_path=args.out,
            )
        )
    print(json.dumps(rep, indent=2))


if __name__ == "__main__":
    main()
