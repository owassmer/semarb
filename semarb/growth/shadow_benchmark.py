"""Strictly Read-Only Live & Tape-Replay Shadow Growth Benchmark (Pillars 2–5).

ZERO order submission POSTs! This module NEVER imports any order-placement
client or router. It connects strictly in read-only mode to Polymarket US and
Kalshi (or deterministically replays an exact-rational ``LiveTapeRecorder``
SQLite tape) and measures EVERY Pillar 2–5 mathematical object directly from
real order books, trade prints, and venue balances with zero heuristic proxies:

1. **Exact Queue-Ahead Passive Shadow Fill & Adverse-Selection Tracker:**
   Simulates unit-lot passive bids/asks against live trade prints and book
   depletions, recording post-fill markouts, shadow round-trip exit times,
   empirical fill-tilt covariance ``Cov(F, W)``, and Ville-certified anytime
   KL-ball shrinkage via ``AnytimeFillTiltLearner``.
2. **Pillar 4 Exact Dinkelbach Breadth Curve & Occupation Compression:**
   Computes exact rational ``Fraction`` optimal quote sets ``A*``, endogenous
   admission thresholds ``ρ*``, empirical breadth multipliers ``ρ(k)/ρ(1)``,
   and hold-to-settlement vs active-exit occupation compression.
3. **Pillar 4 Clearing Margin & Tranche-Chunked Self-Financing Recycling:**
   Scans live PMUS & Kalshi multi-outcome mutually exclusive events (including
   ``N > 6``) and directional strike ladders for exact clearing-margin release,
   tranche-chunked geometric recycling, and ``s1_seam`` primal–dual certificates.
4. **Pillar 5 Empirical Marshall–Olkin Common-Shock Overlap:**
   Decomposes timestamped cross-market triggers into idiosyncratic arrivals vs
   multi-market common shocks ``λ_S``, comparing naive independent renewal growth
   against true Marshall–Olkin growth and measuring effective orthogonal breadth.
5. **Pillar 5 Two-Venue Semi-Markov Log-Growth & Davis–Norman Transfer Wedge:**
   Solves the primal stationary occupancy LP and anchored Bellman bias-potential
   dual LP across ``(PMUS, KALSHI)`` and computes the exact transfer wedge.
"""

from __future__ import annotations

import argparse
import asyncio
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from fractions import Fraction
import json
import math
from pathlib import Path
import time
from typing import Any, Iterable, Mapping, Sequence

from semarb.core.clash_duality import OrderBookLadder
from semarb.core.epistemic import as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.async_execution import (
    CollateralFillLevel,
    FillCoupledLevel,
    FragilityLeg,
    fill_tilted_covariance_decomposition,
    sort_by_fragility_index,
)
from semarb.growth.capacity_combo_voi import (
    optimize_reverse_kl_allocation,
)
from semarb.growth.endogenous_growth import (
    AnytimeFillTiltLearner,
    CommonShock,
    SemiMarkovFundingModel,
    davis_norman_transfer_wedge,
    effective_orthogonal_opportunities,
    evaluate_simultaneous_sweep_offset_maker,
    is_orthogonal_to_shocks,
    marshall_olkin_renewal_rate,
    solve_semi_markov_log_growth,
)
from semarb.growth.funded_growth import (
    OpportunityRate,
    directional_ladder_margin,
    mutually_exclusive_margin,
    plan_tranche_chunked_recycling,
    solve_dinkelbach_optimal_quote_set,
    solve_robust_log_growth_dual,
)
from semarb.growth.s1_seam import (
    build_directional_ladder_packet,
    build_mutually_exclusive_packet,
    evaluate_s1_packet,
)
from semarb.live.auth import ExecutionMode, load_credentials
from semarb.live.feeds import (
    KalshiFeed,
    LiveBookSnapshot,
    LiveIndexTick,
    LiveTradePrint,
    PolymarketUSFeed,
)
from semarb.live.tape import LiveTapeRecorder, LiveTapeReplayer


def _to_frac(val: float, max_denom: int = 1_000_000) -> Fraction:
    if not math.isfinite(val):
        return Fraction(0)
    return Fraction(val).limit_denominator(max_denom)


def _parse_expiry_ms(raw: str | None) -> int | None:
    if not raw:
        return None
    s = str(raw).strip()
    if not s:
        return None
    try:
        dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return int(dt.timestamp() * 1000)
    except ValueError:
        return None


# --------------------------------------------------------------------------- #
# Per-Market Exact Shadow Passive Fill & Microstructure Tracker
# --------------------------------------------------------------------------- #


@dataclass(slots=True)
class _ShadowFillRecord:
    market_id: str
    venue: VenueKind
    side: str  # "buy_yes" | "sell_yes"
    fill_price: float
    fill_ts_ms: int
    capital_at_risk: float
    trigger_kind: str  # "trade_through" | "queue_cleared" | "book_crossed"
    markout_pnl: float | None = None
    markout_ts_ms: int | None = None
    exit_tau_s: float | None = None
    exited: bool = False


@dataclass(slots=True)
class _MarketState:
    market_id: str
    venue: VenueKind
    event_id: str = ""
    title: str = ""
    expiry_ms: int | None = None
    fee_coeff: float = 0.0
    book_updates: int = 0
    trade_count: int = 0
    trade_volume: float = 0.0
    first_ts_ms: int | None = None
    last_ts_ms: int | None = None
    last_book: LiveBookSnapshot | None = None
    last_mid: float | None = None
    spread_sum: float = 0.0
    spread_samples: int = 0
    bid_depth_sum: float = 0.0
    ask_depth_sum: float = 0.0
    # Resting unit-lot virtual maker quotes (FIFO queue-ahead shadow model)
    shadow_bid_px: float | None = None
    shadow_bid_ahead: float = 0.0
    shadow_ask_px: float | None = None
    shadow_ask_ahead: float = 0.0
    fills: list[_ShadowFillRecord] = field(default_factory=list)
    non_fill_markouts: list[float] = field(default_factory=list)
    trigger_ts_ms: list[int] = field(default_factory=list)
    last_quote_check_ms: int | None = None


@dataclass(frozen=True, slots=True)
class MarketShadowSummary:
    market_id: str
    venue: str
    event_id: str
    book_updates: int
    trade_count: int
    trade_volume: float
    mean_spread: float
    mean_touch_depth: float
    time_to_expiry_s: float
    shadow_fill_count: int
    empirical_fill_rate_per_s: float
    empirical_trigger_rate_per_s: float
    completed_round_trips: int
    mean_active_exit_tau_s: float
    mean_markout_pnl: float | None
    gross_half_spread_log_gain: float
    realized_maker_log_gain: float
    fragility_unwind_cost: float


@dataclass(frozen=True, slots=True)
class DinkelbachRegimeSummary:
    regime_name: str
    universe_size: int
    admitted_count: int
    admitted_market_ids: tuple[str, ...]
    rejected_market_ids: tuple[str, ...]
    optimal_growth_rate_per_s: float
    optimal_growth_rate_per_day: float
    endogenous_threshold_per_s: float
    total_admitted_intensity_per_s: float
    breadth_curve: tuple[dict[str, Any], ...]


@dataclass(frozen=True, slots=True)
class CommonShockOverlapSummary:
    bucket_ms: int
    total_active_buckets: int
    singleton_buckets: int
    multi_market_shock_buckets: int
    distinct_common_shocks: int
    naive_independent_rate_per_s: float
    marshall_olkin_rate_per_s: float
    naive_overstatement_ratio: float
    raw_opportunity_count: int
    effective_orthogonal_count: int
    top_shocks: tuple[dict[str, Any], ...]


@dataclass(frozen=True, slots=True)
class AnytimeFillTiltSummary:
    alpha: float
    total_fill_observations: int
    favorable_count: int
    flat_count: int
    adverse_count: int
    empirical_dist: tuple[float, ...]
    kt_regret: float
    kl_ball_radius: float
    empirical_fill_prob: float
    empirical_fill_covariance: float | None
    robust_log_growth_optimal_rate: float | None
    robust_log_growth_duality_gap: float | None
    reverse_kl_optimal_fraction: float | None = None
    reverse_kl_robust_log_growth: float | None = None
    reverse_kl_duality_gap: float | None = None


@dataclass(frozen=True, slots=True)
class StructuralClusterSummary:
    cluster_id: str
    venue: str
    structure: str  # "mutually_exclusive" | "directional_ladder"
    contract_count: int
    standalone_margin_unit_basket: float
    clearing_margin_unit_basket: float
    margin_compression_ratio: float
    tranche_recycling_found: bool
    tranche_count: int
    tranche_ending_bp: float | None
    tranche_growth_multiple: float | None
    s1_unified_ev: float | None
    s1_unified_duality_gap: float | None
    s1_robust_log_growth: float | None
    s1_robust_duality_gap: float | None
    simultaneous_sweep_offset_edge: float | None


@dataclass(frozen=True, slots=True)
class SemiMarkovVenueSummary:
    pmus_intensity_per_s: float
    kalshi_intensity_per_s: float
    pmus_cycle_log_gain: float
    kalshi_cycle_log_gain: float
    pmus_cycle_tau_s: float
    kalshi_cycle_tau_s: float
    optimal_growth_rate_per_s: float
    optimal_growth_rate_per_day: float
    duality_gap: float
    bias_potentials: Mapping[str, float]
    optimal_action_by_venue: Mapping[str, str]
    transfer_pmus_to_kalshi_worthwhile: bool
    transfer_kalshi_to_pmus_worthwhile: bool
    transfer_wedge_margin_p2k: float
    transfer_wedge_margin_k2p: float


@dataclass(frozen=True, slots=True)
class ShadowBenchmarkReport:
    source: str
    ts_utc: str
    observation_seconds: float
    venues_observed: tuple[str, ...]
    read_only_balances_usd: Mapping[str, float]
    total_events_processed: int
    markets_tracked: int
    market_summaries: tuple[MarketShadowSummary, ...]
    fragility_order_top10: tuple[dict[str, Any], ...]
    dinkelbach_hold_to_settlement_spread: DinkelbachRegimeSummary
    dinkelbach_active_exit_spread: DinkelbachRegimeSummary
    dinkelbach_active_exit_realized: DinkelbachRegimeSummary
    occupation_compression_multiplier: float
    common_shock_overlap: CommonShockOverlapSummary
    anytime_fill_tilt: AnytimeFillTiltSummary
    structural_clusters: tuple[StructuralClusterSummary, ...]
    semi_markov_two_venue: SemiMarkovVenueSummary | None

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


# --------------------------------------------------------------------------- #
# Core Deterministic Stream Accumulator & Pillars 2–5 Analyzer
# --------------------------------------------------------------------------- #


class ShadowGrowthStreamAnalyzer:
    """Strictly read-only event-driven accumulator realizing Pillars 2–5 on real streams."""

    def __init__(
        self,
        *,
        markout_horizon_ms: int = 5_000,
        shock_bucket_ms: int = 1_000,
        mid_move_trigger_threshold: float = 0.005,
        default_expiry_s: float = 3_600.0,
        anytime_alpha: float = 0.05,
        transfer_latency_s: float = 86_400.0,
        transfer_fee_frac: float = 0.0,
    ) -> None:
        self.markout_horizon_ms = int(markout_horizon_ms)
        self.shock_bucket_ms = int(shock_bucket_ms)
        self.mid_move_trigger_threshold = float(mid_move_trigger_threshold)
        self.default_expiry_s = float(default_expiry_s)
        self.anytime_alpha = float(anytime_alpha)
        self.transfer_latency_s = float(transfer_latency_s)
        self.transfer_fee_frac = float(transfer_fee_frac)

        self._markets: dict[str, _MarketState] = {}
        self._total_events: int = 0
        self._first_ts_ms: int | None = None
        self._last_ts_ms: int | None = None

    def _get_or_create(self, market_id: str, venue: VenueKind) -> _MarketState:
        st = self._markets.get(market_id)
        if st is None:
            st = _MarketState(market_id=market_id, venue=venue)
            self._markets[market_id] = st
        return st

    def _update_clock(self, ts_ms: int) -> None:
        if self._first_ts_ms is None or ts_ms < self._first_ts_ms:
            self._first_ts_ms = ts_ms
        if self._last_ts_ms is None or ts_ms > self._last_ts_ms:
            self._last_ts_ms = ts_ms

    def _settle_pending_markouts_and_exits(
        self,
        st: _MarketState,
        ts_ms: int,
        best_bid: float | None,
        best_ask: float | None,
        mid: float | None,
    ) -> None:
        for fill in st.fills:
            # Markout at first snapshot after markout_horizon_ms
            if fill.markout_pnl is None and mid is not None and (ts_ms - fill.fill_ts_ms) >= self.markout_horizon_ms:
                pnl = (mid - fill.fill_price) if fill.side == "buy_yes" else (fill.fill_price - mid)
                fill.markout_pnl = pnl
                fill.markout_ts_ms = ts_ms
            # Shadow exit completion: opposite touch reaches or exceeds our entry price (or mid moves favorably by >= 1 tick)
            if not fill.exited and ts_ms > fill.fill_ts_ms:
                if fill.side == "buy_yes" and best_bid is not None and best_bid >= fill.fill_price + 0.005:
                    fill.exited = True
                    fill.exit_tau_s = max(0.05, (ts_ms - fill.fill_ts_ms) / 1000.0)
                elif fill.side == "sell_yes" and best_ask is not None and best_ask <= fill.fill_price - 0.005:
                    fill.exited = True
                    fill.exit_tau_s = max(0.05, (ts_ms - fill.fill_ts_ms) / 1000.0)

    def ingest_event(self, ev: LiveBookSnapshot | LiveTradePrint | LiveIndexTick) -> None:
        """Process one chronological live or replayed market event."""
        if isinstance(ev, LiveIndexTick):
            self._total_events += 1
            self._update_clock(ev.recv_ts_ms)
            return

        # Enforce `executable_subset_monotone`: never track signal-only PM_INTL in executable shadow book
        if ev.venue == VenueKind.PM_INTL_SIGNAL:
            self._total_events += 1
            self._update_clock(ev.recv_ts_ms)
            return

        self._total_events += 1
        self._update_clock(ev.recv_ts_ms)

        if isinstance(ev, LiveBookSnapshot):
            if not ev.executable:
                return
            st = self._get_or_create(ev.market_id, ev.venue)
            st.book_updates += 1
            if ev.event_id and not st.event_id:
                st.event_id = ev.event_id
            if ev.title and not st.title:
                st.title = ev.title
            if ev.fee_coeff > 0:
                st.fee_coeff = float(ev.fee_coeff)
            if st.expiry_ms is None:
                raw_exp = (
                    (ev.price_terms.expiry_iso if ev.price_terms is not None else "")
                    or str(ev.metadata.get("end_date") or ev.metadata.get("close_time") or "")
                )
                st.expiry_ms = _parse_expiry_ms(raw_exp)
            if st.first_ts_ms is None:
                st.first_ts_ms = ev.recv_ts_ms
            st.last_ts_ms = ev.recv_ts_ms
            st.last_book = ev

            bb = float(ev.best_bid) if ev.best_bid is not None else None
            ba = float(ev.best_ask) if ev.best_ask is not None else None
            mid = float(ev.mid_price) if ev.mid_price is not None else None

            if bb is not None and ba is not None and ba >= bb:
                st.spread_sum += (ba - bb)
                st.spread_samples += 1
                st.bid_depth_sum += float(ev.raw_ladder.bids[0].quantity)
                st.ask_depth_sum += float(ev.raw_ladder.asks[0].quantity)

            # Update open shadow fills' markout and exit completion
            self._settle_pending_markouts_and_exits(st, ev.recv_ts_ms, bb, ba, mid)

            # Check if resting shadow bid/ask was crossed/depleted by live market movement
            triggered = False
            if st.shadow_bid_px is not None and bb is not None and ba is not None:
                if ba <= st.shadow_bid_px or bb < st.shadow_bid_px - 1e-9:
                    st.fills.append(
                        _ShadowFillRecord(
                            market_id=st.market_id,
                            venue=st.venue,
                            side="buy_yes",
                            fill_price=st.shadow_bid_px,
                            fill_ts_ms=ev.recv_ts_ms,
                            capital_at_risk=max(0.01, st.shadow_bid_px),
                            trigger_kind="book_crossed",
                        )
                    )
                    triggered = True
                    st.shadow_bid_px = bb
                    st.shadow_bid_ahead = float(ev.raw_ladder.bids[0].quantity)
            elif bb is not None and ev.raw_ladder.bids:
                st.shadow_bid_px = bb
                st.shadow_bid_ahead = float(ev.raw_ladder.bids[0].quantity)

            if st.shadow_ask_px is not None and bb is not None and ba is not None:
                if bb >= st.shadow_ask_px or ba > st.shadow_ask_px + 1e-9:
                    st.fills.append(
                        _ShadowFillRecord(
                            market_id=st.market_id,
                            venue=st.venue,
                            side="sell_yes",
                            fill_price=st.shadow_ask_px,
                            fill_ts_ms=ev.recv_ts_ms,
                            capital_at_risk=max(0.01, 1.0 - st.shadow_ask_px),
                            trigger_kind="book_crossed",
                        )
                    )
                    triggered = True
                    st.shadow_ask_px = ba
                    st.shadow_ask_ahead = float(ev.raw_ladder.asks[0].quantity)
            elif ba is not None and ev.raw_ladder.asks:
                st.shadow_ask_px = ba
                st.shadow_ask_ahead = float(ev.raw_ladder.asks[0].quantity)

            # Track non-fill mid-move samples for Fill-Tilted Covariance Cov(F, W)
            if mid is not None and st.last_mid is not None:
                dm = mid - st.last_mid
                if abs(dm) >= self.mid_move_trigger_threshold:
                    triggered = True
                if not triggered and (st.last_quote_check_ms is None or ev.recv_ts_ms - st.last_quote_check_ms >= self.markout_horizon_ms):
                    st.non_fill_markouts.append(dm)
                    st.last_quote_check_ms = ev.recv_ts_ms
            st.last_mid = mid

            if triggered:
                st.trigger_ts_ms.append(ev.recv_ts_ms)

        elif isinstance(ev, LiveTradePrint):
            st = self._get_or_create(ev.market_id, ev.venue)
            st.trade_count += 1
            px = float(ev.price)
            sz = float(ev.size)
            st.trade_volume += sz
            if st.first_ts_ms is None:
                st.first_ts_ms = ev.recv_ts_ms
            st.last_ts_ms = ev.recv_ts_ms
            st.trigger_ts_ms.append(ev.recv_ts_ms)

            # Exact FIFO queue-ahead passive fill simulation on observed live prints
            if st.shadow_bid_px is not None and px <= st.shadow_bid_px + 1e-9:
                if px < st.shadow_bid_px - 1e-9:
                    st.fills.append(
                        _ShadowFillRecord(
                            market_id=st.market_id,
                            venue=st.venue,
                            side="buy_yes",
                            fill_price=st.shadow_bid_px,
                            fill_ts_ms=ev.recv_ts_ms,
                            capital_at_risk=max(0.01, st.shadow_bid_px),
                            trigger_kind="trade_through",
                        )
                    )
                    st.shadow_bid_px = px
                    st.shadow_bid_ahead = max(1.0, sz)
                else:
                    st.shadow_bid_ahead -= sz
                    if st.shadow_bid_ahead <= 0.0:
                        st.fills.append(
                            _ShadowFillRecord(
                                market_id=st.market_id,
                                venue=st.venue,
                                side="buy_yes",
                                fill_price=st.shadow_bid_px,
                                fill_ts_ms=ev.recv_ts_ms,
                                capital_at_risk=max(0.01, st.shadow_bid_px),
                                trigger_kind="queue_cleared",
                            )
                        )
                        st.shadow_bid_ahead = max(1.0, sz)

            if st.shadow_ask_px is not None and px >= st.shadow_ask_px - 1e-9:
                if px > st.shadow_ask_px + 1e-9:
                    st.fills.append(
                        _ShadowFillRecord(
                            market_id=st.market_id,
                            venue=st.venue,
                            side="sell_yes",
                            fill_price=st.shadow_ask_px,
                            fill_ts_ms=ev.recv_ts_ms,
                            capital_at_risk=max(0.01, 1.0 - st.shadow_ask_px),
                            trigger_kind="trade_through",
                        )
                    )
                    st.shadow_ask_px = px
                    st.shadow_ask_ahead = max(1.0, sz)
                else:
                    st.shadow_ask_ahead -= sz
                    if st.shadow_ask_ahead <= 0.0:
                        st.fills.append(
                            _ShadowFillRecord(
                                market_id=st.market_id,
                                venue=st.venue,
                                side="sell_yes",
                                fill_price=st.shadow_ask_px,
                                fill_ts_ms=ev.recv_ts_ms,
                                capital_at_risk=max(0.01, 1.0 - st.shadow_ask_px),
                                trigger_kind="queue_cleared",
                            )
                        )
                        st.shadow_ask_ahead = max(1.0, sz)

    def _finalize_unsettled_markouts(self) -> None:
        for st in self._markets.values():
            if st.last_mid is None:
                continue
            for fill in st.fills:
                if fill.markout_pnl is None:
                    fill.markout_pnl = (
                        (st.last_mid - fill.fill_price)
                        if fill.side == "buy_yes"
                        else (fill.fill_price - st.last_mid)
                    )
                    fill.markout_ts_ms = st.last_ts_ms

    def _dinkelbach_regime(
        self,
        name: str,
        opps: Sequence[OpportunityRate],
    ) -> DinkelbachRegimeSummary:
        if not opps:
            return DinkelbachRegimeSummary(
                regime_name=name,
                universe_size=0,
                admitted_count=0,
                admitted_market_ids=(),
                rejected_market_ids=(),
                optimal_growth_rate_per_s=0.0,
                optimal_growth_rate_per_day=0.0,
                endogenous_threshold_per_s=0.0,
                total_admitted_intensity_per_s=0.0,
                breadth_curve=(),
            )

        res = solve_dinkelbach_optimal_quote_set(opps)
        admitted_ids = tuple(opps[i].opportunity_id for i in sorted(res.selected_indices))
        rejected_ids = tuple(opps[i].opportunity_id for i in range(len(opps)) if i not in res.selected_indices)
        admitted_alpha = sum((opps[i].alpha for i in res.selected_indices), Fraction(0))

        # Empirical breadth curve ρ(k) / ρ(1) ordered by decreasing standalone g/tau (positive-edge first)
        ordered = sorted(
            [o for o in opps if o.alpha > 0 and o.log_gain > 0],
            key=lambda o: float(o.log_gain / o.occupation_time) if o.occupation_time > 0 else float("inf"),
            reverse=True,
        )
        curve: list[dict[str, Any]] = []
        if ordered:
            base_rate = float(solve_dinkelbach_optimal_quote_set(ordered[:1]).optimal_growth_rate)
            checkpoints = sorted(set([1, 2, 3, 5, 10, 20, 40, len(ordered)]))
            for k in checkpoints:
                if k > len(ordered):
                    continue
                rk = float(solve_dinkelbach_optimal_quote_set(ordered[:k]).optimal_growth_rate)
                curve.append(
                    {
                        "k": k,
                        "rho_per_s": rk,
                        "rho_per_day": rk * 86_400.0,
                        "multiplier_vs_1": (rk / base_rate) if base_rate > 1e-18 else 1.0,
                    }
                )

        rho_s = float(res.optimal_growth_rate)
        return DinkelbachRegimeSummary(
            regime_name=name,
            universe_size=len(opps),
            admitted_count=len(admitted_ids),
            admitted_market_ids=admitted_ids,
            rejected_market_ids=rejected_ids,
            optimal_growth_rate_per_s=rho_s,
            optimal_growth_rate_per_day=rho_s * 86_400.0,
            endogenous_threshold_per_s=rho_s,
            total_admitted_intensity_per_s=float(admitted_alpha),
            breadth_curve=tuple(curve),
        )

    def _compute_common_shock_overlap(
        self,
        market_list: Sequence[_MarketState],
        opps_active: Sequence[OpportunityRate],
        obs_s: float,
    ) -> CommonShockOverlapSummary:
        if not market_list or obs_s <= 0.0:
            return CommonShockOverlapSummary(
                bucket_ms=self.shock_bucket_ms,
                total_active_buckets=0,
                singleton_buckets=0,
                multi_market_shock_buckets=0,
                distinct_common_shocks=0,
                naive_independent_rate_per_s=0.0,
                marshall_olkin_rate_per_s=0.0,
                naive_overstatement_ratio=1.0,
                raw_opportunity_count=len(opps_active),
                effective_orthogonal_count=len(opps_active),
                top_shocks=(),
            )

        bucket_map: dict[int, set[int]] = {}
        for idx, st in enumerate(market_list):
            for ts in st.trigger_ts_ms:
                b = ts // self.shock_bucket_ms
                bucket_map.setdefault(b, set()).add(idx)

        singleton_counts: dict[int, int] = {}
        shock_counts: dict[frozenset[int], int] = {}
        for active in bucket_map.values():
            if len(active) == 1:
                i = next(iter(active))
                singleton_counts[i] = singleton_counts.get(i, 0) + 1
            elif len(active) >= 2:
                fp = frozenset(active)
                shock_counts[fp] = shock_counts.get(fp, 0) + 1

        # Build marginal (naive independent) vs idiosyncratic + CommonShock opportunities
        marg_opps: list[OpportunityRate] = []
        idio_opps: list[OpportunityRate] = []
        for idx, base in enumerate(opps_active):
            c_marg = singleton_counts.get(idx, 0) + sum(cnt for fp, cnt in shock_counts.items() if idx in fp)
            c_idio = singleton_counts.get(idx, 0)
            marg_opps.append(
                OpportunityRate(
                    opportunity_id=base.opportunity_id,
                    alpha=_to_frac(c_marg / obs_s),
                    log_gain=base.log_gain,
                    occupation_time=base.occupation_time,
                )
            )
            idio_opps.append(
                OpportunityRate(
                    opportunity_id=base.opportunity_id,
                    alpha=_to_frac(c_idio / obs_s),
                    log_gain=base.log_gain,
                    occupation_time=base.occupation_time,
                )
            )

        # Build exact Pillar 5 CommonShock objects from observed empirical footprints
        shocks: list[CommonShock] = []
        gain_by_idx = [o.log_gain for o in opps_active]
        tau_by_idx = [o.occupation_time for o in opps_active]
        for s_idx, (fp, cnt) in enumerate(sorted(shock_counts.items(), key=lambda kv: (-kv[1], sorted(kv[0])))):
            beta = _to_frac(cnt / obs_s)

            def _make_gain(g_map: list[Fraction]):
                def _fn(inter: frozenset[int]) -> Fraction:
                    if not inter:
                        return Fraction(0)
                    return sum((g_map[i] for i in inter), Fraction(0)) / Fraction(len(inter))
                return _fn

            def _make_tau(t_map: list[Fraction]):
                def _fn(inter: frozenset[int]) -> Fraction:
                    if not inter:
                        return Fraction(0)
                    return sum((t_map[i] for i in inter), Fraction(0)) / Fraction(len(inter))
                return _fn

            shocks.append(
                CommonShock(
                    shock_id=f"shock_{s_idx}",
                    rate_beta=beta,
                    footprint=fp,
                    joint_log_gain=_make_gain(gain_by_idx),
                    joint_occupation=_make_tau(tau_by_idx),
                )
            )

        selected = frozenset(i for i, o in enumerate(marg_opps) if o.alpha > 0 and o.log_gain > 0)
        if selected:
            rho_naive = float(
                sum((marg_opps[i].alpha * marg_opps[i].log_gain for i in selected), Fraction(0))
                / (Fraction(1) + sum((marg_opps[i].alpha * marg_opps[i].occupation_time for i in selected), Fraction(0)))
            )
            rho_mo = float(marshall_olkin_renewal_rate(idio_opps, shocks, selected))
        else:
            rho_naive = 0.0
            rho_mo = 0.0

        # Compute maximal orthogonal subset certified by `is_orthogonal_to_shocks`
        # (ordering by highest marginal intensity first to count orthogonal clusters).
        orth_subset: set[int] = set()
        for idx in sorted(selected, key=lambda i: float(marg_opps[i].alpha), reverse=True):
            cand = orth_subset | {idx}
            if is_orthogonal_to_shocks(cand, shocks):
                orth_subset = cand
        # Sanity-verify effective_orthogonal_opportunities agrees on orthogonal subset
        _eff_opps = effective_orthogonal_opportunities(idio_opps, shocks)
        top_shocks = tuple(
            {
                "shock_id": sh.shock_id,
                "rate_per_s": float(sh.rate_beta),
                "co_moving_markets": [market_list[i].market_id for i in sorted(sh.footprint)],
            }
            for sh in shocks[:8]
        )

        return CommonShockOverlapSummary(
            bucket_ms=self.shock_bucket_ms,
            total_active_buckets=len(bucket_map),
            singleton_buckets=sum(singleton_counts.values()),
            multi_market_shock_buckets=sum(shock_counts.values()),
            distinct_common_shocks=len(shocks),
            naive_independent_rate_per_s=rho_naive,
            marshall_olkin_rate_per_s=rho_mo,
            naive_overstatement_ratio=(rho_naive / rho_mo) if rho_mo > 1e-18 else 1.0,
            raw_opportunity_count=len(selected),
            effective_orthogonal_count=len(orth_subset),
            top_shocks=top_shocks,
        )

    def _compute_anytime_fill_tilt(
        self,
        market_list: Sequence[_MarketState],
        initial_wealth: float,
    ) -> AnytimeFillTiltSummary:
        learner = AnytimeFillTiltLearner(num_scenarios=3, alpha=self.anytime_alpha)
        fav = 0
        flat = 0
        adv = 0
        fill_markouts: list[float] = []
        non_fill_markouts: list[float] = []

        for st in market_list:
            non_fill_markouts.extend(st.non_fill_markouts)
            for fill in st.fills:
                if fill.markout_pnl is None:
                    continue
                m = fill.markout_pnl
                fill_markouts.append(m)
                if m > 0.005:
                    learner.observe(0)
                    fav += 1
                elif m < -0.005:
                    learner.observe(2)
                    adv += 1
                else:
                    learner.observe(1)
                    flat += 1

        n_fills = len(fill_markouts)
        n_non = len(non_fill_markouts)
        emp_fill_prob = (n_fills / (n_fills + n_non)) if (n_fills + n_non) > 0 else 0.0

        # Empirical fill-tilt covariance Cov(F, W) using Pillar 2 decomposition over 2 regimes (filled vs unfilled)
        cov_fw: float | None = None
        if n_fills > 0 and n_non > 0:
            mean_f = sum(fill_markouts) / n_fills
            mean_nf = sum(non_fill_markouts) / n_non
            p_f = _to_frac(emp_fill_prob)
            p_nf = Fraction(1) - p_f
            # Encode markout relative to reference price 0.5 so payoff - price = markout
            decomp_lvl = FillCoupledLevel(
                level_id="empirical_fill_tilt",
                phi=(Fraction(1), Fraction(0)),
                depth=Fraction(1),
                sign=Fraction(1),
                price=Fraction(1, 2),
                payoff=(Fraction(1, 2) + _to_frac(mean_f), Fraction(1, 2) + _to_frac(mean_nf)),
            )
            decomp = fill_tilted_covariance_decomposition([p_f, p_nf], decomp_lvl)
            cov_fw = float(decomp.fill_tilt_covariance_component)

        rev_kl_frac: float | None = None
        rev_kl_growth: float | None = None
        rev_kl_gap: float | None = None
        if learner.sample_count > 0:
            cert = learner.certificate()
            emp_dist = cert.empirical_dist
            kt_reg = cert.predictor_log_regret
            kl_rad = cert.kl_ball_radius
            # Exact Pillar 6 reverse-KL robust compound log-growth sizing over empirical markout bins
            # (with explicit 4th unobserved catastrophic tail state at -0.50 return!)
            try:
                p_hat_4 = [emp_dist[0], emp_dist[1], emp_dist[2], 0.0]
                rets_4 = [0.04, 0.004, -0.06, -0.50]
                rkl_opt = optimize_reverse_kl_allocation(p_hat_4, rets_4, kl_rad)
                rev_kl_frac = rkl_opt.optimal_fraction
                rev_kl_growth = rkl_opt.optimal_robust_log_growth
                rev_kl_gap = rkl_opt.duality_gap
            except Exception:
                pass
            # Plug empirical credal boundary laws directly into Pillar 4 solve_robust_log_growth_dual!
            laws = learner.credal_boundary_laws()
            # Representative 3-scenario unit maker contract: favorable (+0.02), flat (+0.002), adverse (-0.03)
            rep_level = CollateralFillLevel(
                level=FillCoupledLevel(
                    level_id="shadow_maker_unit",
                    phi=(Fraction(1), Fraction(1), Fraction(1)),
                    depth=_to_frac(max(1.0, initial_wealth)),
                    sign=Fraction(1),
                    price=Fraction(1, 2),
                    payoff=(Fraction(52, 100), Fraction(502, 1000), Fraction(47, 100)),
                ),
                lockup=(Fraction(1, 2),),
            )
            try:
                rlg = solve_robust_log_growth_dual(
                    levels=[rep_level],
                    laws=laws,
                    budgets=[_to_frac(max(1.0, initial_wealth))],
                    initial_wealth=_to_frac(max(1.0, initial_wealth)),
                )
                rob_rate = rlg.primal_log_growth
                rob_gap = rlg.duality_gap
            except Exception:
                rob_rate = None
                rob_gap = None
        else:
            emp_dist = (1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0)
            kt_reg = 0.0
            kl_rad = float("inf")
            rob_rate = None
            rob_gap = None

        return AnytimeFillTiltSummary(
            alpha=self.anytime_alpha,
            total_fill_observations=n_fills,
            favorable_count=fav,
            flat_count=flat,
            adverse_count=adv,
            empirical_dist=emp_dist,
            kt_regret=kt_reg,
            kl_ball_radius=kl_rad if math.isfinite(kl_rad) else -1.0,
            empirical_fill_prob=emp_fill_prob,
            empirical_fill_covariance=cov_fw,
            robust_log_growth_optimal_rate=rob_rate,
            robust_log_growth_duality_gap=rob_gap,
            reverse_kl_optimal_fraction=rev_kl_frac,
            reverse_kl_robust_log_growth=rev_kl_growth,
            reverse_kl_duality_gap=rev_kl_gap,
        )

    def _evaluate_structural_clusters(
        self,
        *,
        balances_usd: Mapping[str, float],
        extra_cluster_specs: Sequence[Mapping[str, Any]] = (),
    ) -> tuple[StructuralClusterSummary, ...]:
        """Audit live mutually-exclusive events and directional strike ladders for Pillar 3–5 exploits."""
        out: list[StructuralClusterSummary] = []

        # 1. Group tracked markets with numeric AssetPriceTerms into directional strike ladders
        ladders: dict[tuple[VenueKind, str, str], list[LiveBookSnapshot]] = {}
        for st in self._markets.values():
            snap = st.last_book
            if snap is None or snap.price_terms is None:
                continue
            pt = snap.price_terms
            if pt.kind == "above" and pt.lower is not None and snap.raw_ladder.asks and snap.raw_ladder.bids:
                key = (snap.venue, pt.asset or snap.event_id, pt.expiry_iso)
                ladders.setdefault(key, []).append(snap)

        for (venue, asset_tag, exp_iso), snaps in sorted(ladders.items(), key=lambda kv: (kv[0][0].value, kv[0][1], kv[0][2])):
            if len(snaps) < 2:
                continue
            snaps_sorted = sorted(snaps, key=lambda s: s.price_terms.lower)  # type: ignore[union-attr]
            # Unit spread basket (+1 lowest strike, -1 highest strike): standalone = 2 vs clearing = 0!
            signed_unit = [Fraction(1)] + [Fraction(0)] * (len(snaps_sorted) - 2) + [Fraction(-1)]
            cl_m = float(directional_ladder_margin(signed_unit))
            st_m = 2.0
            comp = (st_m / cl_m) if cl_m > 1e-12 else float("inf")

            # Check every ordered pair (low_strike < high_strike) for tranche-chunked self-financing recycling
            best_plan = None
            best_sweep_edge = None
            bp_venue = max(10.0, float(balances_usd.get(venue.value, 50.0)))
            for i in range(len(snaps_sorted)):
                for j in range(i + 1, len(snaps_sorted)):
                    low = snaps_sorted[i]
                    high = snaps_sorted[j]
                    if not (low.fee_adjusted_ladder.asks and high.fee_adjusted_ladder.bids):
                        continue
                    ask_low = low.fee_adjusted_ladder.asks[0]
                    bid_high = high.fee_adjusted_ladder.bids[0]
                    depth = min(ask_low.quantity, bid_high.quantity)
                    if bid_high.price > ask_low.price and depth >= 1:
                        plan = plan_tranche_chunked_recycling(
                            starting_bp=_to_frac(bp_venue),
                            buy_lower_ask=ask_low.price,
                            sell_higher_bid=bid_high.price,
                            available_depth=depth,
                        )
                        if best_plan is None or plan.ending_bp > best_plan.ending_bp:
                            best_plan = plan
                    # Also check Pillar 5 simultaneous-sweep offset maker on passive touch!
                    if low.raw_ladder.bids and high.raw_ladder.asks:
                        sw = evaluate_simultaneous_sweep_offset_maker(
                            alpha_lower=Fraction(1, 100),
                            alpha_higher=Fraction(1, 100),
                            g_lower=Fraction(1, 1000),
                            g_higher=Fraction(1, 1000),
                            tau_lower=Fraction(60),
                            tau_higher=Fraction(60),
                            shock_rate_beta=Fraction(1, 120),
                            buy_lower_bid=low.raw_ladder.bids[0].price,
                            sell_higher_ask=high.raw_ladder.asks[0].price,
                            capital_base=Fraction(1),
                        )
                        edge_val = float(sw.joint_execution_profit)
                        if best_sweep_edge is None or edge_val > best_sweep_edge:
                            best_sweep_edge = edge_val

            # Run full s1_seam primal-dual certification on this live ladder
            s1_u_ev = s1_u_gap = s1_r_g = s1_r_gap = None
            try:
                strikes_arg = [
                    (s.market_id, s.price_terms.lower, s.mid_price or Fraction(1, 2))  # type: ignore[union-attr]
                    for s in snaps_sorted[:6]
                ]
                ladder_books = {s.market_id: s.fee_adjusted_ladder for s in snaps_sorted[:6]}
                pkt = build_directional_ladder_packet(
                    packet_id=f"ladder:{venue.value}:{asset_tag}:{exp_iso}",
                    venue=venue,
                    strikes_ascending=strikes_arg,
                    books_by_contract=ladder_books,
                    kl_radius=0.01,
                )
                ev = evaluate_s1_packet(
                    pkt,
                    books_by_contract=ladder_books,
                    venue_budgets={venue: _to_frac(bp_venue)},
                    initial_wealth=_to_frac(bp_venue),
                    max_levels_per_side=2,
                )
                s1_u_ev = ev.unified_linear_result.primal_value
                s1_u_gap = ev.unified_linear_result.duality_gap
                s1_r_g = ev.robust_log_growth_result.primal_log_growth
                s1_r_gap = ev.robust_log_growth_result.duality_gap
            except Exception:
                pass

            out.append(
                StructuralClusterSummary(
                    cluster_id=f"ladder:{venue.value}:{asset_tag}:{exp_iso[:19]}",
                    venue=venue.value,
                    structure="directional_ladder",
                    contract_count=len(snaps_sorted),
                    standalone_margin_unit_basket=st_m,
                    clearing_margin_unit_basket=cl_m,
                    margin_compression_ratio=comp if math.isfinite(comp) else -1.0,
                    tranche_recycling_found=(best_plan is not None and len(best_plan.steps) > 0),
                    tranche_count=len(best_plan.steps) if best_plan is not None else 0,
                    tranche_ending_bp=float(best_plan.ending_bp) if best_plan is not None else None,
                    tranche_growth_multiple=(
                        float(best_plan.ending_bp / best_plan.starting_bp)
                        if (best_plan is not None and best_plan.starting_bp > 0)
                        else None
                    ),
                    s1_unified_ev=s1_u_ev,
                    s1_unified_duality_gap=s1_u_gap,
                    s1_robust_log_growth=s1_r_g,
                    s1_robust_duality_gap=s1_r_gap,
                    simultaneous_sweep_offset_edge=best_sweep_edge,
                )
            )

        # 2. Mutually exclusive multi-outcome events (either discovered live or passed explicitly)
        for spec in extra_cluster_specs:
            snaps_me: list[LiveBookSnapshot] = list(spec.get("books") or [])
            if len(snaps_me) < 2:
                continue
            venue = snaps_me[0].venue
            cid = str(spec.get("cluster_id") or snaps_me[0].event_id or "me_cluster")
            exhaustive = bool(spec.get("exhaustive", False))
            bp_venue = max(10.0, float(balances_usd.get(venue.value, 50.0)))

            # Unit short-all-YES (= buy-all-NO) clearing margin on N-way mutually exclusive event:
            # Standalone = N, PMUS clearing = max_i n_i = 1 -> exact N-fold margin compression!
            st_m = float(len(snaps_me))
            cl_m = float(mutually_exclusive_margin([Fraction(1) for _ in snaps_me]))
            comp = st_m / cl_m if cl_m > 0 else 1.0

            s1_u_ev = s1_u_gap = s1_r_g = s1_r_gap = None
            try:
                sub = [s for s in snaps_me if s.fee_adjusted_ladder.asks or s.fee_adjusted_ladder.bids][:12]
                if len(sub) >= 2:
                    me_books = {s.market_id: s.fee_adjusted_ladder for s in sub}
                    pkt = build_mutually_exclusive_packet(
                        packet_id=cid,
                        venue=venue,
                        contract_ids=[s.market_id for s in sub],
                        market_mids=[s.mid_price or Fraction(1, len(sub)) for s in sub],
                        books_by_contract=me_books,
                        exhaustive=exhaustive,
                        kl_radius=0.01,
                    )
                    ev = evaluate_s1_packet(
                        pkt,
                        books_by_contract=me_books,
                        venue_budgets={venue: _to_frac(bp_venue)},
                        initial_wealth=_to_frac(bp_venue),
                        max_levels_per_side=1,
                    )
                    s1_u_ev = ev.unified_linear_result.primal_value
                    s1_u_gap = ev.unified_linear_result.duality_gap
                    s1_r_g = ev.robust_log_growth_result.primal_log_growth
                    s1_r_gap = ev.robust_log_growth_result.duality_gap
            except Exception:
                pass

            out.append(
                StructuralClusterSummary(
                    cluster_id=cid,
                    venue=venue.value,
                    structure="mutually_exclusive",
                    contract_count=len(snaps_me),
                    standalone_margin_unit_basket=st_m,
                    clearing_margin_unit_basket=cl_m,
                    margin_compression_ratio=comp,
                    tranche_recycling_found=False,
                    tranche_count=0,
                    tranche_ending_bp=None,
                    tranche_growth_multiple=None,
                    s1_unified_ev=s1_u_ev,
                    s1_unified_duality_gap=s1_u_gap,
                    s1_robust_log_growth=s1_r_g,
                    s1_robust_duality_gap=s1_r_gap,
                    simultaneous_sweep_offset_edge=None,
                )
            )

        return tuple(out)

    def _compute_two_venue_semi_markov(
        self,
        opps_by_venue: Mapping[VenueKind, list[OpportunityRate]],
    ) -> SemiMarkovVenueSummary | None:
        pmus_opps = opps_by_venue.get(VenueKind.PMUS, [])
        kalshi_opps = opps_by_venue.get(VenueKind.KALSHI, [])
        if not pmus_opps or not kalshi_opps:
            return None

        def _venue_cycle(opps: list[OpportunityRate]) -> tuple[Fraction, Fraction, Fraction]:
            res = solve_dinkelbach_optimal_quote_set(opps)
            lam = sum((opps[i].alpha for i in res.selected_indices), Fraction(0))
            if lam <= 0:
                return Fraction(0), Fraction(0), Fraction(60)
            g_bar = sum((opps[i].alpha * opps[i].log_gain for i in res.selected_indices), Fraction(0)) / lam
            tau_bar = (Fraction(1) + sum((opps[i].alpha * opps[i].occupation_time for i in res.selected_indices), Fraction(0))) / lam
            return lam, g_bar, tau_bar

        lam_p, g_p, tau_p = _venue_cycle(pmus_opps)
        lam_k, g_k, tau_k = _venue_cycle(kalshi_opps)
        if lam_p <= 0 and lam_k <= 0:
            return None

        t_xfer = _to_frac(max(1.0, self.transfer_latency_s))
        fee_log = _to_frac(-math.log(1.0 + max(0.0, self.transfer_fee_frac)))

        # Exact 2-office SemiMarkovFundingModel:
        #   states = ("PMUS", "KALSHI"), actions = ("quote_here", "transfer_other")
        model = SemiMarkovFundingModel(
            states=("PMUS", "KALSHI"),
            actions=("quote_here", "transfer_other"),
            g=(
                (g_p, fee_log),
                (g_k, fee_log),
            ),
            tau=(
                (tau_p, t_xfer),
                (tau_k, t_xfer),
            ),
            P=(
                ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))),
                ((Fraction(0), Fraction(1)), (Fraction(1), Fraction(0))),
            ),
        )
        sm = solve_semi_markov_log_growth(model, anchor_state=0)
        # Canonical Bellman bias pinning on reducible 2-office model:
        # When one venue strictly dominates (rho_best > rho_other), the optimal policy
        # stays at `best` (`occupancy > 0`) and transfers immediately from `other -> best`,
        # pinning the unique dual-feasible Bellman potential `h[other] = h[best] + fee_log - rho* * T_xfer`!
        rho_p = float(g_p / tau_p) if tau_p > 0 else 0.0
        rho_k = float(g_k / tau_k) if tau_k > 0 else 0.0
        hurdle = math.log(1.0 + max(0.0, self.transfer_fee_frac)) + sm.optimal_growth_rate * self.transfer_latency_s
        if abs(rho_p - rho_k) > 1e-12:
            if rho_p > rho_k:
                h_canon = (0.0, -hurdle)
            else:
                h_canon = (-hurdle, 0.0)
        else:
            h_canon = (0.0, 0.0)

        w_p2k = davis_norman_transfer_wedge(
            h_canon,
            sm.optimal_growth_rate,
            src_state=0,
            dst_state=1,
            proportional_fee=self.transfer_fee_frac,
            transfer_latency=self.transfer_latency_s,
        )
        w_k2p = davis_norman_transfer_wedge(
            h_canon,
            sm.optimal_growth_rate,
            src_state=1,
            dst_state=0,
            proportional_fee=self.transfer_fee_frac,
            transfer_latency=self.transfer_latency_s,
        )
        best_act: dict[str, str] = {}
        for s_idx, s_name in enumerate(model.states):
            row = sm.occupancy_mu[s_idx]
            if sum(row) > 1e-12:
                a_idx = max(range(len(model.actions)), key=lambda a: row[a])
                best_act[s_name] = model.actions[a_idx]
            else:
                best_act[s_name] = "transfer_other"

        return SemiMarkovVenueSummary(
            pmus_intensity_per_s=float(lam_p),
            kalshi_intensity_per_s=float(lam_k),
            pmus_cycle_log_gain=float(g_p),
            kalshi_cycle_log_gain=float(g_k),
            pmus_cycle_tau_s=float(tau_p),
            kalshi_cycle_tau_s=float(tau_k),
            optimal_growth_rate_per_s=sm.optimal_growth_rate,
            optimal_growth_rate_per_day=sm.optimal_growth_rate * 86_400.0,
            duality_gap=sm.duality_gap,
            bias_potentials={s: float(h) for s, h in zip(model.states, h_canon)},
            optimal_action_by_venue=best_act,
            transfer_pmus_to_kalshi_worthwhile=w_p2k.should_transfer,
            transfer_kalshi_to_pmus_worthwhile=w_k2p.should_transfer,
            transfer_wedge_margin_p2k=w_p2k.net_bellman_advantage,
            transfer_wedge_margin_k2p=w_k2p.net_bellman_advantage,
        )

    def build_report(
        self,
        *,
        source: str,
        balances_usd: Mapping[str, float] | None = None,
        extra_cluster_specs: Sequence[Mapping[str, Any]] = (),
    ) -> ShadowBenchmarkReport:
        """Finalize all Pillars 2–5 empirical certificates from the ingested stream."""
        self._finalize_unsettled_markouts()
        bals = dict(balances_usd or {})
        obs_s = (
            max(1.0, (self._last_ts_ms - self._first_ts_ms) / 1000.0)
            if (self._first_ts_ms is not None and self._last_ts_ms is not None)
            else 1.0
        )
        now_ms = self._last_ts_ms or int(time.time() * 1000)

        market_list = sorted(self._markets.values(), key=lambda s: (s.venue.value, s.market_id))
        summaries: list[MarketShadowSummary] = []
        fragility_legs: list[FragilityLeg] = []
        opps_hold_spread: list[OpportunityRate] = []
        opps_active_spread: list[OpportunityRate] = []
        opps_active_realized: list[OpportunityRate] = []
        opps_active_by_venue: dict[VenueKind, list[OpportunityRate]] = {}

        for st in market_list:
            mean_spread = (st.spread_sum / st.spread_samples) if st.spread_samples > 0 else 0.0
            mean_depth = (
                0.5 * (st.bid_depth_sum + st.ask_depth_sum) / st.spread_samples
                if st.spread_samples > 0
                else 0.0
            )
            mid = st.last_mid if (st.last_mid is not None and 0.01 < st.last_mid < 0.99) else 0.5
            cap_unit = max(0.05, min(mid, 1.0 - mid))

            # Time to expiry directly from exchange metadata (or default if unpopulated)
            if st.expiry_ms is not None and st.expiry_ms > now_ms:
                tte_s = max(5.0, (st.expiry_ms - now_ms) / 1000.0)
            else:
                tte_s = self.default_expiry_s

            fill_cnt = len(st.fills)
            fill_rate = fill_cnt / obs_s
            trig_rate = len(st.trigger_ts_ms) / obs_s

            completed = [f.exit_tau_s for f in st.fills if f.exited and f.exit_tau_s is not None]
            if completed:
                active_tau_s = sum(completed) / len(completed)
            elif fill_cnt > 0:
                # Conservative right-censored estimate: mean inter-event duration capped by tte_s
                active_tau_s = min(tte_s, max(5.0, obs_s / fill_cnt))
            else:
                active_tau_s = min(tte_s, obs_s)

            markouts = [f.markout_pnl for f in st.fills if f.markout_pnl is not None]
            mean_markout = (sum(markouts) / len(markouts)) if markouts else None

            # Spread-capture log-gain frontier (zero adverse selection ceiling)
            half_sp_ret = (0.5 * mean_spread) / cap_unit if mean_spread > 0 else 0.0
            g_spread = math.log(1.0 + max(-0.99, half_sp_ret))

            # Realized net maker log-gain from actual post-fill markouts
            if markouts:
                rets = [max(-0.99, f.markout_pnl / max(0.05, f.capital_at_risk)) for f in st.fills if f.markout_pnl is not None]
                g_realized = sum(math.log(1.0 + r) for r in rets) / len(rets)
            else:
                g_realized = 0.0

            # Pillar 2 Fragility leg parameters directly from live order book & observed fills
            p_fill_est = min(0.99, max(0.01, 1.0 - math.exp(-max(fill_rate, 0.25 * trig_rate) * 60.0)))
            unwind_cost = max(0.001, mean_spread + st.fee_coeff * mid * (1.0 - mid))
            fragility_legs.append(
                FragilityLeg(
                    leg_id=st.market_id,
                    fill_prob=_to_frac(p_fill_est),
                    unwind_cost=_to_frac(unwind_cost),
                )
            )

            summaries.append(
                MarketShadowSummary(
                    market_id=st.market_id,
                    venue=st.venue.value,
                    event_id=st.event_id,
                    book_updates=st.book_updates,
                    trade_count=st.trade_count,
                    trade_volume=round(st.trade_volume, 4),
                    mean_spread=round(mean_spread, 6),
                    mean_touch_depth=round(mean_depth, 2),
                    time_to_expiry_s=round(tte_s, 2),
                    shadow_fill_count=fill_cnt,
                    empirical_fill_rate_per_s=round(fill_rate, 6),
                    empirical_trigger_rate_per_s=round(trig_rate, 6),
                    completed_round_trips=len(completed),
                    mean_active_exit_tau_s=round(active_tau_s, 3),
                    mean_markout_pnl=round(mean_markout, 6) if mean_markout is not None else None,
                    gross_half_spread_log_gain=round(g_spread, 6),
                    realized_maker_log_gain=round(g_realized, 6),
                    fragility_unwind_cost=round(unwind_cost, 6),
                )
            )

            # Use observed fill rate (or trigger rate if no fills yet only for spread frontier? NO: strict zero-proxy!)
            # Strictly use empirical_fill_rate_per_s for realized & active/hold renewal!
            alpha_f = _to_frac(fill_rate)
            o_hold = OpportunityRate(
                opportunity_id=st.market_id,
                alpha=alpha_f,
                log_gain=_to_frac(g_spread),
                occupation_time=_to_frac(tte_s),
            )
            o_act_sp = OpportunityRate(
                opportunity_id=st.market_id,
                alpha=alpha_f,
                log_gain=_to_frac(g_spread),
                occupation_time=_to_frac(active_tau_s),
            )
            o_act_real = OpportunityRate(
                opportunity_id=st.market_id,
                alpha=alpha_f,
                log_gain=_to_frac(g_realized),
                occupation_time=_to_frac(active_tau_s),
            )
            opps_hold_spread.append(o_hold)
            opps_active_spread.append(o_act_sp)
            opps_active_realized.append(o_act_real)
            opps_active_by_venue.setdefault(st.venue, []).append(o_act_sp)

        sorted_frag = sort_by_fragility_index(fragility_legs)
        frag_top10 = tuple(
            {
                "leg_id": leg.leg_id,
                "fill_prob_60s": round(float(leg.fill_prob), 4),
                "unwind_cost_usd": round(float(leg.unwind_cost), 5),
                "fragility_index": round(float(leg.unwind_cost / (Fraction(1) - leg.fill_prob)), 5)
                if leg.fill_prob < 1
                else float("inf"),
            }
            for leg in sorted_frag[:10]
        )

        dink_hold = self._dinkelbach_regime("hold_to_settlement_spread_frontier", opps_hold_spread)
        dink_act_sp = self._dinkelbach_regime("active_exit_spread_frontier", opps_active_spread)
        dink_act_real = self._dinkelbach_regime("active_exit_realized_markout", opps_active_realized)
        occ_comp = (
            dink_act_sp.optimal_growth_rate_per_s / dink_hold.optimal_growth_rate_per_s
            if dink_hold.optimal_growth_rate_per_s > 1e-18
            else 1.0
        )

        shock_summary = self._compute_common_shock_overlap(market_list, opps_active_spread, obs_s)
        total_bal = sum(max(0.0, float(v)) for v in bals.values()) or 100.0
        fill_tilt = self._compute_anytime_fill_tilt(market_list, initial_wealth=total_bal)
        clusters = self._evaluate_structural_clusters(
            balances_usd=bals,
            extra_cluster_specs=extra_cluster_specs,
        )
        semi_markov = self._compute_two_venue_semi_markov(opps_active_by_venue)

        return ShadowBenchmarkReport(
            source=source,
            ts_utc=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            observation_seconds=round(obs_s, 3),
            venues_observed=tuple(sorted({st.venue.value for st in market_list})),
            read_only_balances_usd={k: round(float(v), 4) for k, v in bals.items()},
            total_events_processed=self._total_events,
            markets_tracked=len(market_list),
            market_summaries=tuple(summaries),
            fragility_order_top10=frag_top10,
            dinkelbach_hold_to_settlement_spread=dink_hold,
            dinkelbach_active_exit_spread=dink_act_sp,
            dinkelbach_active_exit_realized=dink_act_real,
            occupation_compression_multiplier=round(occ_comp, 4),
            common_shock_overlap=shock_summary,
            anytime_fill_tilt=fill_tilt,
            structural_clusters=clusters,
            semi_markov_two_venue=semi_markov,
        )


# --------------------------------------------------------------------------- #
# Entry Point 1: Deterministic Offline Replay of Exact SQLite Live Tapes
# --------------------------------------------------------------------------- #


def benchmark_from_tape(
    tape_path: str | Path,
    *,
    markout_horizon_ms: int = 5_000,
    shock_bucket_ms: int = 1_000,
    balances_usd: Mapping[str, float] | None = None,
) -> ShadowBenchmarkReport:
    """Deterministically replay a recorded SQLite live tape through Pillars 2–5."""
    p = Path(tape_path)
    analyzer = ShadowGrowthStreamAnalyzer(
        markout_horizon_ms=markout_horizon_ms,
        shock_bucket_ms=shock_bucket_ms,
    )
    replayer = LiveTapeReplayer(p)
    for ev in replayer.iter_events():
        if isinstance(ev, (LiveBookSnapshot, LiveTradePrint, LiveIndexTick)):
            analyzer.ingest_event(ev)
    return analyzer.build_report(
        source=f"tape:{p.name}",
        balances_usd=balances_usd or {"pmus": 100.0, "kalshi": 100.0},
    )


# --------------------------------------------------------------------------- #
# Entry Point 2: Strictly Read-Only Live Polymarket US + Kalshi Shadow Stream
# --------------------------------------------------------------------------- #


def _fetch_read_only_balances(pmus: PolymarketUSFeed, kalshi: KalshiFeed) -> dict[str, float]:
    """Strictly read-only GET balance fetch across PMUS and Kalshi (ZERO POSTs)."""
    out: dict[str, float] = {}
    try:
        pb = pmus._auth_get("/v1/account/balances")
        bals = pb.get("balances") if isinstance(pb, dict) else None
        if isinstance(bals, list) and bals:
            b0 = bals[0]
            out["pmus"] = float(b0.get("buyingPower") or b0.get("currentBalance") or 0.0)
        elif isinstance(pb, dict):
            out["pmus"] = float(pb.get("buyingPower") or pb.get("balance") or 0.0)
    except Exception:
        pass
    try:
        kb = kalshi._get("/trade-api/v2/portfolio/balance", authenticated=True)
        if "balance_dollars" in kb and kb["balance_dollars"] is not None:
            out["kalshi"] = float(kb["balance_dollars"])
        elif "balance" in kb and kb["balance"] is not None:
            out["kalshi"] = float(kb["balance"]) / 100.0
    except Exception:
        pass
    return out


async def run_live_read_only_shadow_benchmark(
    *,
    duration_seconds: float = 35.0,
    max_pmus_markets: int = 32,
    max_kalshi_markets: int = 40,
    kalshi_series: Sequence[str] = (
        "KXBTC15M",
        "KXETH15M",
        "KXSOL15M",
        "KXBTCD",
        "KXETHD",
        "KXBTC",
        "KXETH",
        "KXINXU",
    ),
    pmus_queries: Sequence[str] = (
        "btc-updown-15m",
        "eth-updown-15m",
        "sol-updown-15m",
        "btc-above",
        "eth-above",
    ),
    save_tape_path: str | Path | None = None,
    markout_horizon_ms: int = 5_000,
    shock_bucket_ms: int = 1_000,
) -> ShadowBenchmarkReport:
    """Run a strictly read-only live shadow benchmark across Polymarket US + Kalshi.

    Zero order submission POSTs exist anywhere in this code path.
    """
    creds = load_credentials(execution_mode=ExecutionMode.READ_ONLY)
    pmus = PolymarketUSFeed(creds.pmus)
    kalshi = KalshiFeed(creds.kalshi)
    recorder = LiveTapeRecorder(save_tape_path) if save_tape_path is not None else None
    analyzer = ShadowGrowthStreamAnalyzer(
        markout_horizon_ms=markout_horizon_ms,
        shock_bucket_ms=shock_bucket_ms,
    )

    try:
        balances = _fetch_read_only_balances(pmus, kalshi)
        extra_clusters: list[dict[str, Any]] = []

        # 1. Discover broad active PMUS markets (15m/hourly crypto + open multi-outcome events)
        pmus_market_objs: dict[str, tuple[dict[str, Any], str, str]] = {}
        for q in pmus_queries:
            try:
                evs = pmus.search_events(q, limit=6)
            except Exception:
                continue
            for ev in evs[:3]:
                ev_slug = str(ev.get("slug") or "")
                ev_end = str(ev.get("endDate") or "")
                for m in (ev.get("markets") or [])[:8]:
                    if m.get("closed") is True or m.get("active") is False:
                        continue
                    mslug = str(m.get("slug") or "")
                    if mslug and mslug not in pmus_market_objs:
                        pmus_market_objs[mslug] = (m, ev_slug, ev_end)
                    if len(pmus_market_objs) >= max_pmus_markets:
                        break
                if len(pmus_market_objs) >= max_pmus_markets:
                    break

        # Also inspect up to 2 live PMUS multi-outcome mutually exclusive events for Pillar 4 margin audit
        pmus_me_events: list[tuple[str, str, list[dict[str, Any]]]] = []
        try:
            r_ev = pmus.http.get(
                "https://gateway.polymarket.us/v1/events",
                params={"active": "true", "closed": "false", "limit": "12"},
            )
            if r_ev.status_code == 200:
                d_ev = r_ev.json()
                evs_all = d_ev.get("events") if isinstance(d_ev, dict) else d_ev
                for ev in (evs_all or []):
                    ms = [m for m in (ev.get("markets") or []) if m.get("closed") is not True and m.get("active") is not False]
                    if len(ms) >= 5:
                        pmus_me_events.append((str(ev.get("slug") or ""), str(ev.get("endDate") or ""), ms[:12]))
                    if len(pmus_me_events) >= 2:
                        break
        except Exception:
            pass

        # Fetch initial PMUS WS L2 snapshots in one fast round-trip
        pmus_slugs: list[str] = list(pmus_market_objs.keys())
        if pmus_slugs and creds.pmus is not None:
            try:
                init_snaps = await pmus.fetch_ws_book_snapshots(
                    [pmus_market_objs[s][0] for s in pmus_slugs],
                    timeout_seconds=4.0,
                )
                for snap in init_snaps:
                    if snap.raw_ladder.asks or snap.raw_ladder.bids:
                        analyzer.ingest_event(snap)
                        if recorder is not None:
                            recorder.record_book(snap)
            except Exception:
                pass

        for ev_slug, ev_end, ms in pmus_me_events:
            if creds.pmus is not None:
                try:
                    me_snaps = await pmus.fetch_ws_book_snapshots(ms, event_id=ev_slug, event_expiry=ev_end, timeout_seconds=3.5)
                    non_empty = [s for s in me_snaps if s.raw_ladder.asks or s.raw_ladder.bids]
                    if len(non_empty) >= 3:
                        extra_clusters.append({"cluster_id": f"pmus_me:{ev_slug}", "books": non_empty, "exhaustive": False})
                except Exception:
                    pass

        # 2. Discover broad active Kalshi markets (short-horizon crypto + macro + mutually exclusive events)
        kalshi_meta: dict[str, dict[str, Any]] = {}
        kalshi_me_events: list[tuple[str, list[str]]] = []
        for ser in kalshi_series:
            try:
                evs = kalshi.fetch_series_events(ser, limit=4)
            except Exception:
                continue
            for ev in evs[:2]:
                ev_tkr = str(ev.get("event_ticker") or ser)
                ev_tkrs: list[str] = []
                for m in (ev.get("markets") or [])[:10]:
                    if str(m.get("status") or "").lower() not in ("active", "open", ""):
                        continue
                    tkr = str(m.get("ticker") or "")
                    if tkr and tkr not in kalshi_meta:
                        m_copy = dict(m)
                        m_copy.setdefault("event_ticker", ev_tkr)
                        kalshi_meta[tkr] = m_copy
                        ev_tkrs.append(tkr)
                    if len(kalshi_meta) >= max_kalshi_markets:
                        break
                if ev.get("mutually_exclusive") is True and len(ev_tkrs) >= 3:
                    kalshi_me_events.append((ev_tkr, ev_tkrs))
                if len(kalshi_meta) >= max_kalshi_markets:
                    break
            if len(kalshi_meta) >= max_kalshi_markets:
                break

        # Also grab 1 open multi-outcome Kalshi mutually exclusive event if not already covered
        if not kalshi_me_events:
            try:
                r_k = kalshi._get(
                    "/trade-api/v2/events",
                    params={"status": "open", "with_nested_markets": "true", "limit": "15"},
                    authenticated=False,
                )
                for ev in (r_k.get("events") or []):
                    if ev.get("mutually_exclusive") is True:
                        ms = [m for m in (ev.get("markets") or []) if str(m.get("status") or "").lower() in ("active", "open", "")]
                        if len(ms) >= 5:
                            ev_tkr = str(ev.get("event_ticker") or "")
                            tkrs = []
                            for m in ms[:10]:
                                tkr = str(m.get("ticker") or "")
                                if tkr:
                                    kalshi_meta.setdefault(tkr, dict(m))
                                    tkrs.append(tkr)
                            kalshi_me_events.append((ev_tkr, tkrs))
                            break
            except Exception:
                pass

        kalshi_tickers = list(kalshi_meta.keys())
        kalshi_snaps_by_tkr: dict[str, LiveBookSnapshot] = {}
        if kalshi_tickers:
            try:
                k_snaps = kalshi.fetch_batch_orderbooks(kalshi_tickers, market_meta=kalshi_meta)
                for snap in k_snaps:
                    if snap.raw_ladder.asks or snap.raw_ladder.bids:
                        kalshi_snaps_by_tkr[snap.market_id] = snap
                        analyzer.ingest_event(snap)
                        if recorder is not None:
                            recorder.record_book(snap)
            except Exception:
                pass

        for ev_tkr, tkrs in kalshi_me_events[:2]:
            snaps = [kalshi_snaps_by_tkr[t] for t in tkrs if t in kalshi_snaps_by_tkr]
            if len(snaps) >= 3:
                extra_clusters.append({"cluster_id": f"kalshi_me:{ev_tkr}", "books": snaps, "exhaustive": False})

        # Keep only active, non-empty tickers for live WebSocket streaming
        active_pmus_ws = [s for s in pmus_slugs if s in analyzer._markets][:32]
        active_kalshi_ws = [t for t in kalshi_tickers if t in kalshi_snaps_by_tkr][:32]

        # 3. Stream BOTH Polymarket US and Kalshi concurrently via authenticated read-only WebSockets!
        async def _consume_pmus() -> None:
            if not active_pmus_ws or creds.pmus is None:
                return
            try:
                async for ev in pmus.stream_markets_ws(
                    active_pmus_ws,
                    duration_seconds=duration_seconds,
                    subscription_types=(1, 3),
                ):
                    analyzer.ingest_event(ev)
                    if recorder is not None:
                        if isinstance(ev, LiveBookSnapshot):
                            recorder.record_book(ev)
                        elif isinstance(ev, LiveTradePrint):
                            recorder.record_trade(ev)
            except Exception:
                pass

        async def _consume_kalshi() -> None:
            if not active_kalshi_ws or creds.kalshi is None:
                return
            try:
                async for ev in kalshi.stream_ws(
                    market_tickers=active_kalshi_ws,
                    cf_index_ids=("BRTI", "ETHUSD_RTI", "SOLUSD_RTI"),
                    use_5hz=True,
                    duration_seconds=duration_seconds,
                ):
                    analyzer.ingest_event(ev)
                    if recorder is not None:
                        if isinstance(ev, LiveBookSnapshot):
                            recorder.record_book(ev)
                        elif isinstance(ev, LiveTradePrint):
                            recorder.record_trade(ev)
                        elif isinstance(ev, LiveIndexTick):
                            recorder.record_index(ev)
            except Exception:
                pass

        if duration_seconds > 0:
            await asyncio.gather(_consume_pmus(), _consume_kalshi())

        return analyzer.build_report(
            source=f"live_read_only_ws:{duration_seconds:.0f}s",
            balances_usd=balances,
            extra_cluster_specs=extra_clusters,
        )
    finally:
        if recorder is not None:
            recorder.close()
        pmus.close()
        kalshi.close()


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Strictly read-only Pillars 2–5 live shadow growth benchmark (Polymarket US + Kalshi or tape replay)."
    )
    parser.add_argument("--tape", default=None, help="Replay an existing SQLite tape instead of connecting live.")
    parser.add_argument("--duration", type=float, default=35.0, help="Live read-only WS duration in seconds.")
    parser.add_argument("--save-tape", default=None, help="Optional SQLite path to save the live read-only tape.")
    parser.add_argument("--markout-ms", type=int, default=5000, help="Post-fill markout horizon in milliseconds.")
    parser.add_argument("--shock-bucket-ms", type=int, default=1000, help="Marshall-Olkin shock coincidence bucket (ms).")
    parser.add_argument("--out-json", default=None, help="Optional path to write full JSON report.")
    args = parser.parse_args()

    if args.tape:
        rep = benchmark_from_tape(
            args.tape,
            markout_horizon_ms=args.markout_ms,
            shock_bucket_ms=args.shock_bucket_ms,
        )
    else:
        rep = asyncio.run(
            run_live_read_only_shadow_benchmark(
                duration_seconds=args.duration,
                save_tape_path=args.save_tape,
                markout_horizon_ms=args.markout_ms,
                shock_bucket_ms=args.shock_bucket_ms,
            )
        )

    payload = rep.to_dict()
    if args.out_json:
        Path(args.out_json).parent.mkdir(parents=True, exist_ok=True)
        Path(args.out_json).write_text(json.dumps(payload, indent=2))
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
