r"""Wave 4A Live Exact Arbitrage & Settlement-Filtration Engines.

Wires live multi-venue L2 order books (`PMUS`, `KALSHI`, `COINBASE`, `CF Benchmarks 5Hz`)
directly into `semarb`'s exact rational `ClashMarket` and `DatedClashMarket` solvers:

1. **`certify_numeric_partition_cluster` (`NumericPartitionArbEngine`):**
   Exact tick-discrete real-line partition across same-expiry, same-index (`BRTI`,
   `ETHUSD_RTI`, `SOLUSD_RTI`) `Range` + `Above` + `Below` contracts across PMUS and
   Kalshi simultaneously. Zero prose ambiguity, zero exponential blowup, exact
   fee-adjusted finite-depth `ClashCertificate`.
2. **`FinalMinuteSettlementFilter`:**
   Real-time 60-second CF Benchmarks settlement-average fact-collapse filtration:
   as each second $k \in \{1..60\}$ of the settlement averaging window locks in,
   computes exact rational deterministic settlement bounds $[\underline{A}_{60}, \overline{A}_{60}]$
   and collapses strikes outside the envelope to exact `[0, 0]` / `[1, 1]` payoffs.
3. **`certify_live_calendar_ladder` (`LiveCalendarLadderEngine`):**
   Wires live staggered-deadline Kalshi books + exact taker fees + 3.50% APY carry
   into Wave 3A's `DatedClashMarket` (`solve_dated_clash`).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
import time
from typing import Mapping, Sequence

from semarb.core.clash_duality import (
    ClashCertificate,
    ClashMarket,
    Instrument,
    OrderBookLadder,
    solve_clash,
    verify_certificate,
)
from semarb.core.epistemic import Number, PayoffInterval, as_fraction
from semarb.core.factor_graph import SemanticFactorGraph
from semarb.dynamic.dated_filtration import (
    CollateralMode,
    DatedArbitrageCertificate,
    DatedClashMarket,
    DatedInstrument,
    VenueKind,
    solve_dated_clash,
)
from semarb.live.feeds import AssetPriceTerms, LiveBookSnapshot, LiveIndexTick


# --------------------------------------------------------------------------- #
# 1. Exact Tick-Discrete Numeric Partition Arb Engine (PMUS + Kalshi)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class CertifiedLegPlan:
    """One executable leg inside an exact multi-leg certified arbitrage signal."""

    venue: VenueKind
    market_id: str
    event_id: str
    title: str
    net_position: Fraction  # > 0 buy YES, < 0 sell YES
    ask_fills: tuple[Fraction, ...]
    bid_fills: tuple[Fraction, ...]
    fee_adjusted_cash: Fraction  # Cash spent (>0) or received (<0) including venue fees
    raw_cash: Fraction
    fee_paid: Fraction
    fair_price: Fraction
    book_mono_ns: int


@dataclass(frozen=True, slots=True)
class NumericArbSignal:
    """Exact certified finite-depth arbitrage over a same-expiry numeric strike partition."""

    cluster_id: str
    index_symbol: str
    expiry_iso: str
    signal_mono_ns: int
    n_instruments: int
    n_partition_worlds: int
    certified_surplus: Fraction
    dual_value: Fraction
    gross_cash_outlay: Fraction
    total_fees: Fraction
    legs: tuple[CertifiedLegPlan, ...]
    settlement_bounds: tuple[Fraction, Fraction] | None
    certificate: ClashCertificate
    solve_ms: float

    @property
    def is_executable_arb(self) -> bool:
        return self.certified_surplus > Fraction(0) and len(self.legs) > 0


def _floor_div(a: Fraction, b: Fraction) -> int:
    q = a / b
    return q.numerator // q.denominator


def _ceil_div(a: Fraction, b: Fraction) -> int:
    q = a / b
    return -((-q.numerator) // q.denominator)


def _terms_to_tick_interval(terms: AssetPriceTerms, tick: Fraction) -> tuple[int | None, int | None]:
    """Convert `AssetPriceTerms` into exact integer-tick half-open bounds `[z_lo, z_hi)`.

    A discrete settlement price `S = z * tick` pays YES iff `(z_lo is None or z >= z_lo)`
    and `(z_hi is None or z < z_hi)`.
    """
    z_lo: int | None = None
    z_hi: int | None = None
    if terms.lower is not None:
        if terms.lower_inclusive:
            z_lo = _ceil_div(terms.lower, tick)
        else:
            z_lo = _floor_div(terms.lower, tick) + 1
    if terms.upper is not None:
        if terms.upper_inclusive:
            z_hi = _floor_div(terms.upper, tick) + 1
        else:
            z_hi = _ceil_div(terms.upper, tick)
    return z_lo, z_hi


def _truncate_ladder(ladder: OrderBookLadder, max_levels_per_side: int | None) -> OrderBookLadder:
    if max_levels_per_side is None or max_levels_per_side <= 0:
        return ladder
    return OrderBookLadder(
        asks=ladder.asks[:max_levels_per_side],
        bids=ladder.bids[:max_levels_per_side],
    )


def certify_numeric_partition_cluster(
    books: Sequence[LiveBookSnapshot],
    *,
    cluster_id: str = "numeric_cluster",
    settlement_bounds: tuple[Number, Number] | None = None,
    min_surplus: Number = Fraction(0),
    max_instruments: int = 64,
    max_levels_per_side: int | None = 4,
) -> NumericArbSignal | None:
    """Build exact tick-discrete settlement partition and solve exact finite-depth `ClashMarket`.

    Automatically excludes non-executable (`PM_INTL_SIGNAL`) and empty books.
    Returns `None` if fewer than 2 executable numeric instruments have resting liquidity.
    """
    t0 = time.perf_counter()
    # Hard US-compliance filter: only executable books with exact numeric price_terms & non-empty ladders.
    active = [
        b
        for b in books
        if b.executable
        and b.venue is not VenueKind.PM_INTL_SIGNAL
        and b.price_terms is not None
        and (b.fee_adjusted_ladder.asks or b.fee_adjusted_ladder.bids)
    ]
    if len(active) < 2:
        return None
    if len(active) > max_instruments:
        # Prioritize tightest-spread / most liquid legs around the active spot region.
        def _spread_key(b: LiveBookSnapshot) -> tuple[int, Fraction]:
            if b.best_bid is not None and b.best_ask is not None:
                return (0, b.best_ask - b.best_bid)
            return (1, Fraction(1))
        active = sorted(active, key=_spread_key)[:max_instruments]

    max_dec = max(b.price_terms.price_decimals for b in active if b.price_terms is not None)
    tick = Fraction(1, 10**max_dec)

    # Convert every contract to exact half-open integer-tick interval [z_lo, z_hi).
    intervals: list[tuple[int | None, int | None]] = []
    cuts: set[int] = set()
    for b in active:
        assert b.price_terms is not None
        z_lo, z_hi = _terms_to_tick_interval(b.price_terms, tick)
        intervals.append((z_lo, z_hi))
        if z_lo is not None:
            cuts.add(z_lo)
        if z_hi is not None:
            cuts.add(z_hi)

    bound_lo_z: int | None = None
    bound_hi_z: int | None = None
    bounds_frac: tuple[Fraction, Fraction] | None = None
    if settlement_bounds is not None:
        lo_f = as_fraction(settlement_bounds[0])
        hi_f = as_fraction(settlement_bounds[1])
        if lo_f > hi_f:
            raise ValueError("settlement_bounds lower must be <= upper")
        bounds_frac = (lo_f, hi_f)
        bound_lo_z = _ceil_div(lo_f, tick)
        bound_hi_z = _floor_div(hi_f, tick) + 1
        cuts.add(bound_lo_z)
        cuts.add(bound_hi_z)

    sorted_cuts = sorted(cuts)
    # Build exact representative tick points for every nonempty equivalence class!
    # Equivalence classes: (-inf, c_0), [c_0, c_1), ..., [c_{m-1}, +inf).
    rep_ticks: list[int] = []
    if not sorted_cuts:
        rep_ticks.append(0)
    else:
        cand_intervals: list[tuple[int | None, int | None]] = [(None, sorted_cuts[0])]
        for a, c in zip(sorted_cuts, sorted_cuts[1:]):
            cand_intervals.append((a, c))
        cand_intervals.append((sorted_cuts[-1], None))
        for seg_lo, seg_hi in cand_intervals:
            eff_lo = seg_lo
            eff_hi = seg_hi
            if bound_lo_z is not None:
                eff_lo = bound_lo_z if eff_lo is None else max(eff_lo, bound_lo_z)
            if bound_hi_z is not None:
                eff_hi = bound_hi_z if eff_hi is None else min(eff_hi, bound_hi_z)
            if eff_lo is not None and eff_hi is not None and eff_lo >= eff_hi:
                continue  # Collapsed away by fact-collapse filtration!
            if eff_lo is not None:
                rep_ticks.append(eff_lo)
            elif eff_hi is not None:
                rep_ticks.append(eff_hi - 1)
            else:
                rep_ticks.append(0)

    if not rep_ticks:
        return None

    n_worlds = len(rep_ticks)
    graph = SemanticFactorGraph(
        (n_worlds,),
        ((0,),),
        (tuple((w,) for w in range(n_worlds)),),
    )

    instruments: list[Instrument] = []
    truncated_books: list[OrderBookLadder] = []
    for idx, (b, (z_lo, z_hi)) in enumerate(zip(active, intervals)):
        payoffs: list[PayoffInterval] = []
        for z in rep_ticks:
            ok_lo = True if z_lo is None else (z >= z_lo)
            ok_hi = True if z_hi is None else (z < z_hi)
            val = Fraction(1) if (ok_lo and ok_hi) else Fraction(0)
            payoffs.append(PayoffInterval(val, val))
        trunc = _truncate_ladder(b.fee_adjusted_ladder, max_levels_per_side)
        truncated_books.append(trunc)
        instruments.append(
            Instrument(
                instrument_id=f"{b.venue.value}:{b.market_id}",
                clique=0,
                payoffs=tuple(payoffs),
                book=trunc,
            )
        )

    market = ClashMarket(graph=graph, instruments=tuple(instruments))
    cert = solve_clash(market)
    verify_certificate(market, cert)

    legs: list[CertifiedLegPlan] = []
    gross_outlay = Fraction(0)
    total_fees = Fraction(0)
    for idx, b in enumerate(active):
        pos = cert.portfolio[idx]
        if pos == 0:
            continue
        af, bf = cert.fills[idx]
        raw_trunc = _truncate_ladder(b.raw_ladder, max_levels_per_side)
        _, fee_cash = truncated_books[idx].evaluate_fills(af, bf)
        _, raw_cash = raw_trunc.evaluate_fills(af, bf)
        fee_paid = fee_cash - raw_cash
        gross_outlay += max(Fraction(0), fee_cash)
        total_fees += max(Fraction(0), fee_paid)
        legs.append(
            CertifiedLegPlan(
                venue=b.venue,
                market_id=b.market_id,
                event_id=b.event_id,
                title=b.title,
                net_position=pos,
                ask_fills=af,
                bid_fills=bf,
                fee_adjusted_cash=fee_cash,
                raw_cash=raw_cash,
                fee_paid=fee_paid,
                fair_price=cert.fair_price[idx],
                book_mono_ns=b.mono_ns,
            )
        )

    first_terms = active[0].price_terms
    assert first_terms is not None
    sig_mono = max(b.mono_ns for b in active)
    solve_ms = (time.perf_counter() - t0) * 1000.0
    if cert.surplus < as_fraction(min_surplus):
        legs = []

    return NumericArbSignal(
        cluster_id=cluster_id,
        index_symbol=first_terms.index_symbol or first_terms.asset,
        expiry_iso=first_terms.expiry_iso,
        signal_mono_ns=sig_mono,
        n_instruments=len(active),
        n_partition_worlds=n_worlds,
        certified_surplus=cert.surplus,
        dual_value=cert.dual_value,
        gross_cash_outlay=gross_outlay,
        total_fees=total_fees,
        legs=tuple(legs),
        settlement_bounds=bounds_frac,
        certificate=cert,
        solve_ms=solve_ms,
    )


# --------------------------------------------------------------------------- #
# 2. Final-Minute CF Benchmarks 5Hz Settlement-Average Fact-Collapse Filter
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class SettlementWindowState:
    """Exact rational settlement-average enclosure during the final 60s averaging window."""

    index_id: str
    expiry_ts_ms: int
    window_seconds: int
    observed_seconds: int
    remaining_seconds: int
    partial_average: Fraction
    latest_tick: Fraction
    deterministic_lower: Fraction
    deterministic_upper: Fraction
    max_remaining_move_frac: Fraction


class FinalMinuteSettlementFilter:
    r"""Tracks 1-second CF Benchmarks settlement ticks during the final 60s before expiry.

    As each second $k = 1, \dots, 60$ locks in, computes exact rational deterministic
    bounds on the final 60-second settlement average:
      `[ (sum_{u=1}^k S_u + (60-k)*S_k*(1-delta)) / 60,  (sum_{u=1}^k S_u + (60-k)*S_k*(1+delta)) / 60 ]`
    where `delta` is a conservative credal bound on the remaining `(60 - k)` seconds.
    """

    def __init__(
        self,
        index_id: str,
        expiry_ts_ms: int,
        *,
        window_seconds: int = 60,
        max_move_per_sqrt_sec: Number = Fraction(1, 500),  # 0.20% * sqrt(rem_sec) conservative shock band
    ) -> None:
        if window_seconds < 1:
            raise ValueError("window_seconds must be >= 1")
        self.index_id = index_id
        self.expiry_ts_ms = int(expiry_ts_ms)
        self.window_seconds = int(window_seconds)
        self.max_move_per_sqrt_sec = as_fraction(max_move_per_sqrt_sec)
        self.window_start_ms = self.expiry_ts_ms - self.window_seconds * 1000
        # Map 1-second bucket index [0 .. window_seconds-1] -> latest tick value in that second.
        self._sec_values: dict[int, Fraction] = {}
        self._latest_value: Fraction | None = None

    def observe(self, tick: LiveIndexTick) -> SettlementWindowState | None:
        """Ingest a `LiveIndexTick` (5Hz or 1Hz) and return updated exact settlement envelope."""
        if tick.index_id != self.index_id:
            return None
        ts = tick.venue_ts_ms if tick.venue_ts_ms is not None else tick.recv_ts_ms
        self._latest_value = tick.value
        if ts < self.window_start_ms or ts >= self.expiry_ts_ms:
            return self.current_state()
        bucket = (ts - self.window_start_ms) // 1000
        if 0 <= bucket < self.window_seconds:
            self._sec_values[bucket] = tick.value
        return self.current_state()

    def current_state(self) -> SettlementWindowState | None:
        if self._latest_value is None:
            return None
        k = len(self._sec_values)
        if k == 0:
            return None
        W = self.window_seconds
        rem = W - k
        obs_sum = sum(self._sec_values.values(), Fraction(0))
        partial_avg = obs_sum / k
        if rem == 0:
            return SettlementWindowState(
                index_id=self.index_id,
                expiry_ts_ms=self.expiry_ts_ms,
                window_seconds=W,
                observed_seconds=k,
                remaining_seconds=0,
                partial_average=partial_avg,
                latest_tick=self._latest_value,
                deterministic_lower=partial_avg,
                deterministic_upper=partial_avg,
                max_remaining_move_frac=Fraction(0),
            )
        # Conservative rational upper bound on sqrt(rem) via ceil(sqrt(rem) * 1000) / 1000.
        sqrt_rem_up = Fraction(math.ceil(math.sqrt(rem) * 1000), 1000)
        delta = min(Fraction(1, 2), self.max_move_per_sqrt_sec * sqrt_rem_up)
        s_lo = self._latest_value * (Fraction(1) - delta)
        s_hi = self._latest_value * (Fraction(1) + delta)
        det_lo = (obs_sum + rem * s_lo) / W
        det_hi = (obs_sum + rem * s_hi) / W
        return SettlementWindowState(
            index_id=self.index_id,
            expiry_ts_ms=self.expiry_ts_ms,
            window_seconds=W,
            observed_seconds=k,
            remaining_seconds=rem,
            partial_average=partial_avg,
            latest_tick=self._latest_value,
            deterministic_lower=det_lo,
            deterministic_upper=det_hi,
            max_remaining_move_frac=delta,
        )


# --------------------------------------------------------------------------- #
# 3. Live Staggered-Deadline Calendar Ladder Engine (Kalshi DatedClashMarket)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class CalendarArbSignal:
    """Exact certified staggered-deadline calendar arbitrage with collateral yield."""

    series_id: str
    signal_mono_ns: int
    expiries_days: tuple[Fraction, ...]
    funded_npv: Fraction
    dual_npv: Fraction
    positions: tuple[tuple[str, Fraction], ...]
    certificate: DatedArbitrageCertificate
    solve_ms: float


def certify_live_calendar_ladder(
    ordered_books: Sequence[LiveBookSnapshot],
    expiry_days: Sequence[Number],
    *,
    series_id: str = "calendar_ladder",
    risk_free_apy: Number = Fraction(45, 1000),  # 4.50% T-bill / SOFR funding benchmark
) -> CalendarArbSignal | None:
    """Certify exact monotone-deadline calendar arbitrage (`E_1 => E_2 => ... => E_m`)
    across live Kalshi/PMUS books with 100%-collateral carry (`3.50%` Kalshi vs `0%` PMUS).
    """
    t0 = time.perf_counter()
    if len(ordered_books) != len(expiry_days) or len(ordered_books) < 2:
        return None
    if any((not b.executable or b.venue is VenueKind.PM_INTL_SIGNAL) for b in ordered_books):
        raise PermissionError("non-executable venue passed to certify_live_calendar_ladder")

    m = len(ordered_books)
    days = tuple(as_fraction(d) for d in expiry_days)
    rf = as_fraction(risk_free_apy)
    horizon_days = max(days)

    # Monotone hitting-time worlds: k in {0..m} = first expiry index where event has occurred (m = never).
    # In world k, event E_j (j in 0..m-1) is True iff j >= k!
    n_worlds = m + 1
    graph = SemanticFactorGraph(
        (n_worlds,),
        ((0,),),
        (tuple((w,) for w in range(n_worlds)),),
    )

    # Discount factor d_{0 -> T_H} = 1 / (1 + rf * H / 365).
    horizon_disc = Fraction(1) / (Fraction(1) + rf * horizon_days / Fraction(365))

    dated_insts: list[DatedInstrument] = []
    default_reinv: dict[int, Fraction] = {}
    for j, (b, t_j) in enumerate(zip(ordered_books, days)):
        step_t = j + 1
        rem_days = max(Fraction(0), horizon_days - t_j)
        # Reinvestment growth factor from T_j to T_H on cash freed at T_j, plus venue carry APY on open leg!
        reinvest = Fraction(1) + rf * rem_days / Fraction(365)
        open_carry_growth = Fraction(1) + b.carry_apy * t_j / Fraction(365)
        default_reinv[step_t] = reinvest * open_carry_growth
        payoffs: list[PayoffInterval] = []
        for k in range(n_worlds):
            val = Fraction(1) if k <= j else Fraction(0)
            payoffs.append(PayoffInterval(val, val))
        inst = Instrument(
            instrument_id=f"{b.venue.value}:{b.market_id}",
            clique=0,
            payoffs=tuple(payoffs),
            book=b.fee_adjusted_ladder,
        )
        dated_insts.append(
            DatedInstrument(
                instrument=inst,
                venue=b.venue,
                settlement_time=step_t,
                collateral_mode=CollateralMode.FULLY_COLLATERALIZED_BINARY,
                executable=b.executable,
            )
        )

    market = DatedClashMarket(
        graph=graph,
        dated_instruments=tuple(dated_insts),
        horizon=m,
        discount_0H=horizon_disc,
        default_reinvestment=default_reinv,
    )
    cert = solve_dated_clash(market)
    pos_list = tuple(
        (b.market_id, cert.net_positions[j])
        for j, b in enumerate(ordered_books)
        if cert.net_positions[j] != 0
    )
    return CalendarArbSignal(
        series_id=series_id,
        signal_mono_ns=max(b.mono_ns for b in ordered_books),
        expiries_days=days,
        funded_npv=cert.funded_npv,
        dual_npv=cert.dual_npv,
        positions=pos_list,
        certificate=cert,
        solve_ms=(time.perf_counter() - t0) * 1000.0,
    )
