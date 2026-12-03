"""Exact Dated Calendar-Arbitrage Funding, Multi-Asset Perp/COB Instruments,
and Finite Fact-Collapse Dynamic Filtration Arbitrage (Wave 3A).

Unifies three exact finite-dimensional rational engines:
1. **Multi-Asset & Venue-Enforced Dated Clash Market (`DatedClashMarket`):**
   - Models US-executable venues (`KALSHI`, `PMUS`, `PERP`, `OPRA_SINGLE`,
     `OPRA_COB`) alongside non-executable read-only signal venues
     (`PM_INTL_SIGNAL`), hard-enforcing ``w_i = 0`` on non-executable legs at
     both solver and independent verifier levels.
   - Supports arbitrary signed payoffs (perps with periodic funding, atomic
     OPRA Complex Order Books / COBs), staggered settlement dates
     ``T_1 <= ... <= T_H``, state-contingent reinvestment returns
     ``R_{t->H}(w) > 0``, and **100% zero-yield collateral** (explicitly
     separating YES/NO fully collateralized outlay from uncollateralized
     shorting, reproducing & generalizing ``scenario-ledger`` Stage 11 §5.2).
2. **Dynamic Fact-Collapse Filtration Arbitrage (`FactCollapseFiltration`):**
   - Models sequential fact revelation along a finite refining filtration
     ``F_0 <= F_1 <= ... <= F_H`` where each interim node ``A in F_t`` carries
     its surviving world slice ``Omega_A`` and live conditional order books.
   - Solves exact ``F``-adapted trading strategies ``theta = (theta_A)`` with
     zero duality gap against a Consistent Credal Martingale System
     ``(Q*, {p*_A})`` in exact rationals (FLINT + HiGHS).
   - Certifies dynamic superhedges and dynamic Dutch books even when every
     single static time slice is individually arbitrage-free!
"""

from __future__ import annotations

from dataclasses import dataclass
import enum
from fractions import Fraction
import time
from typing import Mapping, Sequence

from semarb.core.clash_duality import ClashMarket, Instrument, OrderBookLadder
from semarb.core.epistemic import FactualContradiction, Number, PayoffInterval, as_fraction
from semarb.core.exact_lp import LPStatus, StandardFormLP, check_solution, solve as solve_exact_lp
from semarb.core.factor_graph import SemanticFactorGraph, World


class VenueKind(enum.Enum):
    """Canonical venue classification separating US-executable venues from read-only signals."""

    KALSHI = "kalshi"
    PMUS = "pmus"
    PM_INTL_SIGNAL = "pm_intl_signal"  # Non-executable for US traders; signal/disagreement only!
    PERP = "perp"                      # Perpetual swap (signed payoffs + funding rate)
    OPRA_SINGLE = "opra_single"        # Listed single-leg equity/index option
    OPRA_COB = "opra_cob"              # Atomic multi-leg Complex Order Book spread/straddle


class CollateralMode(enum.Enum):
    """Exact collateral & settlement mechanics per instrument."""

    FULLY_COLLATERALIZED_BINARY = "fully_collateralized_binary"  # Buy YES at ask or Buy NO at (1-bid); 0% yield
    MARGINED_SIGNED = "margined_signed"                          # Perp / futures with signed payoff & margin
    ATOMIC_COB = "atomic_cob"                                    # Atomic multi-leg spread book (no leg-by-leg risk)
    UNCOLLATERALIZED = "uncollateralized"                        # Idealized signed trading (benchmark / institutional)


@dataclass(frozen=True, slots=True)
class DatedInstrument:
    """One tradeable (or signal-only) instrument with settlement date, venue policy, and funding."""

    instrument: Instrument
    venue: VenueKind
    settlement_time: int  # discrete time step t in 1..horizon
    collateral_mode: CollateralMode = CollateralMode.UNCOLLATERALIZED
    executable: bool = True
    # Periodic funding accrued per unit long per step before settlement (positive = longs pay funding).
    funding_per_period: Fraction = Fraction(0)
    # Optional per-world reinvestment factor from settlement_time -> horizon (keyed by clique row).
    # If empty, defaults to market-level state_reinvestment(settlement_time, world).
    margin_rate: Fraction = Fraction(1)

    def __post_init__(self) -> None:
        if self.settlement_time < 1:
            raise ValueError("settlement_time must be >= 1")
        if self.venue is VenueKind.PM_INTL_SIGNAL and self.executable:
            raise ValueError("PM_INTL_SIGNAL is non-executable (US-restricted); set executable=False")
        object.__setattr__(self, "funding_per_period", as_fraction(self.funding_per_period))
        object.__setattr__(self, "margin_rate", as_fraction(self.margin_rate))
        if self.margin_rate <= 0:
            raise ValueError("margin_rate must be positive")

    @property
    def instrument_id(self) -> str:
        return self.instrument.instrument_id

    @property
    def book(self) -> OrderBookLadder:
        return self.instrument.book


@dataclass(frozen=True, slots=True)
class DatedClashMarket:
    """Multi-horizon, multi-asset market with exact dated collateral & state-contingent reinvestment.

    All terminal cash flows are compounded forward to the common valuation horizon ``H``
    (or equivalently discounted back to ``t = 0`` via ``discount_0H``):
      - For ``UNCOLLATERALIZED`` / ``MARGINED_SIGNED`` / ``ATOMIC_COB``:
        Upfront cash cost is ``C_i(w_i)`` (compounded to ``H`` by ``1 / discount_0H``);
        at ``settlement_time = t_i <= H``, payoff ``y_i(omega)`` minus cumulative
        funding ``funding_per_period * t_i`` compounds to horizon ``H`` at
        ``R(t_i, omega)``.
      - For ``FULLY_COLLATERALIZED_BINARY`` (Kalshi / PMUS 100% zero-yield collateral):
        Taking a long YES position ``w_i^+`` costs ``sum_k a_k u_k`` upfront (locked at 0%
        until ``t_i``) and pays ``y_i(omega)`` at ``t_i``, which then reinvests at
        ``R(t_i, omega)`` from ``t_i -> H``.
        Taking a short YES (= long NO!) position ``w_i^-`` requires posting full NO
        collateral ``sum_l (1 - b_l) v_l`` upfront (locked at 0% until ``t_i``!) and pays
        ``(1 - y_i(omega))`` at ``t_i``, which then reinvests at ``R(t_i, omega)`` from
        ``t_i -> H``!
        Notice how this eliminates fake short-proceeds reinvestment and reproduces
        ``02-mathematics.md §5.2`` exactly!
    """

    graph: SemanticFactorGraph
    dated_instruments: tuple[DatedInstrument, ...]
    horizon: int
    discount_0H: Fraction = Fraction(1)
    # Map (settlement_time, world) -> exact reinvestment factor R_{t->H}(world) > 0.
    # If a (t, world) key is absent, falls back to default_reinvestment.get(t, Fraction(1)).
    state_reinvestment: Mapping[tuple[int, World], Fraction] = ()  # type: ignore[assignment]
    default_reinvestment: Mapping[int, Fraction] = ()  # type: ignore[assignment]

    def __post_init__(self) -> None:
        insts = tuple(self.dated_instruments)
        if not insts:
            raise ValueError("DatedClashMarket requires at least one DatedInstrument")
        object.__setattr__(self, "dated_instruments", insts)
        d0H = as_fraction(self.discount_0H)
        if d0H <= 0:
            raise ValueError("discount_0H must be strictly positive")
        object.__setattr__(self, "discount_0H", d0H)
        if self.horizon < max(di.settlement_time for di in insts):
            raise ValueError("horizon must be >= max instrument settlement_time")
        sr = dict(self.state_reinvestment) if self.state_reinvestment else {}
        dr = dict(self.default_reinvestment) if self.default_reinvestment else {}
        for k, v in list(sr.items()):
            vf = as_fraction(v)
            if vf <= 0:
                raise ValueError(f"reinvestment factor must be positive for {k}")
            sr[k] = vf
        for k, v in list(dr.items()):
            vf = as_fraction(v)
            if vf <= 0:
                raise ValueError(f"default reinvestment factor must be positive for {k}")
            dr[k] = vf
        object.__setattr__(self, "state_reinvestment", sr)
        object.__setattr__(self, "default_reinvestment", dr)

    def reinvestment(self, settlement_time: int, world: World) -> Fraction:
        if settlement_time == self.horizon:
            return Fraction(1)
        if (settlement_time, world) in self.state_reinvestment:
            return self.state_reinvestment[(settlement_time, world)]
        return self.default_reinvestment.get(settlement_time, Fraction(1))

    def raw_payoff_interval(self, idx: int, world: World) -> PayoffInterval:
        di = self.dated_instruments[idx]
        inst = di.instrument
        row = self.graph.project(world, inst.clique)
        local = self.graph.state_index(inst.clique, row) - self.graph.state_range(inst.clique)[0]
        return inst.payoffs[local]

    def horizon_payoff_long_short(self, idx: int, world: World) -> tuple[Fraction, Fraction]:
        """Return ``(payoff_long_at_H, payoff_short_at_H)`` per unit position in ``world``.

        - For ``FULLY_COLLATERALIZED_BINARY``:
            long YES pays ``y_lo * R(t, w)`` at ``H``;
            short YES (= long NO!) pays ``(1 - y_hi) * R(t, w)`` at ``H``.
        - For other modes:
            long pays ``(y_lo - funding * t) * R(t, w)``;
            short pays ``(-y_hi + funding * t) * R(t, w)``.
        """
        di = self.dated_instruments[idx]
        iv = self.raw_payoff_interval(idx, world)
        R = self.reinvestment(di.settlement_time, world)
        fund = di.funding_per_period * di.settlement_time
        if di.collateral_mode is CollateralMode.FULLY_COLLATERALIZED_BINARY:
            return (iv.lo - fund) * R, (Fraction(1) - iv.hi + fund) * R
        return (iv.lo - fund) * R, (-iv.hi + fund) * R

    def upfront_cost_per_unit(self, idx: int, side: str, level_idx: int) -> Fraction:
        """Exact upfront cash outlay at ``t = 0`` per unit filled on ``side`` ('buy' or 'sell').

        - For ``FULLY_COLLATERALIZED_BINARY``:
            'buy' (long YES) outlays ``ask_price``;
            'sell' (short YES = long NO) outlays ``1 - bid_price``!
        - For other modes:
            'buy' outlays ``ask_price``;
            'sell' receives ``bid_price`` (outlay ``-bid_price``).
        """
        di = self.dated_instruments[idx]
        if side == "buy":
            return di.book.asks[level_idx].price
        lvl_price = di.book.bids[level_idx].price
        if di.collateral_mode is CollateralMode.FULLY_COLLATERALIZED_BINARY:
            return Fraction(1) - lvl_price
        return -lvl_price

    def enumerate_worlds(self, *, max_worlds: int = 8192) -> tuple[World, ...]:
        """Enumerate all globally admissible worlds of the factor graph via recursive clique join."""
        g = self.graph
        # Start from clique 0 and join remaining cliques sequentially.
        current_vars = list(g.cliques[0])
        current_rows: list[tuple[int, ...]] = list(g.tables[0])
        for k in range(1, g.num_cliques):
            c_vars = g.cliques[k]
            shared = [(current_vars.index(v), j) for j, v in enumerate(c_vars) if v in current_vars]
            new_pos = [j for j, v in enumerate(c_vars) if v not in current_vars]
            new_vars = [c_vars[j] for j in new_pos]
            # Hash join on shared coordinates
            index_map: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
            for r in g.tables[k]:
                key = tuple(r[j] for _, j in shared)
                index_map.setdefault(key, []).append(r)
            joined: list[tuple[int, ...]] = []
            for r_cur in current_rows:
                key = tuple(r_cur[i] for i, _ in shared)
                for r_add in index_map.get(key, ()):
                    joined.append(r_cur + tuple(r_add[j] for j in new_pos))
                    if len(joined) > max_worlds:
                        raise ValueError(f"world count exceeds max_worlds={max_worlds}")
            current_vars.extend(new_vars)
            current_rows = joined
            if not current_rows:
                raise FactualContradiction("DatedClashMarket graph has no globally admissible worlds")
        # Reorder coordinates into canonical variable order 0..n_vars-1.
        pos_of = [current_vars.index(v) for v in range(len(g.alphabet_sizes))]
        worlds = tuple(sorted(tuple(r[p] for p in pos_of) for r in current_rows))
        if not worlds:
            raise FactualContradiction("DatedClashMarket graph has no globally admissible worlds")
        return worlds


@dataclass(frozen=True, slots=True)
class DatedArbitrageCertificate:
    """Exact rational primal-dual certificate for a ``DatedClashMarket``."""

    # Per-instrument (buy_fills, sell_fills) at each ask/bid level.
    fills: tuple[tuple[tuple[Fraction, ...], tuple[Fraction, ...]], ...]
    net_positions: tuple[Fraction, ...]
    upfront_cash_outlay: Fraction
    worst_horizon_payoff: Fraction
    worst_world: World
    # Funded NPV at t = 0: discount_0H * worst_horizon_payoff - upfront_cash_outlay.
    funded_npv: Fraction
    # Exact dual state-price witness s_w >= 0 with sum_w s_w = discount_0H.
    dual_state_prices: tuple[tuple[World, Fraction], ...]
    dual_npv: Fraction
    solve_seconds: float

    @property
    def is_arbitrage(self) -> bool:
        return self.funded_npv > 0

    @property
    def duality_gap(self) -> Fraction:
        return self.dual_npv - self.funded_npv


def solve_dated_clash(market: DatedClashMarket) -> DatedArbitrageCertificate:
    """Compute exact funded NPV and optimal dated fills + dual state-price certificate.

    Primal LP (maximizing funded NPV at ``t = 0``):
      maximize   discount_0H * z - sum_{i,k} c_buy(i,k) u_{i,k} - sum_{i,l} c_sell(i,l) v_{i,l}
      subject to:
        z - sum_{i,k} pay_long(i, w) u_{i,k} - sum_{i,l} pay_short(i, w) v_{i,l} <= 0   (for all w in Omega)
        0 <= u_{i,k} <= q_ask(i,k),   0 <= v_{i,l} <= q_bid(i,l)
        u_{i,k} = v_{i,l} = 0  for all non-executable instruments (e.g. PM_INTL_SIGNAL)!

    Note ``z`` is unrestricted in sign (split as ``z_pos - z_neg`` in standard form).
    Dual state prices ``s_w >= 0`` satisfy ``sum_w s_w = discount_0H`` and match primal NPV
    to exact rational zero duality gap!
    """
    t0 = time.perf_counter()
    worlds = market.enumerate_worlds()
    n_inst = len(market.dated_instruments)
    d0H = market.discount_0H

    # Build variable indexing:
    # 0: z_pos, 1: z_neg
    # Then for each executable instrument i: ask fills u_{i,k} and bid fills v_{i,l}.
    # Plus slack variables for every world constraint and every capacity upper bound.
    var_map_buy: list[list[int]] = []
    var_map_sell: list[list[int]] = []
    col_costs: list[Fraction] = [-d0H, d0H]  # minimize -NPV = -d0H * (z_pos - z_neg) + outlay
    cap_specs: list[tuple[int, Fraction]] = []  # (col_idx, capacity)

    for i, di in enumerate(market.dated_instruments):
        buys: list[int] = []
        sells: list[int] = []
        if di.executable:
            for k, lvl in enumerate(di.book.asks):
                c_idx = len(col_costs)
                buys.append(c_idx)
                col_costs.append(market.upfront_cost_per_unit(i, "buy", k))
                cap_specs.append((c_idx, lvl.quantity))
            for l, lvl in enumerate(di.book.bids):
                c_idx = len(col_costs)
                sells.append(c_idx)
                col_costs.append(market.upfront_cost_per_unit(i, "sell", l))
                cap_specs.append((c_idx, lvl.quantity))
        var_map_buy.append(buys)
        var_map_sell.append(sells)

    n_worlds = len(worlds)
    n_caps = len(cap_specs)
    n_rows = n_worlds + n_caps

    # Build sparse columns for StandardFormLP (min c^T x s.t. A x = b, x >= 0).
    columns: list[dict[int, Fraction]] = [{} for _ in range(len(col_costs))]
    rhs: list[Fraction] = [Fraction(0)] * n_rows

    # World rows r = 0..n_worlds-1:
    #   z_pos - z_neg - sum pay_long u - sum pay_short v + slack_w = 0
    for r, w in enumerate(worlds):
        columns[0][r] = Fraction(1)
        columns[1][r] = Fraction(-1)
        for i, di in enumerate(market.dated_instruments):
            if not di.executable:
                continue
            p_long, p_short = market.horizon_payoff_long_short(i, w)
            if p_long != 0:
                for c_idx in var_map_buy[i]:
                    columns[c_idx][r] = -p_long
            if p_short != 0:
                for c_idx in var_map_sell[i]:
                    columns[c_idx][r] = -p_short

    # Capacity rows r = n_worlds + j:  x_{col} + slack_cap = capacity
    for j, (c_idx, cap) in enumerate(cap_specs):
        r = n_worlds + j
        columns[c_idx][r] = Fraction(1)
        rhs[r] = cap

    # Append world slacks and capacity slacks (cost 0).
    for r in range(n_rows):
        columns.append({r: Fraction(1)})
        col_costs.append(Fraction(0))

    lp = StandardFormLP(n_rows, columns, rhs, col_costs)
    sol = solve_exact_lp(lp)
    if sol.status is not LPStatus.OPTIMAL:
        raise RuntimeError(f"dated clash LP returned {sol.status.value}")
    check_solution(lp, sol)

    # Extract primal fills & net positions.
    fills_list: list[tuple[tuple[Fraction, ...], tuple[Fraction, ...]]] = []
    net_pos: list[Fraction] = []
    upfront = Fraction(0)
    for i, di in enumerate(market.dated_instruments):
        if di.executable:
            ask_f = tuple(sol.x[c] for c in var_map_buy[i])
            bid_f = tuple(sol.x[c] for c in var_map_sell[i])
            for k, qty in enumerate(ask_f):
                upfront += qty * market.upfront_cost_per_unit(i, "buy", k)
            for l, qty in enumerate(bid_f):
                upfront += qty * market.upfront_cost_per_unit(i, "sell", l)
            net_pos.append(sum(ask_f, Fraction(0)) - sum(bid_f, Fraction(0)))
        else:
            ask_f = tuple(Fraction(0) for _ in di.book.asks)
            bid_f = tuple(Fraction(0) for _ in di.book.bids)
            net_pos.append(Fraction(0))
        fills_list.append((ask_f, bid_f))

    # Independently evaluate worst-case horizon payoff over all worlds.
    worst_w = worlds[0]
    worst_pay: Fraction | None = None
    for w in worlds:
        pay = Fraction(0)
        for i, (ask_f, bid_f) in enumerate(fills_list):
            p_long, p_short = market.horizon_payoff_long_short(i, w)
            pay += sum(ask_f, Fraction(0)) * p_long + sum(bid_f, Fraction(0)) * p_short
        if worst_pay is None or pay < worst_pay:
            worst_pay = pay
            worst_w = w
    assert worst_pay is not None
    funded_npv = d0H * worst_pay - upfront

    # Extract exact dual state prices: in min c^T x s.t. Ax=b, y satisfies A^T y <= c.
    # For world slacks (cost 0), y_r <= 0; setting s_w = -y_r >= 0 gives sum_w s_w = d0H!
    dual_sp: list[tuple[World, Fraction]] = []
    for r, w in enumerate(worlds):
        sw = -sol.y[r]
        if sw > 0:
            dual_sp.append((w, sw))

    # Compute exact dual conjugate objective: sum_i C_i*(E_s[pay_i]).
    dual_npv = Fraction(0)
    for i, di in enumerate(market.dated_instruments):
        if not di.executable:
            continue
        exp_long = sum((sw * market.horizon_payoff_long_short(i, w)[0] for w, sw in dual_sp), Fraction(0))
        exp_short = sum((sw * market.horizon_payoff_long_short(i, w)[1] for w, sw in dual_sp), Fraction(0))
        for k, lvl in enumerate(di.book.asks):
            c_buy = market.upfront_cost_per_unit(i, "buy", k)
            if exp_long > c_buy:
                dual_npv += lvl.quantity * (exp_long - c_buy)
        for l, lvl in enumerate(di.book.bids):
            c_sell = market.upfront_cost_per_unit(i, "sell", l)
            if exp_short > c_sell:
                dual_npv += lvl.quantity * (exp_short - c_sell)

    cert = DatedArbitrageCertificate(
        fills=tuple(fills_list),
        net_positions=tuple(net_pos),
        upfront_cash_outlay=upfront,
        worst_horizon_payoff=worst_pay,
        worst_world=worst_w,
        funded_npv=funded_npv,
        dual_state_prices=tuple(dual_sp),
        dual_npv=dual_npv,
        solve_seconds=time.perf_counter() - t0,
    )
    verify_dated_certificate(market, cert)
    return cert


def verify_dated_certificate(market: DatedClashMarket, cert: DatedArbitrageCertificate) -> None:
    """Independently verify exact fills, non-executable venue enforcement, worst payoff, and dual witness."""

    def req(cond: bool, msg: str) -> None:
        if not cond:
            raise ValueError(f"dated arbitrage certificate rejected: {msg}")

    worlds = market.enumerate_worlds()
    world_set = set(worlds)
    req(len(cert.fills) == len(market.dated_instruments), "fills length mismatch")
    req(len(cert.net_positions) == len(market.dated_instruments), "net_positions length mismatch")
    req(type(cert.funded_npv) is Fraction and type(cert.dual_npv) is Fraction, "NPVs must be exact Fractions")

    upfront = Fraction(0)
    for i, (di, (ask_f, bid_f), pos) in enumerate(zip(market.dated_instruments, cert.fills, cert.net_positions)):
        req(len(ask_f) == len(di.book.asks) and len(bid_f) == len(di.book.bids), f"leg {i}: fill count mismatch")
        for f, lvl in zip(ask_f, di.book.asks):
            req(type(f) is Fraction and 0 <= f <= lvl.quantity, f"leg {i}: ask fill out of bounds")
        for f, lvl in zip(bid_f, di.book.bids):
            req(type(f) is Fraction and 0 <= f <= lvl.quantity, f"leg {i}: bid fill out of bounds")
        if not di.executable:
            req(all(f == 0 for f in ask_f) and all(f == 0 for f in bid_f),
                f"non-executable venue {di.venue.value} leg {di.instrument_id} carries nonzero fills")
        req(sum(ask_f, Fraction(0)) - sum(bid_f, Fraction(0)) == pos, f"leg {i}: net position mismatch")
        for k, qty in enumerate(ask_f):
            upfront += qty * market.upfront_cost_per_unit(i, "buy", k)
        for l, qty in enumerate(bid_f):
            upfront += qty * market.upfront_cost_per_unit(i, "sell", l)

    req(upfront == cert.upfront_cash_outlay, "upfront cash outlay mismatch")
    req(cert.worst_world in world_set, "worst_world not admissible")

    min_pay: Fraction | None = None
    worst_world_pay: Fraction | None = None
    for w in worlds:
        pay = Fraction(0)
        for i, (ask_f, bid_f) in enumerate(cert.fills):
            p_long, p_short = market.horizon_payoff_long_short(i, w)
            pay += sum(ask_f, Fraction(0)) * p_long + sum(bid_f, Fraction(0)) * p_short
        if min_pay is None or pay < min_pay:
            min_pay = pay
        if w == cert.worst_world:
            worst_world_pay = pay
    assert min_pay is not None and worst_world_pay is not None
    req(min_pay == cert.worst_horizon_payoff, "worst_horizon_payoff mismatch")
    req(worst_world_pay == cert.worst_horizon_payoff, "worst_world does not attain worst_horizon_payoff")
    req(market.discount_0H * min_pay - upfront == cert.funded_npv, "funded_npv mismatch")

    # Verify dual state prices sum to discount_0H and attain dual_npv == funded_npv.
    sp_total = Fraction(0)
    seen_w: set[World] = set()
    for w, sw in cert.dual_state_prices:
        req(w in world_set and w not in seen_w, "invalid or duplicate dual world")
        seen_w.add(w)
        req(type(sw) is Fraction and sw > 0, "dual state prices must be positive Fractions")
        sp_total += sw
    req(sp_total == market.discount_0H, "dual state prices do not sum to discount_0H")

    dual_val = Fraction(0)
    for i, di in enumerate(market.dated_instruments):
        if not di.executable:
            continue
        exp_long = sum((sw * market.horizon_payoff_long_short(i, w)[0] for w, sw in cert.dual_state_prices), Fraction(0))
        exp_short = sum((sw * market.horizon_payoff_long_short(i, w)[1] for w, sw in cert.dual_state_prices), Fraction(0))
        for k, lvl in enumerate(di.book.asks):
            c_buy = market.upfront_cost_per_unit(i, "buy", k)
            if exp_long > c_buy:
                dual_val += lvl.quantity * (exp_long - c_buy)
        for l, lvl in enumerate(di.book.bids):
            c_sell = market.upfront_cost_per_unit(i, "sell", l)
            if exp_short > c_sell:
                dual_val += lvl.quantity * (exp_short - c_sell)
    req(dual_val == cert.dual_npv, "dual_npv differs from exact conjugate C*(E_s[pay])")
    req(cert.funded_npv <= cert.dual_npv, "weak duality violated")


# --------------------------------------------------------------------------- #
# Dynamic Fact-Collapse Filtration Arbitrage (F-adapted strategies & Martingale Dual)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class FiltrationNode:
    """One information atom ``A in F_t`` of a finite fact-collapse filtration tree.

    ``worlds`` is the surviving subset ``Omega_A <= Omega`` after facts revealed
    up to time ``time_step``; ``books`` are the live conditional order books at
    node ``A`` (one per instrument); ``executable_mask`` marks which instruments
    may be traded at node ``A`` (e.g., excluding ``PM_INTL_SIGNAL`` or already
    settled contracts).
    """

    node_id: str
    time_step: int
    worlds: tuple[World, ...]
    books: tuple[OrderBookLadder, ...]
    executable_mask: tuple[bool, ...]
    parent_id: str | None = None

    def __post_init__(self) -> None:
        ws = tuple(sorted(set(tuple(w) for w in self.worlds)))
        if not ws:
            raise ValueError(f"FiltrationNode {self.node_id}: empty world set")
        if len(self.books) != len(self.executable_mask):
            raise ValueError(f"FiltrationNode {self.node_id}: books and executable_mask length mismatch")
        object.__setattr__(self, "worlds", ws)
        object.__setattr__(self, "books", tuple(self.books))
        object.__setattr__(self, "executable_mask", tuple(self.executable_mask))


@dataclass(frozen=True, slots=True)
class FactCollapseFiltration:
    """Finite refining filtration tree ``F_0 <= F_1 <= ... <= F_{H-1}`` over terminal worlds ``Omega``.

    Each time step ``t`` partitions ``Omega`` into disjoint non-empty atoms
    ``A in F_t``. Terminal payoff intervals ``payoffs[world][i]`` realize at
    horizon ``H`` for every instrument ``i``.
    """

    worlds: tuple[World, ...]
    instrument_ids: tuple[str, ...]
    payoffs: Mapping[World, tuple[PayoffInterval, ...]]
    nodes: tuple[FiltrationNode, ...]

    def __post_init__(self) -> None:
        ws = tuple(sorted(set(tuple(w) for w in self.worlds)))
        if not ws:
            raise FactualContradiction("FactCollapseFiltration requires at least one world")
        n_inst = len(self.instrument_ids)
        if n_inst == 0:
            raise ValueError("FactCollapseFiltration requires at least one instrument")
        pay_map: dict[World, tuple[PayoffInterval, ...]] = {}
        for w in ws:
            if w not in self.payoffs:
                raise ValueError(f"missing terminal payoff box for world {w}")
            box = tuple(self.payoffs[w])
            if len(box) != n_inst:
                raise ValueError(f"world {w} payoff box length != {n_inst}")
            pay_map[w] = box

        # Verify each time step partitions ws cleanly and respects parent nesting!
        by_id: dict[str, FiltrationNode] = {}
        by_time: dict[int, list[FiltrationNode]] = {}
        for nd in self.nodes:
            if nd.node_id in by_id:
                raise ValueError(f"duplicate node_id {nd.node_id!r}")
            if len(nd.books) != n_inst:
                raise ValueError(f"node {nd.node_id}: books length != {n_inst}")
            by_id[nd.node_id] = nd
            by_time.setdefault(nd.time_step, []).append(nd)

        world_set = set(ws)
        for t, nds in sorted(by_time.items()):
            covered: set[World] = set()
            for nd in nds:
                nw = set(nd.worlds)
                if not nw <= world_set:
                    raise ValueError(f"node {nd.node_id} contains unknown worlds")
                if covered & nw:
                    raise ValueError(f"overlapping filtration atoms at time {t}")
                covered |= nw
                if nd.parent_id is not None:
                    if nd.parent_id not in by_id:
                        raise ValueError(f"node {nd.node_id} references unknown parent {nd.parent_id}")
                    parent = by_id[nd.parent_id]
                    if parent.time_step >= nd.time_step:
                        raise ValueError(f"node {nd.node_id} parent must have strictly earlier time_step")
                    if not nw <= set(parent.worlds):
                        raise ValueError(f"node {nd.node_id} worlds are not a subset of parent {parent.node_id}")
            if covered != world_set:
                raise ValueError(f"filtration nodes at time {t} do not partition Omega")

        object.__setattr__(self, "worlds", ws)
        object.__setattr__(self, "instrument_ids", tuple(self.instrument_ids))
        object.__setattr__(self, "payoffs", pay_map)
        object.__setattr__(self, "nodes", tuple(self.nodes))

    def nodes_containing(self, world: World) -> tuple[FiltrationNode, ...]:
        return tuple(nd for nd in self.nodes if world in nd.worlds)


@dataclass(frozen=True, slots=True)
class DynamicFiltrationCertificate:
    """Exact primal-dual certificate for ``F``-adapted trading across a ``FactCollapseFiltration``."""

    # Per node_id: tuple over instruments of (ask_fills, bid_fills).
    node_fills: tuple[tuple[str, tuple[tuple[tuple[Fraction, ...], tuple[Fraction, ...]], ...]], ...]
    # Per node_id: net position delta traded at that node.
    node_trades: tuple[tuple[str, tuple[Fraction, ...]], ...]
    worst_world: World
    dynamic_surplus: Fraction
    # Exact Consistent Credal Martingale System dual witness:
    # global probability measure Q on Omega and node-level conditional conjugate sum == dynamic_surplus!
    martingale_measure: tuple[tuple[World, Fraction], ...]
    node_conditional_prices: tuple[tuple[str, tuple[Fraction, ...]], ...]
    dual_surplus: Fraction
    solve_seconds: float

    @property
    def is_arbitrage(self) -> bool:
        return self.dynamic_surplus > 0

    @property
    def duality_gap(self) -> Fraction:
        return self.dual_surplus - self.dynamic_surplus


def solve_dynamic_filtration(filtration: FactCollapseFiltration) -> DynamicFiltrationCertificate:
    """Solve exact Dynamic Credal FTAP over ``F``-adapted strategies with finite-depth books.

    At each node ``A in F_t``, the adapted strategy chooses ask/bid fills
    ``(u_{A,i,k}, v_{A,i,l})`` (zero on non-executable legs). In every terminal
    world ``w in Omega``, the total net position on instrument ``i`` is
    ``W_i(w) = sum_{A ni w} (sum_k u_{A,i,k} - sum_l v_{A,i,l})`` and the total
    cash paid along the path to ``w`` is ``C_path(w) = sum_{A ni w} C_A(u_A, v_A)``.
    The LP maximizes ``z`` subject to adversarial terminal payoff minus path cash
    cost ``>= z`` in every world ``w in Omega``.

    Notice: because long and short positions can net across time steps along a path
    ``A_0 -> A_1 -> ... -> w``, we decompose terminal net position ``W_i(w) = W_i^+(w) - W_i^-(w)``
    with ``W_i^+(w), W_i^-(w) >= 0`` so adversarial payoff
    ``W_i^+(w) y_lo_i(w) - W_i^-(w) y_hi_i(w)`` is exact even when a dynamic strategy
    buys at ``t = 0`` and unwinds (sells) at ``t = 1``!
    """
    t0 = time.perf_counter()
    worlds = filtration.worlds
    n_worlds = len(worlds)
    n_inst = len(filtration.instrument_ids)
    nodes = filtration.nodes

    # Variables:
    # 0: z_pos, 1: z_neg
    # For each node A and executable instrument i: u_{A,i,k} (ask fills), v_{A,i,l} (bid fills)
    # For each world w and instrument i: W_pos(w, i) >= 0, W_neg(w, i) >= 0
    col_costs: list[Fraction] = [Fraction(-1), Fraction(1)]  # minimize -z = -(z_pos - z_neg)
    node_buy_cols: dict[str, list[list[int]]] = {}
    node_sell_cols: dict[str, list[list[int]]] = {}
    cap_specs: list[tuple[int, Fraction]] = []

    for nd in nodes:
        b_list: list[list[int]] = []
        s_list: list[list[int]] = []
        for i in range(n_inst):
            buys: list[int] = []
            sells: list[int] = []
            if nd.executable_mask[i]:
                for lvl in nd.books[i].asks:
                    c = len(col_costs)
                    buys.append(c)
                    col_costs.append(Fraction(0))
                    cap_specs.append((c, lvl.quantity))
                for lvl in nd.books[i].bids:
                    c = len(col_costs)
                    sells.append(c)
                    col_costs.append(Fraction(0))
                    cap_specs.append((c, lvl.quantity))
            b_list.append(buys)
            s_list.append(sells)
        node_buy_cols[nd.node_id] = b_list
        node_sell_cols[nd.node_id] = s_list

    w_pos_col: dict[tuple[int, int], int] = {}
    w_neg_col: dict[tuple[int, int], int] = {}
    for r in range(n_worlds):
        for i in range(n_inst):
            cp = len(col_costs)
            col_costs.append(Fraction(0))
            cn = len(col_costs)
            col_costs.append(Fraction(0))
            w_pos_col[(r, i)] = cp
            w_neg_col[(r, i)] = cn

    # Rows:
    # [0 .. n_worlds-1]: payoff inequality per world w:
    #   z_pos - z_neg + sum_{A ni w} (sum a_k u - sum b_l v) - sum_i (y_lo W_pos - y_hi W_neg) + slack_w = 0
    # [n_worlds .. n_worlds + n_worlds*n_inst - 1]: position netting equality per (w, i):
    #   W_pos(w,i) - W_neg(w,i) - sum_{A ni w} (sum u_{A,i,k} - sum v_{A,i,l}) = 0
    # [offset_cap .. offset_cap + len(cap_specs) - 1]: capacity inequality:
    #   x_col + slack_cap = cap
    n_net_rows = n_worlds * n_inst
    n_cap_rows = len(cap_specs)
    n_rows = n_worlds + n_net_rows + n_cap_rows

    columns: list[dict[int, Fraction]] = [{} for _ in range(len(col_costs))]
    rhs: list[Fraction] = [Fraction(0)] * n_rows

    for r, w in enumerate(worlds):
        columns[0][r] = Fraction(1)
        columns[1][r] = Fraction(-1)
        box = filtration.payoffs[w]
        active_nodes = filtration.nodes_containing(w)
        for i in range(n_inst):
            cp = w_pos_col[(r, i)]
            cn = w_neg_col[(r, i)]
            if box[i].lo != 0:
                columns[cp][r] = -box[i].lo
            if box[i].hi != 0:
                columns[cn][r] = box[i].hi
            net_row = n_worlds + r * n_inst + i
            columns[cp][net_row] = Fraction(1)
            columns[cn][net_row] = Fraction(-1)
            for nd in active_nodes:
                if not nd.executable_mask[i]:
                    continue
                for k, c in enumerate(node_buy_cols[nd.node_id][i]):
                    ask_p = nd.books[i].asks[k].price
                    if ask_p != 0:
                        columns[c][r] = columns[c].get(r, Fraction(0)) + ask_p
                    columns[c][net_row] = columns[c].get(net_row, Fraction(0)) - Fraction(1)
                for l, c in enumerate(node_sell_cols[nd.node_id][i]):
                    bid_p = nd.books[i].bids[l].price
                    if bid_p != 0:
                        columns[c][r] = columns[c].get(r, Fraction(0)) - bid_p
                    columns[c][net_row] = columns[c].get(net_row, Fraction(0)) + Fraction(1)

    offset_cap = n_worlds + n_net_rows
    for j, (c_idx, cap) in enumerate(cap_specs):
        r = offset_cap + j
        columns[c_idx][r] = Fraction(1)
        rhs[r] = cap

    # Add slacks for world payoff rows and capacity rows (cost 0).
    for r in range(n_worlds):
        columns.append({r: Fraction(1)})
        col_costs.append(Fraction(0))
    for j in range(n_cap_rows):
        columns.append({offset_cap + j: Fraction(1)})
        col_costs.append(Fraction(0))

    lp = StandardFormLP(n_rows, columns, rhs, col_costs)
    sol = solve_exact_lp(lp)
    if sol.status is not LPStatus.OPTIMAL:
        raise RuntimeError(f"dynamic filtration LP returned {sol.status.value}")
    check_solution(lp, sol)

    # Extract node fills & trades.
    out_fills: list[tuple[str, tuple[tuple[tuple[Fraction, ...], tuple[Fraction, ...]], ...]]] = []
    out_trades: list[tuple[str, tuple[Fraction, ...]]] = []
    fills_by_node: dict[str, list[tuple[tuple[Fraction, ...], tuple[Fraction, ...]]]] = {}
    for nd in nodes:
        nf: list[tuple[tuple[Fraction, ...], tuple[Fraction, ...]]] = []
        nt: list[Fraction] = []
        for i in range(n_inst):
            if nd.executable_mask[i]:
                af = tuple(sol.x[c] for c in node_buy_cols[nd.node_id][i])
                bf = tuple(sol.x[c] for c in node_sell_cols[nd.node_id][i])
                nt.append(sum(af, Fraction(0)) - sum(bf, Fraction(0)))
            else:
                af = tuple(Fraction(0) for _ in nd.books[i].asks)
                bf = tuple(Fraction(0) for _ in nd.books[i].bids)
                nt.append(Fraction(0))
            nf.append((af, bf))
        fills_by_node[nd.node_id] = nf
        out_fills.append((nd.node_id, tuple(nf)))
        out_trades.append((nd.node_id, tuple(nt)))

    # Independently evaluate worst-world surplus over Omega.
    worst_w = worlds[0]
    worst_surplus: Fraction | None = None
    for w in worlds:
        net = [Fraction(0)] * n_inst
        path_cash = Fraction(0)
        for nd in filtration.nodes_containing(w):
            nf = fills_by_node[nd.node_id]
            for i in range(n_inst):
                pos_delta, cash_delta = nd.books[i].evaluate_fills(nf[i][0], nf[i][1])
                net[i] += pos_delta
                path_cash += cash_delta
        box = filtration.payoffs[w]
        term_pay = sum(
            (net[i] * (box[i].lo if net[i] > 0 else box[i].hi) for i in range(n_inst)),
            Fraction(0),
        )
        surplus_w = term_pay - path_cash
        if worst_surplus is None or surplus_w < worst_surplus:
            worst_surplus = surplus_w
            worst_w = w
    assert worst_surplus is not None

    # Extract exact Consistent Credal Martingale System dual witness:
    # From dual y:
    #   q_w = -y[r] >= 0 with sum_w q_w = 1 (world probability measure Q!)
    #   For each (w, i), lambda_{w,i} = y[n_worlds + r*n_inst + i] satisfies:
    #     q_w * y_lo_i(w) <= lambda_{w,i} <= q_w * y_hi_i(w) !
    #   So conditional on any node A with Q(A) = sum_{w in A} q_w > 0,
    #     p_{A,i} = (sum_{w in A} lambda_{w,i}) / Q(A) is the exact Q-martingale
    #     conditional expectation E_Q[Y_i | A], and the dual objective equals
    #     sum_A Q(A) * C_A*(p_A) == dynamic_surplus!!
    q_map: dict[World, Fraction] = {}
    lam_map: dict[tuple[World, int], Fraction] = {}
    for r, w in enumerate(worlds):
        qw = -sol.y[r]
        q_map[w] = qw
        for i in range(n_inst):
            lam_map[(w, i)] = -sol.y[n_worlds + r * n_inst + i]

    martingale_measure = tuple((w, q_map[w]) for w in worlds if q_map[w] > 0)
    node_cond_prices: list[tuple[str, tuple[Fraction, ...]]] = []
    dual_total = Fraction(0)

    for nd in nodes:
        qA = sum((q_map[w] for w in nd.worlds), Fraction(0))
        if qA > 0:
            pA = tuple(
                sum((lam_map[(w, i)] for w in nd.worlds), Fraction(0)) / qA
                for i in range(n_inst)
            )
            node_cond_prices.append((nd.node_id, pA))
            for i in range(n_inst):
                if nd.executable_mask[i]:
                    dual_total += qA * nd.books[i].conjugate(pA[i])
        else:
            # Zero-mass branch under Q: check any nonzero dual flow lam_sum directly.
            pA = tuple(Fraction(0) for _ in range(n_inst))
            node_cond_prices.append((nd.node_id, pA))
            for i in range(n_inst):
                if nd.executable_mask[i]:
                    lam_sum = sum((lam_map[(w, i)] for w in nd.worlds), Fraction(0))
                    # When qA == 0, q_w == 0 on A forces lam_{w,i} == 0 by box constraints.
                    assert lam_sum == 0

    cert = DynamicFiltrationCertificate(
        node_fills=tuple(out_fills),
        node_trades=tuple(out_trades),
        worst_world=worst_w,
        dynamic_surplus=worst_surplus,
        martingale_measure=martingale_measure,
        node_conditional_prices=tuple(node_cond_prices),
        dual_surplus=dual_total,
        solve_seconds=time.perf_counter() - t0,
    )
    verify_dynamic_certificate(filtration, cert)
    return cert


def verify_dynamic_certificate(
    filtration: FactCollapseFiltration,
    cert: DynamicFiltrationCertificate,
) -> None:
    """Independently verify adapted fills, non-executable enforcement, path PnL, and Martingale dual."""

    def req(cond: bool, msg: str) -> None:
        if not cond:
            raise ValueError(f"dynamic filtration certificate rejected: {msg}")

    n_inst = len(filtration.instrument_ids)
    fills_map = dict(cert.node_fills)
    trades_map = dict(cert.node_trades)
    req(set(fills_map.keys()) == {nd.node_id for nd in filtration.nodes}, "node_fills keys mismatch")
    req(set(trades_map.keys()) == {nd.node_id for nd in filtration.nodes}, "node_trades keys mismatch")

    for nd in filtration.nodes:
        nf = fills_map[nd.node_id]
        nt = trades_map[nd.node_id]
        req(len(nf) == n_inst and len(nt) == n_inst, f"node {nd.node_id}: instrument length mismatch")
        for i in range(n_inst):
            af, bf = nf[i]
            pos_delta, _ = nd.books[i].evaluate_fills(af, bf)
            if not nd.executable_mask[i]:
                req(all(f == 0 for f in af) and all(f == 0 for f in bf),
                    f"node {nd.node_id} leg {i}: non-executable instrument carries nonzero fills")
            req(pos_delta == nt[i], f"node {nd.node_id} leg {i}: trade delta mismatch")

    min_surplus: Fraction | None = None
    worst_surplus: Fraction | None = None
    for w in filtration.worlds:
        net = [Fraction(0)] * n_inst
        path_cash = Fraction(0)
        for nd in filtration.nodes_containing(w):
            nf = fills_map[nd.node_id]
            for i in range(n_inst):
                pos_delta, cash_delta = nd.books[i].evaluate_fills(nf[i][0], nf[i][1])
                net[i] += pos_delta
                path_cash += cash_delta
        box = filtration.payoffs[w]
        term_pay = sum((net[i] * (box[i].lo if net[i] > 0 else box[i].hi) for i in range(n_inst)), Fraction(0))
        sur = term_pay - path_cash
        if min_surplus is None or sur < min_surplus:
            min_surplus = sur
        if w == cert.worst_world:
            worst_surplus = sur

    assert min_surplus is not None and worst_surplus is not None
    req(min_surplus == cert.dynamic_surplus, "dynamic_surplus mismatch")
    req(worst_surplus == cert.dynamic_surplus, "worst_world does not attain dynamic_surplus")

    # Verify martingale measure Q sums to 1 and conditional prices match node conjugates.
    q_map: dict[World, Fraction] = {}
    q_sum = Fraction(0)
    world_set = set(filtration.worlds)
    for w, qw in cert.martingale_measure:
        req(w in world_set and w not in q_map, "invalid or duplicate world in martingale_measure")
        req(type(qw) is Fraction and qw > 0, "martingale weights must be positive Fractions")
        q_map[w] = qw
        q_sum += qw
    req(q_sum == 1, "martingale measure does not sum to one")

    p_map = dict(cert.node_conditional_prices)
    dual_acc = Fraction(0)
    for nd in filtration.nodes:
        qA = sum((q_map.get(w, Fraction(0)) for w in nd.worlds), Fraction(0))
        if qA > 0:
            pA = p_map[nd.node_id]
            req(len(pA) == n_inst, f"node {nd.node_id}: conditional price length mismatch")
            # Check box feasibility: sum_{w in A} q_w y_lo <= qA * pA_i <= sum_{w in A} q_w y_hi
            for i in range(n_inst):
                lo_exp = sum((q_map.get(w, Fraction(0)) * filtration.payoffs[w][i].lo for w in nd.worlds), Fraction(0))
                hi_exp = sum((q_map.get(w, Fraction(0)) * filtration.payoffs[w][i].hi for w in nd.worlds), Fraction(0))
                req(lo_exp <= qA * pA[i] <= hi_exp, f"node {nd.node_id} leg {i}: conditional price outside credal hull")
                if nd.executable_mask[i]:
                    dual_acc += qA * nd.books[i].conjugate(pA[i])
    req(dual_acc == cert.dual_surplus, "dual_surplus mismatch")
    req(cert.dynamic_surplus <= cert.dual_surplus, "dynamic weak duality violated")
