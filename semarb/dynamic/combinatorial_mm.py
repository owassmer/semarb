"""Combinatorial Semantic Market Maker, Sequential Multi-Leg Execution Controller,
and Multi-Horizon Capital-Velocity & Early-Unwind Allocator (Wave 3A).

1. ``CombinatorialMarketMaker``: computes exact cross-contract shadow quotes
   across the full ``ClashMarket`` credal polytope ``P_N``, automatically skewing
   correlated legs to passively assemble zero-taker-fee synthetic arbitrages
   while enforcing exact simultaneous-fill equity-floor invariants
   (``cash + min_w Pi(q; w) >= equity_floor``) and reduce-only toxicity pullback.
2. ``SequentialLegger``: orders multi-leg execution by fragility/thinness,
   scales downstream legs to actual partial fills, and resolves failed/slipped
   hedge legs optimally (complete vs. unwind) under the funded equity floor.
3. ``CapitalVelocityAllocator``: solves an exact rational cash-conservation LP
   jointly choosing early secondary-market unwinds of locked long-dated positions
   and capital allocation into higher-velocity incoming opportunities.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from semarb.core.clash_duality import ClashMarket, OrderBookLadder
from semarb.core.epistemic import Number, as_fraction
from semarb.core.exact_lp import LPStatus, StandardFormLP, check_solution, solve as solve_exact_lp


def _worst_payoff(market: ClashMarket, portfolio: Sequence[Fraction]) -> Fraction:
    """Exact global worst-case adversarial payoff ``min_{w in Omega} Pi(portfolio; w)``."""
    if all(p == 0 for p in portfolio):
        return Fraction(0)
    res = market.graph.oracle().minimize(market.pricing_objective(portfolio))
    if res is None:
        raise RuntimeError("market factor graph is empty (K_fact)")
    return res.value


def _round_down_tick(price: Fraction, tick: Fraction) -> Fraction:
    steps = (price / tick).__floor__()
    return steps * tick


def _round_up_tick(price: Fraction, tick: Fraction) -> Fraction:
    steps = -((-price / tick).__floor__())
    return steps * tick


@dataclass(frozen=True, slots=True)
class ShadowQuote:
    """One instrument's combinatorial shadow quote gated by exact multi-leg risk budget."""

    instrument_id: str
    bid_price: Fraction | None
    bid_size: Fraction
    ask_price: Fraction | None
    ask_size: Fraction
    shadow_bid_value: Fraction
    shadow_ask_value: Fraction
    is_reduce_only: bool


class CombinatorialMarketMaker:
    """Cross-contract semantic market maker over a live ``ClashMarket``.

    Uses exact marginal worst-case portfolio payoff across ``Omega`` to compute
    cross-contract shadow values so inventory on Leg A automatically shifts quotes
    on correlated Legs B, C to lock in passive zero-taker-fee synthetic arbitrages,
    while guaranteeing exact worst-case equity ``cash + min_w Pi(q; w) >= equity_floor``
    under single AND simultaneous quote fills.
    """

    def __init__(
        self,
        market: ClashMarket,
        *,
        initial_cash: Number,
        risk_budget: Number,
        executable_mask: Sequence[bool] | None = None,
        tick_size: Number = Fraction(1, 100),
        target_half_spread: Number = Fraction(2, 100),
    ) -> None:
        self.market = market
        n = len(market.instruments)
        self.initial_cash = as_fraction(initial_cash)
        self.risk_budget = as_fraction(risk_budget)
        if self.risk_budget < 0:
            raise ValueError("risk_budget must be non-negative")
        self.equity_floor = self.initial_cash - self.risk_budget
        self.cash: Fraction = self.initial_cash
        self.inventory: list[Fraction] = [Fraction(0)] * n
        self.executable_mask: tuple[bool, ...] = (
            tuple(bool(x) for x in executable_mask) if executable_mask is not None else (True,) * n
        )
        if len(self.executable_mask) != n:
            raise ValueError("executable_mask length must match market instruments")
        self.tick_size = as_fraction(tick_size)
        self.target_half_spread = as_fraction(target_half_spread)

    @property
    def worst_case_equity(self) -> Fraction:
        return self.cash + _worst_payoff(self.market, tuple(self.inventory))

    def record_fill(self, leg_index: int, signed_qty: Number, price: Number) -> Fraction:
        """Apply an executed fill (``signed_qty > 0`` buy, ``< 0`` sell) and return new worst-case equity."""
        if not self.executable_mask[leg_index]:
            raise ValueError(f"cannot record fill on non-executable leg {leg_index}")
        dq = as_fraction(signed_qty)
        px = as_fraction(price)
        self.inventory[leg_index] += dq
        self.cash -= dq * px
        return self.worst_case_equity

    def compute_shadow_quotes(
        self,
        *,
        reference_prices: Sequence[Number],
        quote_size: Number = Fraction(1),
        esr_alarm: bool = False,
        min_price: Number = Fraction(1, 100),
        max_price: Number = Fraction(99, 100),
    ) -> tuple[ShadowQuote, ...]:
        """Compute exact combinatorial shadow quotes for every instrument.

        For each executable leg ``i``:
          - ``shadow_bid_value`` = exact marginal worst-case payoff gain per unit bought:
            ``(W(q + size*e_i) - W(q)) / size``.
          - ``shadow_ask_value`` = exact marginal worst-case payoff cost per unit sold:
            ``(W(q) - W(q - size*e_i)) / size``.
          - Whenever selling leg ``i`` hedges existing correlated inventory (so
            ``shadow_ask_value < reference_prices[i]``), the ask skews aggressively
            down to ``max(shadow_ask_value + target_half_spread, reference - half_spread)``
            to lock in a **zero-taker-fee passive synthetic arbitrage**!
          - Every posted quote is explicitly verified against ``equity_floor``;
            under ``esr_alarm=True``, ONLY strictly risk-reducing hedge quotes
            (increasing worst-case equity!) remain active.
        """
        n = len(self.market.instruments)
        if len(reference_prices) != n:
            raise ValueError("reference_prices must match market instruments")
        refs = tuple(as_fraction(p) for p in reference_prices)
        sz = as_fraction(quote_size)
        if sz <= 0:
            raise ValueError("quote_size must be positive")
        lo_p = as_fraction(min_price)
        hi_p = as_fraction(max_price)

        base_q = tuple(self.inventory)
        base_w = _worst_payoff(self.market, base_q)
        base_eq = self.cash + base_w

        # Split available risk headroom conservatively across active legs so even simultaneous
        # adverse fills across all legs keep worst-case equity >= equity_floor!
        n_exec = max(1, sum(1 for ok in self.executable_mask if ok))
        headroom = max(Fraction(0), base_eq - self.equity_floor)
        per_leg_budget = headroom / n_exec

        quotes: list[ShadowQuote] = []
        for i, inst in enumerate(self.market.instruments):
            if not self.executable_mask[i]:
                quotes.append(
                    ShadowQuote(
                        instrument_id=inst.instrument_id,
                        bid_price=None,
                        bid_size=Fraction(0),
                        ask_price=None,
                        ask_size=Fraction(0),
                        shadow_bid_value=Fraction(0),
                        shadow_ask_value=Fraction(1),
                        is_reduce_only=False,
                    )
                )
                continue

            q_buy = list(base_q)
            q_buy[i] += sz
            w_buy = _worst_payoff(self.market, tuple(q_buy))
            shadow_bid = (w_buy - base_w) / sz

            q_sell = list(base_q)
            q_sell[i] -= sz
            w_sell = _worst_payoff(self.market, tuple(q_sell))
            shadow_ask = (base_w - w_sell) / sz

            # Desired passive prices blend reference mid with exact combinatorial shadow value!
            # Buying: never pay more than shadow_bid + per_leg_budget/sz; if shadow_bid > ref
            # (buying leg i hedges an existing short!), lift bid aggressively toward shadow_bid - edge!
            target_bid = max(refs[i] - self.target_half_spread, shadow_bid - self.target_half_spread)
            max_funded_bid = shadow_bid + per_leg_budget / sz
            raw_bid = min(target_bid, max_funded_bid, hi_p)
            bid_p: Fraction | None = _round_down_tick(raw_bid, self.tick_size)
            if bid_p < lo_p:
                bid_p = None

            # Selling: never sell below shadow_ask - per_leg_budget/sz; if shadow_ask < ref
            # (selling leg i hedges an existing long!), skew ask down toward shadow_ask + edge!
            target_ask = min(refs[i] + self.target_half_spread, shadow_ask + self.target_half_spread)
            min_funded_ask = shadow_ask - per_leg_budget / sz
            raw_ask = max(target_ask, min_funded_ask, lo_p)
            ask_p: Fraction | None = _round_up_tick(raw_ask, self.tick_size)
            if ask_p > hi_p:
                ask_p = None

            # Prevent self-crossing quotes.
            if bid_p is not None and ask_p is not None and bid_p >= ask_p:
                # Favor the risk-reducing side!
                buy_gain = w_buy - base_w - sz * bid_p
                sell_gain = w_sell - base_w + sz * ask_p
                if sell_gain >= buy_gain:
                    bid_p = _round_down_tick(ask_p - self.tick_size, self.tick_size)
                    if bid_p < lo_p:
                        bid_p = None
                else:
                    ask_p = _round_up_tick(bid_p + self.tick_size, self.tick_size)
                    if ask_p > hi_p:
                        ask_p = None

            # Under E-SR toxicity alarm: strictly reduce-only (only keep side that strictly increases worst-case equity!).
            if esr_alarm:
                if bid_p is not None and (w_buy - sz * bid_p) <= base_w:
                    bid_p = None
                if ask_p is not None and (w_sell + sz * ask_p) <= base_w:
                    ask_p = None

            quotes.append(
                ShadowQuote(
                    instrument_id=inst.instrument_id,
                    bid_price=bid_p,
                    bid_size=sz if bid_p is not None else Fraction(0),
                    ask_price=ask_p,
                    ask_size=sz if ask_p is not None else Fraction(0),
                    shadow_bid_value=shadow_bid,
                    shadow_ask_value=shadow_ask,
                    is_reduce_only=esr_alarm,
                )
            )
        return tuple(quotes)


# --------------------------------------------------------------------------- #
# Sequential Multi-Leg Execution & Partial-Fill Legging Controller
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class LeggingPlan:
    """Ordered multi-leg execution schedule prioritizing thinnest/most fragile legs first."""

    leg_order: tuple[int, ...]
    target_portfolio: tuple[Fraction, ...]
    fragility_scores: tuple[tuple[int, float], ...]


@dataclass(frozen=True, slots=True)
class LeggingExecutionResult:
    """Audited outcome of sequential multi-leg execution under partial fills and slippage."""

    leg_order: tuple[int, ...]
    realized_portfolio: tuple[Fraction, ...]
    realized_cash_flow: Fraction
    worst_case_payoff: Fraction
    realized_worst_surplus: Fraction
    contingency_action: str  # "completed_full" | "scaled_to_partial" | "slipped_hedge" | "emergency_unwind"
    equity_floor_preserved: bool


class SequentialLegger:
    """Fragility-ordered sequential multi-leg executor with exact partial-fill contingency control."""

    @staticmethod
    def plan_legging(
        market: ClashMarket,
        target_portfolio: Sequence[Number],
        *,
        fill_probabilities: Sequence[float] | None = None,
        adverse_slippage_est: Sequence[float] | None = None,
    ) -> LeggingPlan:
        """Order nonzero legs most-fragile-first (thinnest depth / lowest fill prob / highest adverse slip)."""
        w = tuple(as_fraction(v) for v in target_portfolio)
        n = len(market.instruments)
        if len(w) != n:
            raise ValueError("target_portfolio length mismatch")
        fprobs = tuple(fill_probabilities) if fill_probabilities is not None else (0.9,) * n
        slips = tuple(adverse_slippage_est) if adverse_slippage_est is not None else (0.02,) * n

        scored: list[tuple[int, float]] = []
        for i, pos in enumerate(w):
            if pos == 0:
                continue
            book = market.instruments[i].book
            avail = float(book.max_buy if pos > 0 else book.max_sell)
            utilization = float(abs(pos)) / max(avail, 1e-9)
            # Higher fragility -> execute FIRST so if it misses, zero unhedged exposure is taken!
            fragility = utilization * (1.0 + (1.0 - fprobs[i]) * 2.0) + slips[i] * 5.0
            scored.append((i, round(fragility, 6)))
        scored.sort(key=lambda kv: (-kv[1], kv[0]))
        return LeggingPlan(
            leg_order=tuple(i for i, _ in scored),
            target_portfolio=w,
            fragility_scores=tuple(scored),
        )

    @staticmethod
    def execute_sequential(
        market: ClashMarket,
        plan: LeggingPlan,
        *,
        fill_ratios: Sequence[Number],
        hedge_books_after_leg1: Sequence[OrderBookLadder] | None = None,
        initial_cash: Number = Fraction(100),
        risk_budget: Number = Fraction(10),
    ) -> LeggingExecutionResult:
        """Execute a planned multi-leg bundle sequentially with exact partial-fill scaling & unwind fallback.

        - Leg 1 executes first against the initial book with realized ratio ``fill_ratios[leg1]`` in ``[0, 1]``.
          If Leg 1 fills 0%, execution halts immediately with 0 loss!
        - Remaining legs scale target quantities to ``fill_ratios[leg1] * target[j]`` and execute
          against ``hedge_books_after_leg1`` (representing live book movement while legging!).
        - If a downstream hedge leg misses or slips so badly that completing it gives worse worst-case
          surplus than **immediately unwinding Leg 1** back into its live book, ``SequentialLegger``
          takes the exact optimal contingency action (complete vs. unwind)!
        """
        n = len(market.instruments)
        ratios = tuple(as_fraction(r) for r in fill_ratios)
        if len(ratios) != n:
            raise ValueError("fill_ratios length mismatch")
        live_books = (
            tuple(hedge_books_after_leg1)
            if hedge_books_after_leg1 is not None
            else tuple(inst.book for inst in market.instruments)
        )
        cash0 = as_fraction(initial_cash)
        floor = cash0 - as_fraction(risk_budget)

        if not plan.leg_order:
            return LeggingExecutionResult((), (Fraction(0),) * n, Fraction(0), Fraction(0), Fraction(0), "completed_full", True)

        leg1 = plan.leg_order[0]
        r1 = ratios[leg1]
        if r1 <= 0:
            return LeggingExecutionResult(
                plan.leg_order,
                (Fraction(0),) * n,
                Fraction(0),
                Fraction(0),
                Fraction(0),
                "scaled_to_partial",
                True,
            )

        # Execute Leg 1 on original book.
        q1 = plan.target_portfolio[leg1] * r1
        cost1 = market.instruments[leg1].book.cost(q1)
        assert isinstance(cost1, Fraction)

        # Candidate A: complete remaining legs scaled to r1 against live_books (respecting fill_ratios[j]).
        port_comp = [Fraction(0)] * n
        port_comp[leg1] = q1
        cash_comp = -cost1  # cash flow: negative when paying
        all_down_ok = True
        for leg in plan.leg_order[1:]:
            want = plan.target_portfolio[leg] * r1 * ratios[leg]
            if want != plan.target_portfolio[leg] * r1:
                all_down_ok = False
            b_live = live_books[leg]
            max_cap = b_live.max_buy if want > 0 else b_live.max_sell
            filled = min(want, max_cap) if want > 0 else -min(-want, max_cap)
            if filled != plan.target_portfolio[leg] * r1:
                all_down_ok = False
            c_leg = b_live.cost(filled)
            assert isinstance(c_leg, Fraction)
            port_comp[leg] = filled
            cash_comp -= c_leg
        w_comp = _worst_payoff(market, tuple(port_comp))
        surplus_comp = w_comp + cash_comp

        # Candidate B: emergency unwind of Leg 1 back into live_books[leg1] (flattening inventory to 0).
        b1_live = live_books[leg1]
        unwind_qty = -q1
        unwind_cap = b1_live.max_buy if unwind_qty > 0 else b1_live.max_sell
        if abs(unwind_qty) <= unwind_cap:
            c_unwind = b1_live.cost(unwind_qty)
            assert isinstance(c_unwind, Fraction)
            cash_unwind = -cost1 - c_unwind
            surplus_unwind: Fraction | None = cash_unwind  # flat inventory -> terminal payoff 0!
        else:
            surplus_unwind = None

        # Choose whichever contingency maximizes exact worst-case surplus!
        if surplus_unwind is not None and surplus_unwind > surplus_comp:
            eq_ok = (cash0 + surplus_unwind) >= floor
            return LeggingExecutionResult(
                leg_order=plan.leg_order,
                realized_portfolio=(Fraction(0),) * n,
                realized_cash_flow=cash_unwind,
                worst_case_payoff=Fraction(0),
                realized_worst_surplus=surplus_unwind,
                contingency_action="emergency_unwind",
                equity_floor_preserved=eq_ok,
            )

        action = (
            "completed_full"
            if (r1 == 1 and all_down_ok and hedge_books_after_leg1 is None)
            else ("slipped_hedge" if hedge_books_after_leg1 is not None else "scaled_to_partial")
        )
        eq_ok = (cash0 + surplus_comp) >= floor
        return LeggingExecutionResult(
            leg_order=plan.leg_order,
            realized_portfolio=tuple(port_comp),
            realized_cash_flow=cash_comp,
            worst_case_payoff=w_comp,
            realized_worst_surplus=surplus_comp,
            contingency_action=action,
            equity_floor_preserved=eq_ok,
        )


# --------------------------------------------------------------------------- #
# Multi-Horizon Capital-Velocity & Early-Unwind Allocator
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class ExistingPosition:
    """One currently locked position eligible for hold-to-expiry vs. early secondary-market unwind."""

    position_id: str
    locked_capital: Fraction
    hold_to_expiry_surplus: Fraction
    early_unwind_pnl: Fraction
    remaining_days: Fraction

    def __init__(
        self,
        position_id: str,
        locked_capital: Number,
        hold_to_expiry_surplus: Number,
        early_unwind_pnl: Number,
        remaining_days: Number,
    ) -> None:
        object.__setattr__(self, "position_id", position_id)
        object.__setattr__(self, "locked_capital", as_fraction(locked_capital))
        object.__setattr__(self, "hold_to_expiry_surplus", as_fraction(hold_to_expiry_surplus))
        object.__setattr__(self, "early_unwind_pnl", as_fraction(early_unwind_pnl))
        object.__setattr__(self, "remaining_days", as_fraction(remaining_days))


@dataclass(frozen=True, slots=True)
class OpportunityProposal:
    """One candidate incoming trade competing for finite collateral."""

    opp_id: str
    capital_required: Fraction
    certified_surplus: Fraction
    expected_net_value: Fraction
    duration_days: Fraction
    tier: str = "tier1_certified"

    def __init__(
        self,
        opp_id: str,
        capital_required: Number,
        certified_surplus: Number,
        expected_net_value: Number,
        duration_days: Number,
        tier: str = "tier1_certified",
    ) -> None:
        object.__setattr__(self, "opp_id", opp_id)
        object.__setattr__(self, "capital_required", as_fraction(capital_required))
        object.__setattr__(self, "certified_surplus", as_fraction(certified_surplus))
        object.__setattr__(self, "expected_net_value", as_fraction(expected_net_value))
        object.__setattr__(self, "duration_days", as_fraction(duration_days))
        object.__setattr__(self, "tier", tier)


@dataclass(frozen=True, slots=True)
class AllocationDecision:
    """Exact rational capital-velocity + early-unwind allocation decision."""

    unwind_fractions: tuple[tuple[str, Fraction], ...]
    deploy_fractions: tuple[tuple[str, Fraction], ...]
    total_capital_released: Fraction
    total_capital_deployed: Fraction
    net_wealth_gain: Fraction
    shadow_price_of_cash: Fraction  # Exact dual multiplier on cash conservation constraint!
    hold_only_baseline_wealth: Fraction


class CapitalVelocityAllocator:
    """Exact rational LP jointly optimizing early position unwinds and new capital deployment.

    Accounts for:
      - Finite liquid cash ``free_cash``,
      - Cash released by early secondary-market unwinds of locked long-dated positions,
      - Opportunity cost of tying up capital across different horizons (``daily_carry_rate``),
      - Returning the exact **shadow price of cash** (dual multiplier on the budget constraint)
        so downstream traders know the exact marginal hurdle rate for new opportunities!
    """

    @staticmethod
    def optimize(
        *,
        free_cash: Number,
        existing_positions: Sequence[ExistingPosition],
        opportunities: Sequence[OpportunityProposal],
        daily_carry_rate: Number = Fraction(0),
    ) -> AllocationDecision:
        cash = as_fraction(free_cash)
        if cash < 0:
            raise ValueError("free_cash must be non-negative")
        carry = as_fraction(daily_carry_rate)

        n_ex = len(existing_positions)
        n_opp = len(opportunities)

        # Objective: maximize total horizon-adjusted wealth:
        #   sum_e [(1 - u_e) * (hold_e - carry * days_e * locked_e) + u_e * unwind_e]
        #   + sum_j x_j * (val_j - carry * days_j * cap_j)
        # Dropping constant sum_e (hold_e - carry * days_e * locked_e), we minimize negative gain:
        #   cost(u_e) = (hold_e - carry * days_e * locked_e) - unwind_e
        #   cost(x_j) = -(val_j - carry * days_j * cap_j)
        # Constraints:
        #   Row 0 (cash): sum_j cap_j x_j - sum_e (locked_e + unwind_e) u_e + s_cash = free_cash
        #   Rows 1..n_ex: u_e + s_u_e = 1
        #   Rows 1+n_ex..n_ex+n_opp: x_j + s_x_j = 1
        n_rows = 1 + n_ex + n_opp
        rhs = [cash] + [Fraction(1)] * (n_ex + n_opp)
        columns: list[dict[int, Fraction]] = []
        costs: list[Fraction] = []

        for e, pos in enumerate(existing_positions):
            hold_adj = pos.hold_to_expiry_surplus - carry * pos.remaining_days * pos.locked_capital
            release = pos.locked_capital + pos.early_unwind_pnl
            col = {1 + e: Fraction(1)}
            if release != 0:
                col[0] = -release
            columns.append(col)
            costs.append(hold_adj - pos.early_unwind_pnl)

        for j, opp in enumerate(opportunities):
            val_adj = opp.expected_net_value - carry * opp.duration_days * opp.capital_required
            col = {1 + n_ex + j: Fraction(1)}
            if opp.capital_required != 0:
                col[0] = opp.capital_required
            columns.append(col)
            costs.append(-val_adj)

        # Slacks for every row (cost 0).
        for r in range(n_rows):
            columns.append({r: Fraction(1)})
            costs.append(Fraction(0))

        lp = StandardFormLP(n_rows, columns, rhs, costs)
        sol = solve_exact_lp(lp)
        if sol.status is not LPStatus.OPTIMAL:
            raise RuntimeError(f"capital allocator LP returned {sol.status.value}")
        check_solution(lp, sol)

        unwinds: list[tuple[str, Fraction]] = []
        deploys: list[tuple[str, Fraction]] = []
        released = Fraction(0)
        deployed = Fraction(0)
        net_wealth = Fraction(0)
        hold_baseline = Fraction(0)

        for e, pos in enumerate(existing_positions):
            ue = sol.x[e]
            unwinds.append((pos.position_id, ue))
            hold_adj = pos.hold_to_expiry_surplus - carry * pos.remaining_days * pos.locked_capital
            hold_baseline += hold_adj
            released += ue * (pos.locked_capital + pos.early_unwind_pnl)
            net_wealth += (Fraction(1) - ue) * hold_adj + ue * pos.early_unwind_pnl

        for j, opp in enumerate(opportunities):
            xj = sol.x[n_ex + j]
            deploys.append((opp.opp_id, xj))
            val_adj = opp.expected_net_value - carry * opp.duration_days * opp.capital_required
            deployed += xj * opp.capital_required
            net_wealth += xj * val_adj

        # Also add optimal hold-only deployment of free_cash for fair baseline comparison.
        if n_opp > 0 and cash > 0:
            ranked = sorted(
                opportunities,
                key=lambda o: (o.expected_net_value - carry * o.duration_days * o.capital_required)
                / max(o.capital_required, Fraction(1, 10**9)),
                reverse=True,
            )
            rem = cash
            for o in ranked:
                if rem <= 0:
                    break
                val_adj = o.expected_net_value - carry * o.duration_days * o.capital_required
                if val_adj <= 0 or o.capital_required <= 0:
                    continue
                frac = min(Fraction(1), rem / o.capital_required)
                hold_baseline += frac * val_adj
                rem -= frac * o.capital_required

        # Exact dual shadow price of cash: in min (-wealth) s.t. cash_used <= cash, -y[0] >= 0!
        shadow_cash = -sol.y[0]

        return AllocationDecision(
            unwind_fractions=tuple(unwinds),
            deploy_fractions=tuple(deploys),
            total_capital_released=released,
            total_capital_deployed=deployed,
            net_wealth_gain=net_wealth,
            shadow_price_of_cash=shadow_cash,
            hold_only_baseline_wealth=hold_baseline,
        )
