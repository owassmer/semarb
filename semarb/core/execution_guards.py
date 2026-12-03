"""One-tick queue seam: funded credal risk budget, queue cancel boundary, funded E-SR.

``FundedCredalRiskBudget`` (Def. 5.1, Thm. 5.3) admits a quote only if a fill
keeps the worst-case mark-to-credal equity at or above ``W_0 - B_0``.  Money
is exact (``Fraction``), so the floor is an inequality between rationals with
no tolerance.

``QueueCancelPolicy`` (Prop. 5.6) solves the cancel-or-hold stopping problem
for a resting order on the state ``(q, Q, L, t)`` in exact integer arithmetic
and returns the cancel threshold ``Q*(L, t)``.

``DualESRMonitor`` (Def. 6.1, Thm. 6.2) runs funded Shiryaev-Roberts
e-processes with two transitions: a settled ticket maps ``(R, S)`` to
``((R + 1) e, S + 1)`` and a called-off ticket leaves ``(R, S)`` untouched.
"""

from __future__ import annotations

import enum
import math
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from typing import Mapping, Protocol, Sequence

from .epistemic import Number, as_fraction

__all__ = [
    # risk budget
    "CredalBand",
    "Quote",
    "CredalUpdateKind",
    "CredalUpdateReceipt",
    "InadmissibleFill",
    "EquityFloorBreach",
    "FundedCredalRiskBudget",
    # queue
    "INFORMED",
    "UNINFORMED",
    "QueueKernel",
    "MonotoneQueueKernel",
    "KernelMonotonicityError",
    "first_order_dominates",
    "verify_monotone_kernel",
    "QueueCancelPolicy",
    # e-process
    "FundedESR",
    "Channel",
    "DualESRMonitor",
    "depletion_fraction",
    "betting_e_value",
    "calibration_e_values",
]


# --------------------------------------------------------------------------- #
# Funded credal risk budget (section 5.1)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class CredalBand:
    """A credal valuation interval ``[lo, hi]`` for one unit of the instrument."""

    lo: Fraction
    hi: Fraction

    def __init__(self, lo: Number, hi: Number) -> None:
        lo_f, hi_f = as_fraction(lo), as_fraction(hi)
        if lo_f > hi_f:
            raise ValueError("credal band needs lo <= hi")
        object.__setattr__(self, "lo", lo_f)
        object.__setattr__(self, "hi", hi_f)

    def contains(self, other: "CredalBand") -> bool:
        return self.lo <= other.lo and other.hi <= self.hi

    def widened(self, delta: Fraction) -> "CredalBand":
        return CredalBand(self.lo - delta, self.hi + delta)


def _equity(cash: Fraction, inventory: Fraction, band: CredalBand) -> Fraction:
    """``E(W, q) = W + q^+ lo - q^- hi``: longs marked at the low end, shorts at the high end."""
    if inventory >= 0:
        return cash + inventory * band.lo
    return cash + inventory * band.hi


@dataclass(frozen=True, slots=True)
class Quote:
    """A two-sided quote; a side with size zero is not posted."""

    bid: Fraction
    bid_size: Fraction
    ask: Fraction
    ask_size: Fraction


class CredalUpdateKind(enum.Enum):
    NESTED = "nested"
    SHOCK_WITHIN_RESERVE = "shock within reserve"
    SHOCK_BEYOND_RESERVE = "shock beyond reserve"


@dataclass(frozen=True, slots=True)
class CredalUpdateReceipt:
    """What a band update did.  ``shift`` is how far the band moved outward (0 if nested)."""

    kind: CredalUpdateKind
    shift: Fraction
    equity_before: Fraction
    equity_after: Fraction
    floor: Fraction

    @property
    def floor_held(self) -> bool:
        return self.equity_after >= self.floor


class InadmissibleFill(ValueError):
    """A fill was reported that the budget would not have quoted."""


class EquityFloorBreach(RuntimeError):
    """A band shift larger than the reserve took worst-case equity below the floor."""

    def __init__(self, receipt: CredalUpdateReceipt) -> None:
        super().__init__(
            f"band shifted outward by {receipt.shift}; worst-case equity "
            f"{receipt.equity_after} is below the floor {receipt.floor}"
        )
        self.receipt = receipt


def _sup_superlevel(
    start: Fraction, slope_first: Fraction, knee: Fraction, slope_after: Fraction, level: Fraction
) -> Fraction | None | bool:
    """``sup {s >= 0 : f(s) >= level}`` for a concave two-piece linear ``f``.

    ``f(0) = start``, slope ``slope_first`` on ``[0, knee]`` and ``slope_after``
    beyond, with ``slope_first >= slope_after``.  Returns ``False`` for the
    empty set and ``None`` for an unbounded one.
    """
    at_knee = start + slope_first * knee
    if slope_after > 0:
        return None
    if slope_after == 0:
        if at_knee >= level:
            return None
        return (start - level) / -slope_first if start >= level else False
    if at_knee >= level:
        return knee + (at_knee - level) / -slope_after
    if start >= level:  # then slope_first < 0
        return (start - level) / -slope_first
    return False


class FundedCredalRiskBudget:
    """Quote gate that keeps worst-case equity above ``W_0 - B_0``.

    ``sym_band`` is the outer credal band every measure in ``M_sym`` respects;
    ``adv_band`` (inside it) is the sub-band an informed counterparty can
    exploit.  A bid must sit at or below ``adv_band.lo`` and an ask at or above
    ``adv_band.hi``.  Inside ``sym_band`` a quote is funded: it is admissible
    when the fill leaves *reserved equity* at or above the floor, where

        reserved equity = E(W, q) - |q| * delta_shock

    is worst-case equity on the band widened by ``delta_shock``.

    Guarantees, for fills this object admits:

    * a nested band update (``lo`` up, ``hi`` down) never lowers equity;
    * while reserved equity is at or above the floor, a band that moves
      outward by at most ``delta_shock`` leaves equity at or above the floor;
    * a larger outward move is reported, and raises ``EquityFloorBreach`` if
      the floor is actually lost.

    With ``budget = 0`` and ``delta_shock = 0`` this is the static credal clamp.
    """

    def __init__(
        self,
        initial_wealth: Number,
        budget: Number,
        sym_band: CredalBand,
        adv_band: CredalBand,
        delta_shock: Number = 0,
    ) -> None:
        self.initial_wealth = as_fraction(initial_wealth)
        self.initial_budget = as_fraction(budget)
        self.delta_shock = as_fraction(delta_shock)
        if self.initial_budget < 0:
            raise ValueError("budget B_0 must be non-negative")
        if self.delta_shock < 0:
            raise ValueError("delta_shock must be non-negative")
        if not sym_band.contains(adv_band):
            raise ValueError("the adversarial band must lie inside the symmetric band")
        self.sym_band = sym_band
        self.adv_band = adv_band
        self.cash = self.initial_wealth
        self.inventory = Fraction(0)

    # -- state ---------------------------------------------------------------

    @property
    def floor(self) -> Fraction:
        """``F_0 = W_0 - B_0``."""
        return self.initial_wealth - self.initial_budget

    @property
    def equity(self) -> Fraction:
        """``E_t(W_t, q_t)`` on the symmetric band."""
        return _equity(self.cash, self.inventory, self.sym_band)

    @property
    def shock_reserve(self) -> Fraction:
        return abs(self.inventory) * self.delta_shock

    @property
    def reserved_equity(self) -> Fraction:
        return self.equity - self.shock_reserve

    @property
    def available_budget(self) -> Fraction:
        """``B_t = E_t - F_0``."""
        return self.equity - self.floor

    # -- admissibility -------------------------------------------------------

    def _after(self, cash: Fraction, inventory: Fraction) -> tuple[Fraction, Fraction]:
        equity = _equity(cash, inventory, self.sym_band)
        return equity, equity - abs(inventory) * self.delta_shock

    def _funded(self, cash: Fraction, inventory: Fraction) -> bool:
        equity, reserved = self._after(cash, inventory)
        if reserved >= self.floor:
            return True
        # Reserve already spent (only after a shock): accept what does not make
        # the reserved worst case worse and does not take equity below the floor.
        return reserved >= self.reserved_equity and equity >= min(self.equity, self.floor)

    def bid_admissible(self, price: Number, size: Number) -> bool:
        p, s = as_fraction(price), as_fraction(size)
        if s < 0:
            raise ValueError("size must be non-negative")
        if s == 0:
            return True
        return p <= self.adv_band.lo and self._funded(self.cash - p * s, self.inventory + s)

    def ask_admissible(self, price: Number, size: Number) -> bool:
        p, s = as_fraction(price), as_fraction(size)
        if s < 0:
            raise ValueError("size must be non-negative")
        if s == 0:
            return True
        return p >= self.adv_band.hi and self._funded(self.cash + p * s, self.inventory - s)

    def quote_admissible(self, quote: Quote) -> bool:
        """Each side admissible on its own; by concavity (Lemma 5.2(3)) both may then fill."""
        return self.bid_admissible(quote.bid, quote.bid_size) and self.ask_admissible(
            quote.ask, quote.ask_size
        )

    def _max_size(self, price: Fraction, buying: bool) -> Fraction | None:
        wide = self.sym_band.widened(self.delta_shock)
        if buying:
            cover = max(-self.inventory, Fraction(0))
            slopes = (wide.hi - price, wide.lo - price, self.sym_band.hi - price, self.sym_band.lo - price)
        else:
            cover = max(self.inventory, Fraction(0))
            slopes = (price - wide.lo, price - wide.hi, price - self.sym_band.lo, price - self.sym_band.hi)
        reserved, equity = self.reserved_equity, self.equity
        funded = _sup_superlevel(reserved, slopes[0], cover, slopes[1], self.floor)
        if funded is None:
            return None
        not_worse = _sup_superlevel(reserved, slopes[0], cover, slopes[1], reserved)
        above = _sup_superlevel(equity, slopes[2], cover, slopes[3], min(equity, self.floor))
        if not_worse is None and above is None:
            return None
        repair = min(x for x in (not_worse, above) if x is not None)
        return repair if funded is False else max(funded, repair)

    def max_bid_size(self, price: Number) -> Fraction | None:
        """Largest admissible bid size at ``price``; ``None`` if every size is admissible."""
        p = as_fraction(price)
        return Fraction(0) if p > self.adv_band.lo else self._max_size(p, True)

    def max_ask_size(self, price: Number) -> Fraction | None:
        p = as_fraction(price)
        return Fraction(0) if p < self.adv_band.hi else self._max_size(p, False)

    def quote(self, best_bid: Number, best_ask: Number, size: Number, tick: Number) -> Quote:
        """The most aggressive admissible quote of ``size`` per side, no better than the touch.

        Each side starts at the touch, capped by the adversarial clamp, and
        steps away one tick at a time until ``size`` is funded.
        """
        bb, ba, s, step = (as_fraction(v) for v in (best_bid, best_ask, size, tick))
        if step <= 0 or s <= 0:
            raise ValueError("tick and size must be positive")
        bid = min(bb, self.adv_band.lo)
        bid = step * math.floor(bid / step)
        ask = max(ba, self.adv_band.hi)
        ask = step * math.ceil(ask / step)
        wide = self.sym_band.widened(self.delta_shock)
        while not self.bid_admissible(bid, s) and bid > wide.lo - step:
            bid -= step
        while not self.ask_admissible(ask, s) and ask < wide.hi + step:
            ask += step
        return Quote(
            bid,
            s if self.bid_admissible(bid, s) else Fraction(0),
            ask,
            s if self.ask_admissible(ask, s) else Fraction(0),
        )

    # -- fills ---------------------------------------------------------------

    def fill_bid(self, price: Number, size: Number) -> None:
        """We bought ``size`` at ``price``."""
        p, s = as_fraction(price), as_fraction(size)
        if not self.bid_admissible(p, s):
            raise InadmissibleFill(f"bid fill {s} @ {p} is outside the funded quote menu")
        self.cash -= p * s
        self.inventory += s

    def fill_ask(self, price: Number, size: Number) -> None:
        """We sold ``size`` at ``price``."""
        p, s = as_fraction(price), as_fraction(size)
        if not self.ask_admissible(p, s):
            raise InadmissibleFill(f"ask fill {s} @ {p} is outside the funded quote menu")
        self.cash += p * s
        self.inventory -= s

    def fill_both(self, quote: Quote, bid_filled: Number, ask_filled: Number) -> None:
        """Both sides of ``quote`` filled, fully or partly, in the same instant."""
        bought, sold = as_fraction(bid_filled), as_fraction(ask_filled)
        if not self.quote_admissible(quote) or not 0 <= bought <= quote.bid_size or not 0 <= sold <= quote.ask_size:
            raise InadmissibleFill("simultaneous fill is outside the funded quote menu")
        self.cash += quote.ask * sold - quote.bid * bought
        self.inventory += bought - sold

    # -- credal updates ------------------------------------------------------

    def update_bands(self, sym_band: CredalBand, adv_band: CredalBand) -> CredalUpdateReceipt:
        """Move to new bands and say what kind of move it was.

        The state is updated before a breach is raised: the bands describe the
        world, and the world has moved either way.
        """
        if not sym_band.contains(adv_band):
            raise ValueError("the adversarial band must lie inside the symmetric band")
        before = self.equity
        shift = max(self.sym_band.lo - sym_band.lo, sym_band.hi - self.sym_band.hi, Fraction(0))
        if shift == 0:
            kind = CredalUpdateKind.NESTED
        elif shift <= self.delta_shock:
            kind = CredalUpdateKind.SHOCK_WITHIN_RESERVE
        else:
            kind = CredalUpdateKind.SHOCK_BEYOND_RESERVE
        self.sym_band, self.adv_band = sym_band, adv_band
        receipt = CredalUpdateReceipt(kind, shift, before, self.equity, self.floor)
        if not receipt.floor_held and before >= self.floor:
            raise EquityFloorBreach(receipt)
        return receipt


# --------------------------------------------------------------------------- #
# Queue-reactive cancel boundary (section 5.2)
# --------------------------------------------------------------------------- #


class _Terminal(enum.Enum):
    INFORMED = "informed"
    UNINFORMED = "uninformed"


INFORMED = _Terminal.INFORMED
UNINFORMED = _Terminal.UNINFORMED

QueueState = tuple[int, int]  # (Q, L): volume ahead, resting depth
Outcome = object  # INFORMED, UNINFORMED or a QueueState


class QueueKernel(Protocol):
    """One-step law of a resting order.

    ``transitions(t, queue_ahead, depth)`` lists ``(outcome, probability)``
    with exact probabilities summing to one.  An outcome is ``INFORMED`` (the
    order is filled by informed flow), ``UNINFORMED`` (filled by uninformed
    flow) or the next ``(queue_ahead, depth)``.
    """

    max_queue: int
    max_depth: int

    def transitions(self, t: int, queue_ahead: int, depth: int) -> Sequence[tuple[Outcome, Fraction]]: ...


class KernelMonotonicityError(ValueError):
    """The kernel violates Assumption 5.5, so no threshold policy is implied."""


def _outcome_leq(low: Outcome, high: Outcome) -> bool:
    """The order of Prop. 5.6: ``INFORMED`` below every state, ``UNINFORMED`` above."""
    if low is INFORMED or high is UNINFORMED:
        return True
    if low is UNINFORMED or high is INFORMED:
        return False
    return high[0] <= low[0] and high[1] >= low[1]  # type: ignore[index]


def first_order_dominates(
    better: Mapping[Outcome, Fraction], worse: Mapping[Outcome, Fraction]
) -> bool:
    """Whether ``better`` stochastically dominates ``worse`` in the outcome order.

    By Strassen's theorem this holds iff mass can be transported from
    ``worse`` to ``better`` moving only upward in the order; the transport is
    an exact maximum flow.
    """
    left = [(o, p) for o, p in worse.items() if p > 0]
    right = [(o, p) for o, p in better.items() if p > 0]
    source, sink = 0, 1 + len(left) + len(right)
    capacity: dict[tuple[int, int], Fraction | None] = {}
    for i, (_, p) in enumerate(left):
        capacity[(source, 1 + i)] = p
    for j, (_, p) in enumerate(right):
        capacity[(1 + len(left) + j, sink)] = p
    for i, (lo, _) in enumerate(left):
        for j, (hi, _) in enumerate(right):
            if _outcome_leq(lo, hi):
                capacity[(1 + i, 1 + len(left) + j)] = None  # unbounded
    flow: dict[tuple[int, int], Fraction] = {edge: Fraction(0) for edge in capacity}
    neighbours: dict[int, list[int]] = {}
    for u, v in capacity:
        neighbours.setdefault(u, []).append(v)
        neighbours.setdefault(v, []).append(u)

    def residual(u: int, v: int) -> Fraction | None:
        if (u, v) in capacity:
            cap = capacity[(u, v)]
            return None if cap is None else cap - flow[(u, v)]
        return flow[(v, u)]

    total = Fraction(0)
    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v in neighbours.get(u, ()):
                if v not in parent:
                    room = residual(u, v)
                    if room is None or room > 0:
                        parent[v] = u
                        queue.append(v)
        if sink not in parent:
            break
        path, v = [], sink
        while v != source:
            path.append((parent[v], v))
            v = parent[v]
        bottleneck = min(r for r in (residual(u, v) for u, v in path) if r is not None)
        for u, v in path:
            if (u, v) in capacity:
                flow[(u, v)] += bottleneck
            else:
                flow[(v, u)] -= bottleneck
        total += bottleneck
    return total == sum((p for _, p in left), Fraction(0)) == sum((p for _, p in right), Fraction(0))


def _law(kernel: QueueKernel, t: int, queue_ahead: int, depth: int) -> dict[Outcome, Fraction]:
    law: dict[Outcome, Fraction] = {}
    for outcome, probability in kernel.transitions(t, queue_ahead, depth):
        p = as_fraction(probability)
        if p < 0:
            raise ValueError("negative transition probability")
        if outcome is not INFORMED and outcome is not UNINFORMED:
            q, l = outcome  # type: ignore[misc]
            if not (0 <= q <= kernel.max_queue and 0 <= l <= kernel.max_depth):
                raise ValueError(f"transition leaves the state grid: {outcome}")
            outcome = (q, l)
        if p > 0:
            law[outcome] = law.get(outcome, Fraction(0)) + p
    if sum(law.values(), Fraction(0)) != 1:
        raise ValueError(f"transition probabilities at {(t, queue_ahead, depth)} do not sum to one")
    return law


def _step_laws(kernel: QueueKernel, horizon: int) -> list[dict[QueueState, dict[Outcome, Fraction]]]:
    """The kernel's law at every state for each step; equal consecutive steps share one table."""
    steps: list[dict[QueueState, dict[Outcome, Fraction]]] = []
    for t in range(horizon):
        laws = {
            (q, l): _law(kernel, t, q, l)
            for q in range(kernel.max_queue + 1)
            for l in range(kernel.max_depth + 1)
        }
        steps.append(steps[-1] if steps and steps[-1] == laws else laws)
    return steps


def verify_monotone_kernel(kernel: QueueKernel, horizon: int) -> None:
    """Check Assumption 5.5 exactly; raise ``KernelMonotonicityError`` at the first violation.

    Dominance is transitive and the queue-quality order is generated by the
    two single steps "one more ahead" and "one less depth", so it suffices to
    compare each state with those two neighbours.
    """
    _verify_step_laws(_step_laws(kernel, horizon))


def _verify_step_laws(steps: list[dict[QueueState, dict[Outcome, Fraction]]]) -> None:
    checked: list[dict] = []
    for t, laws in enumerate(steps):
        if any(laws is seen for seen in checked):
            continue
        checked.append(laws)
        for (q, l), better in laws.items():
            for worse_state in ((q + 1, l), (q, l - 1)):
                if worse_state in laws and not first_order_dominates(better, laws[worse_state]):
                    raise KernelMonotonicityError(
                        f"at t={t} the law from {(q, l)} does not dominate the law from {worse_state}"
                    )


@dataclass(frozen=True, slots=True)
class MonotoneQueueKernel:
    """A queue-reactive kernel that satisfies Assumption 5.5 by construction.

    Per step, from ``(Q, L)``: an informed sweep fills the order with
    probability ``sweep[L]``; an uninformed market order takes the front of
    the queue (filling the order when ``Q = 0``); an order ahead cancels; depth
    behind cancels; depth joins behind; otherwise nothing happens.  ``sweep``
    must be non-increasing in ``L``: a thinner level is swept more readily.
    """

    max_queue: int
    max_depth: int
    market_order: Fraction
    cancel_ahead: Fraction
    cancel_behind: Fraction
    join: Fraction
    sweep: tuple[Fraction, ...]

    def __init__(
        self,
        max_queue: int,
        max_depth: int,
        market_order: Number,
        cancel_ahead: Number,
        cancel_behind: Number,
        join: Number,
        sweep: Sequence[Number],
    ) -> None:
        rates = [as_fraction(v) for v in (market_order, cancel_ahead, cancel_behind, join)]
        hazards = tuple(as_fraction(v) for v in sweep)
        if len(hazards) != max_depth + 1:
            raise ValueError("sweep needs one hazard per depth 0..max_depth")
        if any(v < 0 for v in rates) or any(v < 0 for v in hazards):
            raise ValueError("probabilities must be non-negative")
        if any(a < b for a, b in zip(hazards, hazards[1:])):
            raise KernelMonotonicityError("sweep hazard must be non-increasing in depth")
        if sum(rates, Fraction(0)) + max(hazards) > 1:
            raise ValueError("event probabilities exceed one")
        object.__setattr__(self, "max_queue", max_queue)
        object.__setattr__(self, "max_depth", max_depth)
        object.__setattr__(self, "market_order", rates[0])
        object.__setattr__(self, "cancel_ahead", rates[1])
        object.__setattr__(self, "cancel_behind", rates[2])
        object.__setattr__(self, "join", rates[3])
        object.__setattr__(self, "sweep", hazards)

    def transitions(self, t: int, queue_ahead: int, depth: int) -> list[tuple[Outcome, Fraction]]:
        q, l = queue_ahead, depth
        thinner, deeper = max(l - 1, 0), min(l + 1, self.max_depth)
        hazard = self.sweep[l]
        stay = 1 - hazard - self.market_order - self.cancel_ahead - self.cancel_behind - self.join
        return [
            (INFORMED, hazard),
            (UNINFORMED if q == 0 else (q - 1, thinner), self.market_order),
            ((q - 1, thinner) if q > 0 else (q, l), self.cancel_ahead),
            ((q, thinner), self.cancel_behind),
            ((q, deeper), self.join),
            ((q, l), stay),
        ]


class QueueCancelPolicy:
    """Optimal cancel-or-hold policy for a resting order (Prop. 5.6).

    State ``(q, Q, L, t)``: our inventory ``q``, volume ahead ``Q``, resting
    depth ``L`` and step ``t``.  The inventory enters through the terminal
    payoffs: ``payoffs[q] = (gain if filled by uninformed flow, loss if filled
    by informed flow)``.  For each ``q`` the excess value is

        V_T = 0,   V_t(x) = max(0, K(uninf|x) gain - K(inf|x) loss + sum_x' K(x'|x) V_{t+1}(x'))

    and the order is cancelled where ``V_t = 0``.  Values are kept as integers
    over a common denominator, so the comparison with zero is exact.

    Construction verifies Assumption 5.5 on the kernel and then checks the
    computed cancel region directly: it is the set ``Q > Q*(L, t)`` with
    ``Q*`` non-decreasing in ``L``.
    """

    def __init__(
        self,
        kernel: QueueKernel,
        horizon: int,
        payoffs: Mapping[int, tuple[Number, Number]],
    ) -> None:
        if horizon < 1:
            raise ValueError("horizon must be at least one step")
        self.kernel = kernel
        self.horizon = horizon
        self.max_queue = kernel.max_queue
        self.max_depth = kernel.max_depth
        laws = _step_laws(kernel, horizon)
        _verify_step_laws(laws)

        states = [(q, l) for q in range(self.max_queue + 1) for l in range(self.max_depth + 1)]
        scale = 1
        for step in laws:
            for law in step.values():
                for p in law.values():
                    scale = math.lcm(scale, p.denominator)
        self._scale = scale
        integer_laws = [
            {x: [(o, int(p * scale)) for o, p in law.items()] for x, law in step.items()} for step in laws
        ]

        self._payoffs: dict[int, tuple[Fraction, Fraction]] = {}
        self._payoff_denominator: dict[int, int] = {}
        self._values: dict[int, list[dict[QueueState, int]]] = {}
        self._threshold: dict[int, list[list[int]]] = {}
        for inventory, (gain, loss) in payoffs.items():
            gain_f, loss_f = as_fraction(gain), as_fraction(loss)
            if gain_f <= 0 or loss_f < 0:
                raise ValueError("need gain > 0 and loss >= 0")
            denominator = math.lcm(gain_f.denominator, loss_f.denominator)
            gain_i, loss_i = int(gain_f * denominator), int(loss_f * denominator)
            # values[t][x] * (denominator * scale ** (horizon - t)) is an integer
            values: list[dict[QueueState, int]] = [dict() for _ in range(horizon + 1)]
            values[horizon] = {x: 0 for x in states}
            power = 1
            for t in range(horizon - 1, -1, -1):
                following = values[t + 1]
                for x in states:
                    hold = 0
                    for outcome, weight in integer_laws[t][x]:
                        if outcome is UNINFORMED:
                            hold += weight * gain_i * power
                        elif outcome is INFORMED:
                            hold -= weight * loss_i * power
                        else:
                            hold += weight * following[outcome]
                    values[t][x] = hold if hold > 0 else 0
                power *= scale
            self._payoffs[inventory] = (gain_f, loss_f)
            self._payoff_denominator[inventory] = denominator
            self._values[inventory] = values
            self._threshold[inventory] = self._extract_threshold(values)

    def _extract_threshold(self, values: list[dict[QueueState, int]]) -> list[list[int]]:
        table = []
        for t in range(self.horizon):
            row = []
            for l in range(self.max_depth + 1):
                holding = [q for q in range(self.max_queue + 1) if values[t][(q, l)] > 0]
                threshold = max(holding, default=-1)
                if holding != list(range(threshold + 1)):
                    raise KernelMonotonicityError(f"hold region at t={t}, L={l} is not an interval from 0")
                row.append(threshold)
            if any(a > b for a, b in zip(row, row[1:])):
                raise KernelMonotonicityError(f"cancel threshold at t={t} decreases in depth")
            for (q, l), value in values[t].items():
                for worse in ((q + 1, l), (q, l - 1)):
                    if worse in values[t] and values[t][worse] > value:
                        raise KernelMonotonicityError(f"value at t={t} is not monotone at {(q, l)}")
            table.append(row)
        return table

    def value(self, inventory: int, t: int, queue_ahead: int, depth: int) -> Fraction:
        """``V_t(Q, L)`` at inventory ``q`` as an exact rational."""
        if t == self.horizon:
            return Fraction(0)
        denominator = self._payoff_denominator[inventory] * self._scale ** (self.horizon - t)
        return Fraction(self._values[inventory][t][(queue_ahead, depth)], denominator)

    def threshold(self, inventory: int, t: int, depth: int) -> int:
        """``Q*(L, t)``: hold iff ``Q <= Q*``; ``-1`` means cancel at every queue position."""
        if t >= self.horizon:
            return -1
        return self._threshold[inventory][t][min(depth, self.max_depth)]

    def should_cancel(self, inventory: int, queue_ahead: int, depth: int, t: int) -> bool:
        return queue_ahead > self.threshold(inventory, t, depth)


# --------------------------------------------------------------------------- #
# Funded asynchronous Shiryaev-Roberts e-process (section 6)
# --------------------------------------------------------------------------- #


def _log_add_exp(x: float, y: float) -> float:
    hi, lo = (x, y) if x >= y else (y, x)
    if hi == -math.inf:
        return -math.inf
    return hi + math.log1p(math.exp(lo - hi))


class FundedESR:
    """State ``(R, S)`` of one funded Shiryaev-Roberts e-process with unit stakes.

    ``settled(e)`` maps ``(R, S)`` to ``((R + 1) e, S + 1)``.  ``called_off()``
    leaves ``(R, S)`` exactly as it was: a refunded ticket is not a settled
    ticket with ``e = 1``, which would add one to ``R``.

    ``R`` is carried as ``mantissa * 2**exponent`` with an unbounded integer
    exponent, so it can neither underflow nor overflow.  Wherever the value
    fits a double, each step is the IEEE result of ``(R + 1.0) * e``.  The
    ``+ 1`` means ``R`` after a settled ticket is at least ``e``, so a long
    stationary stretch leaves no deficit to work off (Thm. 6.2(3)).
    """

    __slots__ = ("_mantissa", "_exponent", "_settled", "_called_off")

    def __init__(self) -> None:
        self._mantissa = 0.0
        self._exponent = 0
        self._settled = 0
        self._called_off = 0

    def settled(self, e: float) -> None:
        e = float(e)
        if not (0.0 <= e < math.inf):
            raise ValueError(f"an e-value must be finite and non-negative, got {e!r}")
        if e == 0.0:
            self._mantissa, self._exponent = 0.0, 0
        else:
            if self._exponent > 1000:
                # R >= 2**999: adding one does not change a double of that size.
                mantissa, exponent = self._mantissa, self._exponent
            else:
                # Below the double range ldexp rounds toward zero, and R + 1.0 is 1.0 either way.
                mantissa, exponent = math.frexp(math.ldexp(self._mantissa, self._exponent) + 1.0)
            e_mantissa, e_exponent = math.frexp(e)
            self._mantissa, shift = math.frexp(mantissa * e_mantissa)
            self._exponent = exponent + e_exponent + shift
        self._settled += 1

    def called_off(self) -> None:
        self._called_off += 1

    @property
    def log_R(self) -> float:
        if self._mantissa == 0.0:
            return -math.inf
        return math.log(self._mantissa) + self._exponent * math.log(2.0)

    @property
    def R(self) -> float:
        """``R`` as a double; ``math.inf`` if it exceeds the double range."""
        try:
            return math.ldexp(self._mantissa, self._exponent)
        except OverflowError:
            return math.inf

    @property
    def S(self) -> int:
        """Settled unit stakes."""
        return self._settled

    @property
    def tickets_called_off(self) -> int:
        return self._called_off


class Channel(enum.Enum):
    TOXICITY = "queue-depletion toxicity"
    SEMANTIC_ABOVE = "semantic calibration: outcomes above the credal band"
    SEMANTIC_BELOW = "semantic calibration: outcomes below the credal band"


class DualESRMonitor:
    """Queue-toxicity and semantic-calibration E-SR channels with one alarm.

    Each channel is a ``FundedESR``.  The monitor's ``R`` is the sum of the
    channel statistics, its ``S`` the total number of settled tickets, and the
    alarm fires, and stays fired, once ``R >= threshold``.  If every settled
    e-value has conditional expectation at most one under the null, ``R - S``
    is a supermartingale and the expected number of settled tickets before a
    false alarm is at least ``threshold`` (Thm. 6.2(2)).

    Channels are summed rather than multiplied into one statistic so that a
    quiet channel cannot dilute evidence in another.  For the same reason
    calibration is two one-sided channels: a single e-value that bets both
    above and below the band loses on one side whatever the outcome.
    """

    def __init__(self, threshold: float) -> None:
        if not threshold > 0:
            raise ValueError("alarm threshold A must be positive")
        self.threshold = float(threshold)
        self._channels = {channel: FundedESR() for channel in Channel}
        self._alarm_stake: int | None = None

    def channel(self, channel: Channel) -> FundedESR:
        return self._channels[channel]

    def settled(self, e: float, channel: Channel = Channel.TOXICITY) -> bool:
        """Settle one ticket with e-value ``e``; returns whether the alarm is on."""
        self._channels[channel].settled(e)
        if self._alarm_stake is None and self.R >= self.threshold:
            self._alarm_stake = self.S
        return self.alarmed

    def called_off(self, channel: Channel = Channel.TOXICITY) -> bool:
        """A ticket was voided and refunded before its outcome: ``(R, S)`` does not move."""
        self._channels[channel].called_off()
        return self.alarmed

    @property
    def log_R(self) -> float:
        out = -math.inf
        for process in self._channels.values():
            out = _log_add_exp(out, process.log_R)
        return out

    @property
    def R(self) -> float:
        return sum(process.R for process in self._channels.values())

    @property
    def S(self) -> int:
        return sum(process.S for process in self._channels.values())

    @property
    def alarmed(self) -> bool:
        return self._alarm_stake is not None

    @property
    def alarm_stake(self) -> int | None:
        """``S`` at the moment the alarm fired."""
        return self._alarm_stake

    def observe_depletion(
        self, depth_before: float, depth_after: float, null_mean: float, bet: float
    ) -> bool:
        """Settle a toxicity ticket on one book tick at our level."""
        score = depletion_fraction(depth_before, depth_after)
        return self.settled(betting_e_value(score, null_mean, bet), Channel.TOXICITY)

    def observe_resolution(
        self, outcome: float, band_lo: float, band_hi: float, bet_above: float, bet_below: float
    ) -> bool:
        """Settle one ticket per calibration channel on a realized outcome in ``[0, 1]``."""
        above, below = calibration_e_values(outcome, band_lo, band_hi, bet_above, bet_below)
        self.settled(above, Channel.SEMANTIC_ABOVE)
        return self.settled(below, Channel.SEMANTIC_BELOW)

    def void_resolution(self) -> bool:
        """The contract was voided before resolving: both calibration tickets are called off."""
        self.called_off(Channel.SEMANTIC_ABOVE)
        return self.called_off(Channel.SEMANTIC_BELOW)


def depletion_fraction(depth_before: float, depth_after: float) -> float:
    """Share of the resting depth that left the level in one tick, in ``[0, 1]``."""
    if depth_before < 0 or depth_after < 0:
        raise ValueError("depth cannot be negative")
    if depth_before == 0:
        return 0.0
    return min(max((depth_before - depth_after) / depth_before, 0.0), 1.0)


def betting_e_value(score: float, null_mean: float, bet: float) -> float:
    """``1 + bet * (score - null_mean)`` for a score in ``[0, 1]``.

    If the score's conditional mean is at most ``null_mean`` under the null,
    the result has conditional expectation at most one, whatever the score's
    distribution.  ``bet`` in ``(0, 1 / null_mean]`` keeps it non-negative.
    """
    if not 0.0 <= score <= 1.0:
        raise ValueError("score must lie in [0, 1]")
    if not 0.0 < null_mean < 1.0:
        raise ValueError("null_mean must lie in (0, 1)")
    if not 0.0 < bet <= 1.0 / null_mean:
        raise ValueError("bet must lie in (0, 1 / null_mean]")
    return max(1.0 + bet * (score - null_mean), 0.0)


def calibration_e_values(
    outcome: float, band_lo: float, band_hi: float, bet_above: float, bet_below: float
) -> tuple[float, float]:
    """E-values against the null that the outcome's mean lies in ``[band_lo, band_hi]``.

    The first bets that outcomes run above the band, ``1 + bet_above * (outcome - band_hi)``;
    the second that they run below it, ``1 + bet_below * (band_lo - outcome)``.
    Each has expectation at most one whenever the mean is inside the band.
    """
    if not 0.0 <= outcome <= 1.0 or not 0.0 <= band_lo <= band_hi <= 1.0:
        raise ValueError("outcome and band must lie in [0, 1] with band_lo <= band_hi")
    if bet_above < 0 or bet_below < 0:
        raise ValueError("bets must be non-negative")
    if bet_above * band_hi > 1.0 or bet_below * (1.0 - band_lo) > 1.0:
        raise ValueError("bet too large: the e-value could go negative")
    above = 1.0 + bet_above * (outcome - band_hi)
    below = 1.0 + bet_below * (band_lo - outcome)
    return max(above, 0.0), max(below, 0.0)
