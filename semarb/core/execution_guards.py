"""One-tick queue seam: funded credal risk budget, queue cancel boundary, funded E-SR.

``FundedCredalRiskBudget`` (Def. 5.1, Thm. 5.3) admits a quote only if a fill
keeps the worst-case mark-to-credal equity at or above ``W_0 - B_0``.  Money
is exact (``Fraction``), so the floor is an inequality between rationals with
no tolerance.

``QueueCancelPolicy`` (Prop. 5.6) solves the cancel-or-hold stopping problem
on physical FIFO states in exact rational arithmetic.  Its horizon counts
discrete decision transitions, not seconds.  Cache coverage is independent
of the physical model's explicitly specified capacity.

``DualESRMonitor`` (Def. 6.1, Thm. 6.2) runs funded Shiryaev-Roberts
e-processes with two transitions: a settled ticket maps ``(R, S)`` to
``((R + w) e, S + w)`` and a called-off ticket leaves ``(R, S)`` untouched.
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
    "PhysicalQueueKernel",
    "MonotoneQueueKernel",
    "KernelMonotonicityError",
    "first_order_dominates",
    "verify_monotone_kernel",
    "QueueCancelPolicy",
    # e-process
    "FundedESR",
    "Channel",
    "DualESRMonitor",
    "OpenTicket",
    "FundedTicketLedger",
    "depletion_fraction",
    "betting_e_value",
    "calibration_e_values",
    "shrunk_likelihood_ratio_evalue",
    "verify_likelihood_ratio_law",
    "MixtureESRMonitor",
    "bss_stopping_path_bound",
    "exact_bss_stopping_tree",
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
    """A band update created or increased a worst-case equity deficit."""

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

    @property
    def reserve_depleted(self) -> bool:
        """Reserved equity is below the original floor after a model update."""
        return self.reserved_equity < self.floor

    # -- admissibility -------------------------------------------------------

    def _after(self, cash: Fraction, inventory: Fraction) -> tuple[Fraction, Fraction]:
        equity = _equity(cash, inventory, self.sym_band)
        return equity, equity - abs(inventory) * self.delta_shock

    def _funded(self, cash: Fraction, inventory: Fraction) -> bool:
        equity, reserved = self._after(cash, inventory)
        if reserved >= self.floor:
            return True
        if not self.reserve_depleted:
            return False
        # Recovery is defined by actual downside, not inventory direction:
        # even a larger position can improve both equity measures at a good price.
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
        return quote.bid <= quote.ask and self.bid_admissible(quote.bid, quote.bid_size) and self.ask_admissible(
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
        if self.reserve_depleted:
            not_worse = _sup_superlevel(reserved, slopes[0], cover, slopes[1], reserved)
            above = _sup_superlevel(equity, slopes[2], cover, slopes[3], min(equity, self.floor))
            if not_worse is None and above is None:
                return None
            repair = min(value for value in (not_worse, above) if value is not None)
            return repair if funded is False else max(repair, funded)
        return Fraction(0) if funded is False else funded

    def max_bid_size(self, price: Number) -> Fraction | None:
        """Largest admissible bid size at ``price``; ``None`` if every size is admissible."""
        p = as_fraction(price)
        return Fraction(0) if p > self.adv_band.lo else self._max_size(p, True)

    def max_ask_size(self, price: Number) -> Fraction | None:
        p = as_fraction(price)
        return Fraction(0) if p < self.adv_band.hi else self._max_size(p, False)

    def max_admissible_bid_price(self, size: Number) -> Fraction:
        """Exact bid ceiling for a fixed size, including a fill that restores funding."""
        s = as_fraction(size)
        if s <= 0:
            raise ValueError("size must be positive")
        new_inventory = self.inventory + s
        wide = self.sym_band.widened(self.delta_shock)
        mark = self.cash + _equity(Fraction(0), new_inventory, wide)
        bound = (mark - self.floor) / s
        if self.reserve_depleted:
            repair = (mark - self.reserved_equity) / s
            actual = (self.cash + _equity(Fraction(0), new_inventory, self.sym_band)
                      - min(self.equity, self.floor)) / s
            bound = max(bound, min(repair, actual))
        return min(bound, self.adv_band.lo)

    def min_admissible_ask_price(self, size: Number) -> Fraction:
        """Exact ask floor for a fixed size, including a fill that restores funding."""
        s = as_fraction(size)
        if s <= 0:
            raise ValueError("size must be positive")
        new_inventory = self.inventory - s
        wide = self.sym_band.widened(self.delta_shock)
        mark = self.cash + _equity(Fraction(0), new_inventory, wide)
        bound = (self.floor - mark) / s
        if self.reserve_depleted:
            repair = (self.reserved_equity - mark) / s
            actual = (min(self.equity, self.floor) - self.cash
                      - _equity(Fraction(0), new_inventory, self.sym_band)) / s
            bound = min(bound, max(repair, actual))
        return max(bound, self.adv_band.hi)

    def quote(
        self, best_bid: Number, best_ask: Number, size: Number, tick: Number,
        *, fixed_size: bool = False,
    ) -> Quote:
        """Choose a funded quote using a fixed amount of rational arithmetic.

        The default policy posts the largest funded size up to ``size`` at
        the touch, subject to the adversarial price limit.  If no positive
        size is funded there, it computes the price for the requested size.
        ``fixed_size=True`` always computes that price.  This is a specified
        execution policy, not a claim that touch-first quoting maximizes P&L.
        """
        bb, ba, s, step = (as_fraction(v) for v in (best_bid, best_ask, size, tick))
        if step <= 0 or s <= 0:
            raise ValueError("tick and size must be positive")
        if bb > ba:
            raise ValueError("best_bid must not exceed best_ask")
        bid = min(bb, self.adv_band.lo)
        bid = step * math.floor(bid / step)
        ask = max(ba, self.adv_band.hi)
        ask = step * math.ceil(ask / step)
        bid_max, ask_max = self.max_bid_size(bid), self.max_ask_size(ask)
        bid_size = s if bid_max is None else min(s, bid_max)
        ask_size = s if ask_max is None else min(s, ask_max)
        if fixed_size or bid_size == 0:
            bound = self.max_admissible_bid_price(s)
            bid_size = s
            bid = step * math.floor(min(bid, bound) / step)
        if fixed_size or ask_size == 0:
            bound = self.min_admissible_ask_price(s)
            ask_size = s
            ask = step * math.ceil(max(ask, bound) / step)
        return Quote(bid, bid_size, ask, ask_size)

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
        if not receipt.floor_held and receipt.equity_after < before:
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
    """One discrete decision-step law of a unit resting order.

    ``transitions(t, queue_ahead, depth)`` lists ``(outcome, probability)``
    with exact probabilities summing to one.  An outcome is ``INFORMED`` (the
    order is filled by informed flow), ``UNINFORMED`` (filled by uninformed
    flow) or the next ``(queue_ahead, depth)``.

    ``physical_depth_cap`` belongs to the physical model, not a DP table.
    All transient states satisfy ``0 <= Q < L <= physical_depth_cap``.
    """

    physical_depth_cap: int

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
        if p == 0:
            continue
        if outcome is not INFORMED and outcome is not UNINFORMED:
            q, l = outcome  # type: ignore[misc]
            if not (type(q) is int and type(l) is int and 0 <= q < l <= kernel.physical_depth_cap):
                raise ValueError(f"transition is outside the physical FIFO domain: {outcome}")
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
            for l in range(1, kernel.physical_depth_cap + 1)
            for q in range(l)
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
class PhysicalQueueKernel:
    """Uniformized FIFO law on an explicitly capacity-limited physical level.

    ``physical_depth_cap`` is a model assumption: arrivals at that capacity
    are blocked.  It is never inferred from a cache size.  ``market_order``,
    ``cancel_per_lot``, ``join`` and ``sweep[L]`` are rates; division by the
    fixed ``uniformization_rate`` gives one-step probabilities.  A policy's
    horizon counts these discrete steps, not elapsed wall-clock time.

    Independent per-lot cancellation gives rates ``Q * cancel_per_lot``
    ahead and ``(L - Q - 1) * cancel_per_lot`` behind.  Sweep rates must be
    non-increasing in depth.  Together with the uniformization bound, these
    rules imply stochastic monotonicity in queue quality.
    """

    physical_depth_cap: int
    market_order: Fraction
    cancel_per_lot: Fraction
    join: Fraction
    sweep: tuple[Fraction, ...]
    uniformization_rate: Fraction

    def __init__(
        self,
        physical_depth_cap: int,
        market_order: Number,
        cancel_per_lot: Number,
        join: Number,
        sweep: Sequence[Number],
        uniformization_rate: Number = 1,
    ) -> None:
        if type(physical_depth_cap) is not int or physical_depth_cap < 1:
            raise ValueError("physical_depth_cap must be a positive integer")
        market, cancel, replenish, rate = (
            as_fraction(v) for v in (market_order, cancel_per_lot, join, uniformization_rate)
        )
        hazards = tuple(as_fraction(v) for v in sweep)
        if len(hazards) != physical_depth_cap + 1:
            raise ValueError("sweep needs one rate per depth 0..physical_depth_cap; depth 0 is unused")
        if rate <= 0 or min(market, cancel, replenish, *hazards) < 0:
            raise ValueError("event rates must be non-negative and uniformization_rate positive")
        if any(a < b for a, b in zip(hazards[1:], hazards[2:])):
            raise KernelMonotonicityError("sweep rate must be non-increasing in physical depth")
        if market + (physical_depth_cap - 1) * cancel + replenish + hazards[1] > rate:
            raise ValueError("uniformization_rate is smaller than the maximum physical exit rate")
        object.__setattr__(self, "physical_depth_cap", physical_depth_cap)
        object.__setattr__(self, "market_order", market)
        object.__setattr__(self, "cancel_per_lot", cancel)
        object.__setattr__(self, "join", replenish)
        object.__setattr__(self, "sweep", hazards)
        object.__setattr__(self, "uniformization_rate", rate)

    @property
    def max_depth(self) -> int:
        """Physical capacity; this compatibility property does not size a cache."""
        return self.physical_depth_cap

    @property
    def max_queue(self) -> int:
        return self.physical_depth_cap - 1

    def validate_state(self, queue_ahead: int, depth: int) -> None:
        if not (type(queue_ahead) is int and type(depth) is int
                and 0 <= queue_ahead < depth <= self.physical_depth_cap):
            raise ValueError("FIFO state must satisfy 0 <= Q < L <= physical_depth_cap")

    def transitions(self, t: int, queue_ahead: int, depth: int) -> list[tuple[Outcome, Fraction]]:
        self.validate_state(queue_ahead, depth)
        q, l = queue_ahead, depth
        ahead = q * self.cancel_per_lot
        behind = (l - q - 1) * self.cancel_per_lot
        rate = self.uniformization_rate
        raw = [
            (INFORMED, self.sweep[l]),
            (UNINFORMED if q == 0 else (q - 1, l - 1), self.market_order),
            ((q - 1, l - 1), ahead),
            ((q, l - 1), behind),
            ((q, l + 1) if l < self.physical_depth_cap else (q, l), self.join),
            ((q, l), rate - self.sweep[l] - self.market_order - ahead - behind - self.join),
        ]
        law: dict[Outcome, Fraction] = {}
        for outcome, weight in raw:
            if weight > 0:
                law[outcome] = law.get(outcome, Fraction(0)) + weight / rate
        return list(law.items())


# The old name remains importable, but construction now requires the physical
# model parameters above.  Independent ahead/behind rates are not the same law.
MonotoneQueueKernel = PhysicalQueueKernel


class QueueCancelPolicy:
    """Exact finite-step optimal stopping, computed over reachable FIFO states.

    A hold earns ``gain`` on an uninformed fill, loses ``loss`` on an informed
    fill, and otherwise continues.  Cancellation and unfilled expiry earn
    zero.  Thus ``V_t = max(0, expected hold payoff)``.  The selected action
    maximizes this model's expected net payoff, including good fills forfeited
    by cancellation; an always-cancel policy is not an acceptable substitute.

    ``horizon`` counts discrete transitions of the supplied fixed kernel.
    It is not a wall-clock deadline.  ``cache_depth`` only chooses optional
    eager work; any valid physical state is solved on demand using precisely
    the same rates, capacity and horizon.  No state is clamped into the cache.
    """

    def __init__(
        self,
        kernel: QueueKernel,
        horizon: int,
        payoffs: Mapping[int, tuple[Number, Number]],
        *,
        cache_depth: int = 0,
    ) -> None:
        if type(horizon) is not int or horizon < 1:
            raise ValueError("horizon must be a positive number of discrete transitions")
        if type(cache_depth) is not int or cache_depth < 0:
            raise ValueError("cache_depth must be a non-negative integer")
        self.kernel = kernel
        self.horizon = horizon
        self.max_depth = kernel.physical_depth_cap
        self.max_queue = self.max_depth - 1
        self._payoffs = {q: (as_fraction(gain), as_fraction(loss))
                         for q, (gain, loss) in payoffs.items()}
        if any(gain <= 0 or loss < 0 for gain, loss in self._payoffs.values()):
            raise ValueError("need gain > 0 and loss >= 0")
        self._values: dict[int, dict[tuple[int, int, int], Fraction]] = {
            inventory: {} for inventory in self._payoffs
        }
        self._laws: dict[tuple[int, int, int], dict[Outcome, Fraction]] = {}
        # PhysicalQueueKernel has a constructive coupling proof.  Other
        # kernels must establish the threshold premise over their own domain.
        if type(kernel) is not PhysicalQueueKernel:
            verify_monotone_kernel(kernel, horizon)
        for inventory in self._payoffs:
            for depth in range(1, min(cache_depth, self.max_depth) + 1):
                for ahead in range(depth):
                    self.value(inventory, 0, ahead, depth)

    def _validate(self, inventory: int, t: int, queue_ahead: int, depth: int) -> None:
        if inventory not in self._payoffs:
            raise KeyError(f"no payoff model for inventory {inventory}")
        if type(t) is not int or not 0 <= t <= self.horizon:
            raise ValueError("t must lie between 0 and the discrete horizon")
        if not (type(queue_ahead) is int and type(depth) is int
                and 0 <= queue_ahead < depth <= self.max_depth):
            raise ValueError("FIFO state is outside the stated physical model")

    def value(self, inventory: int, t: int, queue_ahead: int, depth: int) -> Fraction:
        """Exact optimal expected net payoff; cache coverage never changes it."""
        self._validate(inventory, t, queue_ahead, depth)
        cache = self._values[inventory]
        start = (t, queue_ahead, depth)
        gain, loss = self._payoffs[inventory]
        stack = [(start, False)]
        while stack:
            state, ready = stack.pop()
            if state in cache:
                continue
            step, q, l = state
            # The reachability shortcut uses the proved unit-advance law,
            # not a numerical depth boundary.  Generic kernels do not inherit it.
            if step == self.horizon or (
                type(self.kernel) is PhysicalQueueKernel and q >= self.horizon - step
            ):
                cache[state] = Fraction(0)
                continue
            law = self._laws.get(state)
            if law is None:
                law = _law(self.kernel, step, q, l)
                self._laws[state] = law
            if not ready:
                stack.append((state, True))
                for outcome in law:
                    if outcome is not INFORMED and outcome is not UNINFORMED:
                        child = (step + 1, outcome[0], outcome[1])
                        if child not in cache:
                            stack.append((child, False))
                continue
            hold = Fraction(0)
            for outcome, probability in law.items():
                if outcome is UNINFORMED:
                    hold += probability * gain
                elif outcome is INFORMED:
                    hold -= probability * loss
                else:
                    hold += probability * cache[(step + 1, outcome[0], outcome[1])]
            cache[state] = max(Fraction(0), hold)
        return cache[start]

    def threshold(self, inventory: int, t: int, depth: int) -> int:
        """Largest queue position worth retaining; ``-1`` means cancel all."""
        self._validate(inventory, t, 0, depth)
        if t == self.horizon:
            return -1
        lo, hi = -1, depth - 1
        if type(self.kernel) is PhysicalQueueKernel:
            hi = min(hi, self.horizon - t - 1)
        while lo < hi:
            middle = (lo + hi + 1) // 2
            if self.value(inventory, t, middle, depth) > 0:
                lo = middle
            else:
                hi = middle - 1
        return lo

    def should_cancel(self, inventory: int, queue_ahead: int, depth: int, t: int) -> bool:
        """Choose cancellation exactly when its value zero is optimal."""
        return self.value(inventory, t, queue_ahead, depth) == 0


# --------------------------------------------------------------------------- #
# Funded asynchronous Shiryaev-Roberts e-process (section 6)
# --------------------------------------------------------------------------- #


def _log_add_exp(x: float, y: float) -> float:
    hi, lo = (x, y) if x >= y else (y, x)
    if hi == -math.inf:
        return -math.inf
    return hi + math.log1p(math.exp(lo - hi))


def _scaled_fraction(value: Fraction) -> tuple[float, int]:
    """A bounded binary64 mantissa and unbounded exponent for a positive rational."""
    if value == 0:
        return 0.0, 0
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    scaled = value / (1 << exponent) if exponent >= 0 else value * (1 << -exponent)
    mantissa, shift = math.frexp(float(scaled))
    return mantissa, exponent + shift


class FundedESR:
    """One funded Shiryaev-Roberts stream with predictable nonnegative stakes.

    ``settled(e, stake=w)`` updates ``R <- (R+w)e`` and ``S <- S+w``.
    A refunded ticket leaves both unchanged.  Under the common history,
    ``E[I(e-1) | F_previous] <= 0`` and predictable stakes imply that ``R-S``
    is a supermartingale in the mathematical process.

    Stake accounting is exact rational arithmetic.  ``R`` uses a binary64
    mantissa with an unbounded exponent for numerical stability, not an exact
    rational representation of every accumulated statistical value.  The
    representation avoids underflow after long stationary runs and overflow
    on growth; it does not replace the conditional null-model assumption.
    """

    __slots__ = ("_mantissa", "_exponent", "_stake", "_settled", "_called_off")

    def __init__(self) -> None:
        self._mantissa = 0.0
        self._exponent = 0
        self._stake = Fraction(0)
        self._settled = 0
        self._called_off = 0

    def settled(self, e: float, stake: Number = 1) -> None:
        e = float(e)
        w = as_fraction(stake)
        if not (0.0 <= e < math.inf):
            raise ValueError(f"an e-value must be finite and non-negative, got {e!r}")
        if w < 0:
            raise ValueError("funded stake must be non-negative")
        if e == 0.0:
            self._mantissa, self._exponent = 0.0, 0
        else:
            wm, we = _scaled_fraction(w)
            if self._mantissa == 0.0:
                mantissa, exponent = wm, we
            elif wm == 0.0:
                mantissa, exponent = self._mantissa, self._exponent
            else:
                exponent = max(self._exponent, we)
                combined = (math.ldexp(self._mantissa, self._exponent - exponent)
                            + math.ldexp(wm, we - exponent))
                mantissa, shift = math.frexp(combined)
                exponent += shift
            em, ee = math.frexp(e)
            self._mantissa, shift = math.frexp(mantissa * em)
            self._exponent = exponent + ee + shift
        self._stake += w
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
        """Statistic as a double; infinity only when its exponent exceeds that format."""
        try:
            return math.ldexp(self._mantissa, self._exponent)
        except OverflowError:
            return math.inf

    @property
    def S(self) -> Fraction:
        """Exact total settled stake, rather than number of settlement callbacks."""
        return self._stake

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
    channel statistics, its ``S`` the exact total settled stake, and the
    alarm fires, and stays fired, once ``R >= threshold``.  If every settled
    e-value obeys the refund condition conditional on the common filtration,
    ``R - S`` is a supermartingale.  The expected total stake at alarm is at
    least ``threshold * P(alarm ever)``.  This does not assert a detection
    delay or elapsed-time false-alarm rate.

    Channels are summed rather than multiplied into one statistic so that a
    quiet channel cannot dilute evidence in another.  For the same reason
    calibration is two one-sided channels: a single e-value that bets both
    above and below the band loses on one side whatever the outcome.
    """

    def __init__(self, threshold: float) -> None:
        if not math.isfinite(threshold) or not threshold > 0:
            raise ValueError("alarm threshold A must be finite and positive")
        self.threshold = float(threshold)
        self._channels = {channel: FundedESR() for channel in Channel}
        self._alarm_stake: Fraction | None = None

    def channel(self, channel: Channel) -> FundedESR:
        return self._channels[channel]

    def settled(self, e: float, channel: Channel = Channel.TOXICITY, stake: Number = 1) -> bool:
        """Settle one ticket with e-value ``e``; returns whether the alarm is on."""
        self._channels[channel].settled(e, stake)
        return self._record_alarm()

    def _record_alarm(self) -> bool:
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
    def S(self) -> Fraction:
        return sum((process.S for process in self._channels.values()), Fraction(0))

    @property
    def alarmed(self) -> bool:
        return self._alarm_stake is not None

    @property
    def alarm_stake(self) -> Fraction | None:
        """``S`` at the moment the alarm fired."""
        return self._alarm_stake

    def observe_depletion(
        self, depth_before: float, depth_after: float, null_mean: float, bet: float,
        stake: Number = 1,
    ) -> bool:
        """Settle a toxicity ticket on one book tick at our level."""
        score = depletion_fraction(depth_before, depth_after)
        return self.settled(betting_e_value(score, null_mean, bet), Channel.TOXICITY, stake)

    def observe_resolution(
        self, outcome: float, band_lo: float, band_hi: float, bet_above: float, bet_below: float,
        stake: Number = 1,
    ) -> bool:
        """Settle one resolution, routing stake only to directions capable of evidence.

        Above-band evidence is active when ``band_hi < 1`` and ``bet_above > 0``;
        below-band evidence is active when ``band_lo > 0`` and ``bet_below > 0``.
        When both are active, each receives half the stake; when only one is active,
        it receives the full stake and the inactive direction's wealth is preserved
        untouched. When neither is active, no new stake is admitted.
        Both active channels settle before the aggregate alarm is read.
        """
        above, below = calibration_e_values(outcome, band_lo, band_hi, bet_above, bet_below)
        total_stake = as_fraction(stake)
        if total_stake < 0:
            raise ValueError("funded stake must be non-negative")
        above_active = band_hi < 1.0 and bet_above > 0.0
        below_active = band_lo > 0.0 and bet_below > 0.0
        if above_active and below_active:
            half = total_stake / 2
            self._channels[Channel.SEMANTIC_ABOVE].settled(above, half)
            self._channels[Channel.SEMANTIC_BELOW].settled(below, half)
        elif above_active:
            self._channels[Channel.SEMANTIC_ABOVE].settled(above, total_stake)
        elif below_active:
            self._channels[Channel.SEMANTIC_BELOW].settled(below, total_stake)
        return self._record_alarm()

    def void_resolution(self) -> bool:
        """The contract was voided before resolving: both calibration tickets are called off."""
        self.called_off(Channel.SEMANTIC_ABOVE)
        return self.called_off(Channel.SEMANTIC_BELOW)


# --------------------------------------------------------------------------- #
# Opening-time funding escrow ledger for overlapping asynchronous tickets
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class _ScaledReal:
    """Non-negative number represented as ``mantissa * 2**exponent`` (zero underflow/overflow)."""

    mantissa: float
    exponent: int

    @classmethod
    def zero(cls) -> "_ScaledReal":
        return cls(0.0, 0)

    @classmethod
    def from_fraction(cls, value: Fraction) -> "_ScaledReal":
        if value < 0:
            raise ValueError("wealth cannot be negative")
        if value == 0:
            return cls.zero()
        m, e = _scaled_fraction(value)
        return cls(m, e)

    @classmethod
    def from_float(cls, value: float) -> "_ScaledReal":
        value = float(value)
        if not (0.0 <= value < math.inf):
            raise ValueError(f"factor must be finite and non-negative, got {value!r}")
        if value == 0.0:
            return cls.zero()
        m, e = math.frexp(value)
        return cls(m, e)

    def add(self, other: "_ScaledReal") -> "_ScaledReal":
        if self.mantissa == 0.0:
            return other
        if other.mantissa == 0.0:
            return self
        exp = max(self.exponent, other.exponent)
        combined = (
            math.ldexp(self.mantissa, self.exponent - exp)
            + math.ldexp(other.mantissa, other.exponent - exp)
        )
        m, shift = math.frexp(combined)
        return _ScaledReal(m, exp + shift)

    def mul(self, other: "_ScaledReal") -> "_ScaledReal":
        if self.mantissa == 0.0 or other.mantissa == 0.0:
            return _ScaledReal.zero()
        m, shift = math.frexp(self.mantissa * other.mantissa)
        return _ScaledReal(m, self.exponent + other.exponent + shift)

    def split(self, fraction: Fraction) -> tuple["_ScaledReal", "_ScaledReal"]:
        """Split exactly into ``(fraction * self, (1 - fraction) * self)`` without subtraction loss."""
        if not (0 <= fraction <= 1):
            raise ValueError("reserve_fraction must lie in [0, 1]")
        if self.mantissa == 0.0 or fraction == 0:
            return _ScaledReal.zero(), self
        if fraction == 1:
            return self, _ScaledReal.zero()
        return self.mul(_ScaledReal.from_fraction(fraction)), self.mul(_ScaledReal.from_fraction(1 - fraction))

    def to_float(self) -> float:
        if self.mantissa == 0.0:
            return 0.0
        try:
            return math.ldexp(self.mantissa, self.exponent)
        except OverflowError:
            return math.inf

    def log(self) -> float:
        if self.mantissa == 0.0:
            return -math.inf
        return math.log(self.mantissa) + self.exponent * math.log(2.0)


@dataclass(frozen=True, slots=True)
class OpenTicket:
    """Immutable opening-time contract for one asynchronous evidence ticket.

    ``reserved`` (``r_k``) left the available pool at opening; ``new_funding``
    (``w_k``) was admitted into gross funding ``G`` at opening; ``committed``
    equals ``r_k + w_k``. Terms remain fixed if bands change before settlement.
    """

    ticket_id: int
    channel: Channel
    reserved: float
    new_funding: Fraction
    committed: float
    metadata: object = None


class FundedTicketLedger:
    """Opening-time escrow ledger for overlapping, correlated, refundable tickets.

    Each ticket opened under ``F_{open, k}`` reserves ``r_k`` from already
    available settled wealth and admits new funding ``w_k >= 0``, committing
    ``c_k = r_k + w_k``. Reserved wealth leaves the available pool immediately,
    so simultaneously open tickets divide pre-batch wealth additively and can
    never compound capital earned by another ticket after their own opening.

    Accounting separates:
    - ``G`` (``gross_funding``): external funding admitted when tickets open
      (retained after refunds so ``A * P(tau <= T) <= E_P[G_{tau ^ T}]`` holds
      via the supermartingale ``V_t^P - G_t``).
    - ``S`` (``settled_stake``): external funding of completed, scored tickets.

    The alarm triggers strictly on ``available_wealth >= threshold``, never on
    the face value of unresolved pending tickets.
    """

    def __init__(self, threshold: float) -> None:
        if not math.isfinite(threshold) or not threshold > 0:
            raise ValueError("alarm threshold A must be finite and positive")
        self.threshold = float(threshold)
        self._available = _ScaledReal.zero()
        self._gross_funding = Fraction(0)
        self._settled_stake = Fraction(0)
        self._next_id = 1
        self._pending: dict[int, tuple[OpenTicket, _ScaledReal, _ScaledReal]] = {}
        self._alarm_gross_funding: Fraction | None = None
        self._settled_count = 0
        self._refunded_count = 0

    @property
    def available_wealth(self) -> float:
        return self._available.to_float()

    @property
    def log_available_wealth(self) -> float:
        return self._available.log()

    @property
    def gross_funding(self) -> Fraction:
        """``G``: total external funding admitted at ticket opening."""
        return self._gross_funding

    @property
    def settled_stake(self) -> Fraction:
        """``S``: total external funding of completed, scored tickets."""
        return self._settled_stake

    @property
    def pending_tickets(self) -> tuple[OpenTicket, ...]:
        return tuple(item[0] for item in self._pending.values())

    @property
    def alarmed(self) -> bool:
        return self._alarm_gross_funding is not None

    @property
    def alarm_gross_funding(self) -> Fraction | None:
        """``G`` at the moment ``available_wealth`` first reached ``threshold``."""
        return self._alarm_gross_funding

    @property
    def settled_count(self) -> int:
        return self._settled_count

    @property
    def refunded_count(self) -> int:
        return self._refunded_count

    def _record_alarm(self) -> bool:
        if self._alarm_gross_funding is None and self.available_wealth >= self.threshold:
            self._alarm_gross_funding = self._gross_funding
        return self.alarmed

    def open_ticket(
        self,
        new_funding: Number = 1,
        *,
        reserve_fraction: Number = 1,
        channel: Channel = Channel.TOXICITY,
        metadata: object = None,
    ) -> OpenTicket:
        """Commit ``r_k`` from available wealth plus ``w_k`` new funding at opening."""
        w = as_fraction(new_funding)
        frac = as_fraction(reserve_fraction)
        if w < 0:
            raise ValueError("new_funding must be non-negative")
        if not (0 <= frac <= 1):
            raise ValueError("reserve_fraction must lie in [0, 1]")
        reserved_s, remaining_s = self._available.split(frac)
        committed_s = reserved_s.add(_ScaledReal.from_fraction(w))
        ticket_id = self._next_id
        self._next_id += 1
        self._available = remaining_s
        self._gross_funding += w
        ticket = OpenTicket(
            ticket_id=ticket_id,
            channel=channel,
            reserved=reserved_s.to_float(),
            new_funding=w,
            committed=committed_s.to_float(),
            metadata=metadata,
        )
        self._pending[ticket_id] = (ticket, reserved_s, committed_s)
        return ticket

    def open_batch(
        self,
        specs: Sequence[tuple[Channel, Number, Number]],
        *,
        metadata: Sequence[object] | None = None,
    ) -> tuple[OpenTicket, ...]:
        """Open concurrent tickets dividing pre-batch available wealth additively.

        Each entry in ``specs`` is ``(channel, new_funding, reserve_share)``
        where ``reserve_share >= 0`` and ``sum(reserve_share) <= 1``.
        """
        parsed = [(ch, as_fraction(w), as_fraction(sh)) for ch, w, sh in specs]
        if any(w < 0 or sh < 0 for _, w, sh in parsed):
            raise ValueError("new_funding and reserve_share must be non-negative")
        total_share = sum((sh for _, _, sh in parsed), Fraction(0))
        if total_share > 1:
            raise ValueError("batch reserve shares cannot exceed 1")
        if metadata is not None and len(metadata) != len(parsed):
            raise ValueError("metadata length must match batch size")
        pool = self._available
        _, leftover = pool.split(total_share)
        self._available = leftover
        tickets: list[OpenTicket] = []
        for idx, (ch, w, sh) in enumerate(parsed):
            reserved_s, _ = pool.split(sh)
            committed_s = reserved_s.add(_ScaledReal.from_fraction(w))
            ticket_id = self._next_id
            self._next_id += 1
            self._gross_funding += w
            meta = None if metadata is None else metadata[idx]
            ticket = OpenTicket(
                ticket_id=ticket_id,
                channel=ch,
                reserved=reserved_s.to_float(),
                new_funding=w,
                committed=committed_s.to_float(),
                metadata=meta,
            )
            self._pending[ticket_id] = (ticket, reserved_s, committed_s)
            tickets.append(ticket)
        return tuple(tickets)

    def settle_ticket(self, ticket_id: int, e: float) -> bool:
        """Credit ``c_k * e`` to available settled wealth and book ``w_k`` in ``S``."""
        return self.settle_batch(((ticket_id, e),))

    def settle_batch(self, settlements: Sequence[tuple[int, float]]) -> bool:
        """Process genuinely simultaneous settlements atomically before checking alarm."""
        seen: set[int] = set()
        validated: list[tuple[int, _ScaledReal]] = []
        for ticket_id, e in settlements:
            if ticket_id in seen:
                raise ValueError(f"duplicate ticket_id {ticket_id} in settlement batch")
            if ticket_id not in self._pending:
                raise KeyError(f"ticket {ticket_id} is not pending")
            seen.add(ticket_id)
            validated.append((ticket_id, _ScaledReal.from_float(e)))
        for ticket_id, factor in validated:
            ticket, _, committed_s = self._pending.pop(ticket_id)
            self._available = self._available.add(committed_s.mul(factor))
            self._settled_stake += ticket.new_funding
            self._settled_count += 1
        return self._record_alarm()

    def refund_ticket(self, ticket_id: int) -> bool:
        """Return reserved ``r_k`` to available wealth; refund ``w_k`` externally.

        Gross admitted funding ``G`` is retained unchanged; ``S`` does not increase.
        """
        if ticket_id not in self._pending:
            raise KeyError(f"ticket {ticket_id} is not pending")
        _, reserved_s, _ = self._pending.pop(ticket_id)
        self._available = self._available.add(reserved_s)
        self._refunded_count += 1
        return self._record_alarm()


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


# --------------------------------------------------------------------------- #
# Adaptive likelihood-ratio mixture E-SR and Brown-Smith-Sun stopping duality
# --------------------------------------------------------------------------- #


def shrunk_likelihood_ratio_evalue(
    p_null: float, p_alt: float, *, weight: float = 1.0,
) -> float:
    """Shrunk likelihood-ratio e-value ``(1 - weight) + weight * (p_alt / p_null)``.

    For any predictable ``weight in [0, 1]`` and any nonnegative sub-probability
    alternative ``P_alt`` whose support lies within ``supp(P_null)``, the result is
    nonnegative and has conditional expectation at most ``1`` under ``P_null``.
    """
    w = float(weight)
    pn, pa = float(p_null), float(p_alt)
    if not (0.0 <= w <= 1.0):
        raise ValueError("shrinkage weight must lie in [0, 1]")
    if pn < 0.0 or pa < 0.0 or not (math.isfinite(pn) and math.isfinite(pa)):
        raise ValueError("probabilities must be finite and non-negative")
    if pn == 0.0:
        if pa == 0.0:
            return 1.0
        raise ValueError("alternative places positive mass outside null support")
    return (1.0 - w) + w * (pa / pn)


def verify_likelihood_ratio_law(
    null_law: Mapping[object, Fraction],
    alt_law: Mapping[object, Fraction],
    *,
    weight: Number = 1,
) -> Fraction:
    """Compute exact rational ``E_{P0}[e(O)]`` and assert validity (``<= 1``)."""
    w = as_fraction(weight)
    if not (0 <= w <= 1):
        raise ValueError("shrinkage weight must lie in [0, 1]")
    if any(type(p) is not Fraction or p < 0 for p in null_law.values()):
        raise ValueError("null_law must contain non-negative exact Fractions")
    if any(type(p) is not Fraction or p < 0 for p in alt_law.values()):
        raise ValueError("alt_law must contain non-negative exact Fractions")
    if sum(null_law.values(), Fraction(0)) != 1:
        raise ValueError("null_law must sum to one")
    if sum(alt_law.values(), Fraction(0)) > 1:
        raise ValueError("alt_law total mass cannot exceed one")
    mean = Fraction(0)
    for outcome, p0 in null_law.items():
        if p0 == 0:
            continue
        p1 = alt_law.get(outcome, Fraction(0))
        e = (Fraction(1) - w) + w * (p1 / p0)
        if e < 0:
            raise ValueError("likelihood-ratio e-value became negative")
        mean += p0 * e
    if mean > 1:
        raise ValueError("likelihood-ratio e-value has null expectation above 1")
    return mean


class MixtureESRMonitor:
    """Funded Shiryaev-Roberts mixture monitor over a finite bank of alternatives.

    Maintains one ``FundedESR`` stream per candidate alternative ``k`` with fixed
    simplex prior weights ``pi_k > 0`` (``sum pi_k = 1``). Each observation splits
    a predictable stake ``w`` across the components (``w_k = pi_k * w``), so total
    cumulative settled stake is conserved at ``S`` and aggregate wealth
    ``R = sum_k R^{(k)}`` satisfies ``E_0[R_t - S_t | F_{t-1}] <= R_{t-1} - S_{t-1}``
    under the null whenever every component e-value has null mean ``<= 1``.
    """

    __slots__ = ("threshold", "prior_weights", "_streams", "_alarmed")

    def __init__(
        self,
        threshold: float,
        prior_weights: Sequence[Number],
    ) -> None:
        if not (0.0 < threshold < math.inf):
            raise ValueError("alarm threshold must be finite and positive")
        weights = tuple(as_fraction(w) for w in prior_weights)
        if not weights or any(w <= 0 for w in weights):
            raise ValueError("prior_weights must be a non-empty sequence of positive numbers")
        if sum(weights, Fraction(0)) != 1:
            raise ValueError("prior_weights must sum to one")
        self.threshold = float(threshold)
        self.prior_weights = weights
        self._streams = tuple(FundedESR() for _ in weights)
        self._alarmed = False

    @property
    def num_components(self) -> int:
        return len(self._streams)

    @property
    def alarmed(self) -> bool:
        return self._alarmed

    @property
    def S(self) -> Fraction:
        return sum((s.S for s in self._streams), Fraction(0))

    @property
    def settled_stake(self) -> Fraction:
        return self.S

    @property
    def component_wealths(self) -> tuple[float, ...]:
        return tuple(s.R for s in self._streams)

    @property
    def log_R(self) -> float:
        acc = -math.inf
        for s in self._streams:
            acc = _log_add_exp(acc, s.log_R)
        return acc

    @property
    def R(self) -> float:
        return sum(s.R for s in self._streams)

    @property
    def wealth(self) -> float:
        return self.R

    def observe_ratios(self, e_values: Sequence[float], stake: Number = 1) -> bool:
        """Feed one aligned vector of component e-values and check the aggregate alarm."""
        if len(e_values) != len(self._streams):
            raise ValueError("one e-value is required per mixture component")
        total_stake = as_fraction(stake)
        if total_stake < 0:
            raise ValueError("stake must be non-negative")
        for stream, weight, e in zip(self._streams, self.prior_weights, e_values):
            stream.settled(e, stake=total_stake * weight)
        if self.log_R >= math.log(self.threshold):
            self._alarmed = True
        return self._alarmed


def bss_stopping_path_bound(
    stop_rewards: Sequence[float],
    hold_post_values: Sequence[float],
    hold_expected_values: Sequence[float],
) -> float:
    """Brown-Smith-Sun information-relaxation upper bound along one stopping trajectory.

    For a realized episode of length ``T = len(hold_post_values)`` (so candidate
    stopping times are ``tau = 0, 1, ..., T`` with realized stop/terminal rewards
    ``stop_rewards[0..T]``):
    - ``hold_post_values[s]`` is ``W_{s+1}(O_s)`` (realized terminal reward or
      causal continuation approximation ``V_hat_{s+1}(S_{s+1})`` after holding at step ``s``).
    - ``hold_expected_values[s]`` is ``E[W_{s+1}(O_s) | F_s, HOLD]`` (must equal or
      upper-bound the exact conditional expectation under the causal filtration).

    The dual penalty ``Z(tau) = sum_{s < tau} (W_{s+1}(O_s) - E[W_{s+1} | F_s])`` has
    nonpositive expectation under every causal stopping time ``tau``, so
    ``max_{tau} (stop_rewards[tau] - Z(tau))`` has expectation ``>= V*`` (and equals
    ``V*`` identically on every path when ``V_hat = V*``).
    """
    t_len = len(hold_post_values)
    if len(hold_expected_values) != t_len or len(stop_rewards) != t_len + 1:
        raise ValueError("stop_rewards must have length len(hold_post_values) + 1")
    best = float(stop_rewards[0])
    cum_penalty = 0.0
    for s in range(t_len):
        cum_penalty += float(hold_post_values[s]) - float(hold_expected_values[s])
        candidate = float(stop_rewards[s + 1]) - cum_penalty
        if candidate > best:
            best = candidate
    return best


def exact_bss_stopping_tree(
    kernel: QueueKernel,
    horizon: int,
    gain: Number,
    loss: Number,
    init_ahead: int,
    init_depth: int,
    value_hat: Mapping[tuple[int, int, int], Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    """Compute exact rational ``(expected_bss_upper, min_path_upper, max_path_upper)``
    over the full finite transition tree of ``kernel`` from ``(0, init_ahead, init_depth)``.

    Zero Monte Carlo variance: enumerates the exact discrete probability measure on
    paths of length ``<= horizon``. When ``value_hat`` equals the exact Bellman
    value function ``V*``, all three returned rationals equal ``V*(0, init_ahead, init_depth)``.
    """
    g, c = as_fraction(gain), as_fraction(loss)
    if type(horizon) is not int or horizon < 1:
        raise ValueError("horizon must be a positive integer")
    kernel.validate_state(init_ahead, init_depth)

    def v_at(step: int, q: int, l: int) -> Fraction:
        if step >= horizon:
            return Fraction(0)
        return value_hat.get((step, q, l), Fraction(0))

    total_expected = Fraction(0)
    min_path: Fraction | None = None
    max_path: Fraction | None = None

    def dfs(step: int, q: int, l: int, prob: Fraction, cum_pen: Fraction, best_so_far: Fraction) -> None:
        nonlocal total_expected, min_path, max_path
        if step == horizon:
            val = max(best_so_far, Fraction(0) - cum_pen)
            total_expected += prob * val
            min_path = val if min_path is None else min(min_path, val)
            max_path = val if max_path is None else max(max_path, val)
            return
        law = _law(kernel, step, q, l)
        expected_w = Fraction(0)
        for outcome, p in law.items():
            if outcome is UNINFORMED:
                expected_w += p * g
            elif outcome is INFORMED:
                expected_w -= p * c
            else:
                expected_w += p * v_at(step + 1, outcome[0], outcome[1])
        for outcome, p in law.items():
            next_prob = prob * p
            if outcome is UNINFORMED:
                next_pen = cum_pen + (g - expected_w)
                val = max(best_so_far, g - next_pen)
                total_expected += next_prob * val
                min_path = val if min_path is None else min(min_path, val)
                max_path = val if max_path is None else max(max_path, val)
            elif outcome is INFORMED:
                next_pen = cum_pen + (-c - expected_w)
                val = max(best_so_far, -c - next_pen)
                total_expected += next_prob * val
                min_path = val if min_path is None else min(min_path, val)
                max_path = val if max_path is None else max(max_path, val)
            else:
                nq, nl = outcome
                next_pen = cum_pen + (v_at(step + 1, nq, nl) - expected_w)
                next_best = max(best_so_far, Fraction(0) - next_pen)
                dfs(step + 1, nq, nl, next_prob, next_pen, next_best)

    dfs(0, init_ahead, init_depth, Fraction(1), Fraction(0), Fraction(0))
    assert min_path is not None and max_path is not None
    return total_expected, min_path, max_path
