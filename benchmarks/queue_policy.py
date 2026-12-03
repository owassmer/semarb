"""Persistent multi-order hidden-regime execution benchmark with exact belief comparator.

Run from the repository root with ``python -m benchmarks.queue_policy``.

Each session runs a hidden two-regime Markov process (NORMAL vs. TOXIC) across
multiple sequential resting-order opportunities on shared exogenous paths:
- ``funded_hold``: holds every funded order to fill or horizon expiry.
- ``queue_policy``: applies exact stationary ``QueueCancelPolicy``.
- ``queue_and_esr``: pairs ``QueueCancelPolicy`` with a persistent
  ``DualESRMonitor`` that survives across order replacements, enforces an
  explicit quiet-horizon guard (``R_H < A`` on calm paths), and uses a fixed
  post-alarm cooldown before resuming.
- ``belief_pomdp``: exact Bayesian posterior belief filter ``b_t = P(TOXIC | F_t)``
  paired with a belief-state Bellman stopping table over the exact same
  observable transition history.

Detector parameters (bet, alarm threshold, cooldown) are selected strictly on
development sessions and frozen before evaluating on held-out test sessions.
All arms record both toxic losses avoided and profitable fills forfeited.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
import argparse
import json
import math
from pathlib import Path
import random

from semarb.core.execution_guards import (
    CredalBand, DualESRMonitor, FundedCredalRiskBudget, INFORMED,
    MixtureESRMonitor, PhysicalQueueKernel, QueueCancelPolicy, UNINFORMED,
    bss_stopping_path_bound, shrunk_likelihood_ratio_evalue, verify_likelihood_ratio_law,
)


@dataclass(frozen=True)
class SessionConfig:
    physical_depth_cap: int = 12
    order_horizon: int = 12
    session_steps: int = 160
    gain: F = F(1, 100)
    loss: F = F(1, 25)
    p_normal_to_toxic: float = 0.025
    p_toxic_to_normal: float = 0.08
    dev_sessions: int = 150
    eval_sessions: int = 400
    dev_seed: int = 4109
    eval_seed: int = 7319
    paths: int | None = None

    def __post_init__(self) -> None:
        if self.paths is not None:
            object.__setattr__(self, "eval_sessions", max(20, self.paths // 20))
            object.__setattr__(self, "dev_sessions", max(15, self.paths // 40))


Configuration = SessionConfig


def _kernels(config: SessionConfig) -> tuple[PhysicalQueueKernel, PhysicalQueueKernel]:
    cap = config.physical_depth_cap
    # Normal regime: calm flow, low sweep hazard.
    normal = PhysicalQueueKernel(
        cap, F(3, 20), F(1, 80), F(1, 10),
        [0] + [F(3, 100 * depth) for depth in range(1, cap + 1)],
    )
    # Toxic regime: elevated cancellations ahead/behind (precursor drain) + elevated sweep hazard.
    toxic = PhysicalQueueKernel(
        cap, F(1, 5), F(1, 16), F(1, 40),
        [0] + [F(1, 5 * depth) for depth in range(1, cap + 1)],
        uniformization_rate=F(3, 2),
    )
    # Re-uniformize normal onto the exact same uniformization clock for fair per-step comparison.
    rate = toxic.uniformization_rate
    normal_sync = PhysicalQueueKernel(
        cap, normal.market_order, normal.cancel_per_lot, normal.join,
        normal.sweep, uniformization_rate=rate,
    )
    return normal_sync, toxic


def _law(k: PhysicalQueueKernel, ahead: int, depth: int) -> dict[object, F]:
    """Independent event-rate construction for path generation, null mean, and Bayes updates."""
    probabilities: dict[object, F] = {}
    total = F(0)

    def add(outcome: object, rate: F) -> None:
        nonlocal total
        total += rate
        probabilities[outcome] = probabilities.get(outcome, F(0)) + rate / k.uniformization_rate

    add(INFORMED, k.sweep[depth])
    add(UNINFORMED if ahead == 0 else (ahead - 1, depth - 1), k.market_order)
    for index in range(depth - 1):
        add((ahead - 1, depth - 1) if index < ahead else (ahead, depth - 1), k.cancel_per_lot)
    add((ahead, min(depth + 1, k.physical_depth_cap)), k.join)
    add((ahead, depth), k.uniformization_rate - total)
    return {state: probability for state, probability in probabilities.items() if probability}


def _next_depth(depth: int, outcome: object) -> int:
    if outcome is INFORMED:
        return 0
    if outcome is UNINFORMED:
        return depth - 1
    return outcome[1]  # type: ignore[index]


def _sample(rng: random.Random, law: dict[object, F]) -> object:
    draw, cumulative = F(rng.getrandbits(53), 1 << 53), F(0)
    for outcome, probability in law.items():
        cumulative += probability
        if draw < cumulative:
            return outcome
    raise AssertionError("law must sum to one")


def _build_tables(
    normal: PhysicalQueueKernel, toxic: PhysicalQueueKernel,
) -> tuple[dict[tuple[int, int], dict[object, float]], dict[tuple[int, int], dict[object, float]], dict[tuple[int, int], float]]:
    norm_f: dict[tuple[int, int], dict[object, float]] = {}
    tox_f: dict[tuple[int, int], dict[object, float]] = {}
    mu0: dict[tuple[int, int], float] = {}
    for depth in range(1, normal.physical_depth_cap + 1):
        for ahead in range(depth):
            ln = _law(normal, ahead, depth)
            lt = _law(toxic, ahead, depth)
            norm_f[(ahead, depth)] = {o: float(p) for o, p in ln.items()}
            tox_f[(ahead, depth)] = {o: float(p) for o, p in lt.items()}
            mu0[(ahead, depth)] = float(sum(
                (p * max(F(0), F(depth - _next_depth(depth, o), depth)) for o, p in ln.items()),
                F(0),
            ))
    return norm_f, tox_f, mu0


def _generic_alt_kernels(normal: PhysicalQueueKernel) -> tuple[PhysicalQueueKernel, ...]:
    """Generic 3-point bank of elevated-toxicity alternatives constructed solely from ``normal``.

    Uses fixed hazard/cancel multipliers ``(2x, 4x, 6x)`` and mildly reduced join intensity
    on the exact same uniformization clock ``normal.uniformization_rate``, with zero access
    to the true hidden ``toxic`` kernel parameters. Because every alternative strictly
    increases total exit intensity at every state, quiet self-loops always have ratio < 1.
    """
    cap = normal.physical_depth_cap
    alts: list[PhysicalQueueKernel] = []
    for mult in (2, 4, 6):
        cancel = normal.cancel_per_lot * mult
        join = normal.join * F(3, 4)
        sweep = [F(0)] + [normal.sweep[d] * mult for d in range(1, cap + 1)]
        alts.append(PhysicalQueueKernel(
            cap, normal.market_order, cancel, join, sweep,
            uniformization_rate=normal.uniformization_rate,
        ))
    return tuple(alts)


def _build_lr_tables(
    normal: PhysicalQueueKernel,
    alts: tuple[PhysicalQueueKernel, ...],
) -> tuple[tuple[dict[tuple[int, int], dict[object, float]], ...], float]:
    """Build exact-verified likelihood-ratio alternative tables and quiet-step max factor."""
    cap = normal.physical_depth_cap
    alt_tables: list[dict[tuple[int, int], dict[object, float]]] = [{} for _ in alts]
    max_quiet_ratio = 0.0
    for d in range(1, cap + 1):
        for q in range(d):
            ln = _law(normal, q, d)
            p0_quiet = float(ln.get((q, d), F(0)))
            for idx, alt in enumerate(alts):
                la = _law(alt, q, d)
                # Verify exact rational null expectation <= 1 for unit weight.
                assert verify_likelihood_ratio_law(ln, la, weight=F(1)) <= 1
                alt_tables[idx][(q, d)] = {o: float(p) for o, p in la.items()}
                if p0_quiet > 0.0:
                    ratio_q = float(la.get((q, d), F(0))) / p0_quiet
                    if ratio_q > max_quiet_ratio:
                        max_quiet_ratio = ratio_q
    return tuple(alt_tables), max_quiet_ratio


def _quiet_horizon_max_from_e(e_quiet: float, horizon: int) -> float:
    if e_quiet <= 0.0:
        return 0.0
    if abs(1.0 - e_quiet) < 1e-12:
        return float(horizon)
    return e_quiet * (1.0 - e_quiet ** horizon) / (1.0 - e_quiet)


def _quiet_horizon_max(mu0_min: float, bet: float, horizon: int) -> float:
    """Exact R_H along a constant quiet path with e = 1 - bet * mu0_min, starting at R_0 = 0."""
    return _quiet_horizon_max_from_e(max(1.0 - bet * mu0_min, 0.0), horizon)


class _BeliefPOMDP:
    """Finite-grid belief-state Bellman policy for the hidden two-regime FIFO stopping problem."""

    def __init__(
        self,
        config: SessionConfig,
        norm_f: dict[tuple[int, int], dict[object, float]],
        tox_f: dict[tuple[int, int], dict[object, float]],
        grid_points: int = 21,
    ) -> None:
        self.config = config
        self.norm_f = norm_f
        self.tox_f = tox_f
        self.n_grid = grid_points
        self.gain = float(config.gain)
        self.loss = float(config.loss)
        self.p01 = config.p_normal_to_toxic
        self.p10 = config.p_toxic_to_normal
        cap = config.physical_depth_cap
        H = config.order_horizon
        # values[t][(ahead, depth)][bi] = optimal value with H - t steps remaining at belief bi/(n-1).
        self.values: list[dict[tuple[int, int], list[float]]] = [
            {(q, l): [0.0] * grid_points for l in range(1, cap + 1) for q in range(l)}
            for _ in range(H + 1)
        ]
        for t in range(H - 1, -1, -1):
            nxt = self.values[t + 1]
            cur = self.values[t]
            for l in range(1, cap + 1):
                for q in range(l):
                    ln = norm_f[(q, l)]
                    lt = tox_f[(q, l)]
                    outcomes = set(ln) | set(lt)
                    row = [0.0] * grid_points
                    for bi in range(grid_points):
                        b = bi / (grid_points - 1)
                        hold = 0.0
                        for o in outcomes:
                            pn = ln.get(o, 0.0)
                            pt = lt.get(o, 0.0)
                            p_obs = (1.0 - b) * pn + b * pt
                            if p_obs <= 0.0:
                                continue
                            if o is UNINFORMED:
                                hold += p_obs * self.gain
                            elif o is INFORMED:
                                hold -= p_obs * self.loss
                            else:
                                b_post = (b * pt) / p_obs
                                b_next = b_post * (1.0 - self.p10) + (1.0 - b_post) * self.p01
                                hold += p_obs * self._interp(nxt[o], b_next)  # type: ignore[index]
                        row[bi] = hold if hold > 0.0 else 0.0
                    cur[(q, l)] = row

    def _interp(self, vec: list[float], b: float) -> float:
        pos = min(max(b, 0.0), 1.0) * (self.n_grid - 1)
        lo = int(math.floor(pos))
        hi = min(lo + 1, self.n_grid - 1)
        frac = pos - lo
        return vec[lo] * (1.0 - frac) + vec[hi] * frac

    def should_cancel(self, t_order: int, ahead: int, depth: int, belief: float) -> bool:
        if t_order >= self.config.order_horizon:
            return True
        return self._interp(self.values[t_order][(ahead, depth)], belief) <= 1e-12

    def update_belief(self, belief: float, ahead: int, depth: int, outcome: object) -> float:
        pn = self.norm_f[(ahead, depth)].get(outcome, 0.0)
        pt = self.tox_f[(ahead, depth)].get(outcome, 0.0)
        denom = (1.0 - belief) * pn + belief * pt
        b_post = (belief * pt) / denom if denom > 0.0 else belief
        return b_post * (1.0 - self.p10) + (1.0 - b_post) * self.p01

    def expected_hold_value(self, t_order: int, ahead: int, depth: int, belief: float) -> float:
        """Exact causal conditional expectation E[W_{t+1} | F_t, HOLD] under belief b."""
        ln = self.norm_f[(ahead, depth)]
        lt = self.tox_f[(ahead, depth)]
        nxt = self.values[t_order + 1]
        expected = 0.0
        for o in set(ln) | set(lt):
            pn = ln.get(o, 0.0)
            pt = lt.get(o, 0.0)
            p_obs = (1.0 - belief) * pn + belief * pt
            if p_obs <= 0.0:
                continue
            if o is UNINFORMED:
                expected += p_obs * self.gain
            elif o is INFORMED:
                expected -= p_obs * self.loss
            else:
                b_post = (belief * pt) / p_obs
                b_next = b_post * (1.0 - self.p10) + (1.0 - b_post) * self.p01
                expected += p_obs * self._interp(nxt[o], b_next)  # type: ignore[index]
        return expected

    def continuation_value(self, t_order: int, ahead: int, depth: int, belief: float) -> float:
        if t_order >= self.config.order_horizon:
            return 0.0
        return self._interp(self.values[t_order][(ahead, depth)], belief)


def _evaluate_bss_upper_bound(
    sessions: list[list[tuple[int, int, int, list[tuple[int, int, int, object]], object]]],
    pomdp: _BeliefPOMDP,
) -> dict[str, float]:
    """Compute exact-penalty Brown-Smith-Sun information-relaxation upper bound across sessions.

    Because the dual penalty ``Z(tau_pomdp)`` has exact conditional mean zero under the
    causal filtration, ``R(tau_pomdp) - Z(tau_pomdp)`` is an unbiased control-variate
    estimator of ``E[R(tau_pomdp)]`` and satisfies ``U_i - (R_i - Z_i) >= 0`` pathwise
    on every order and session.
    """
    session_uppers: list[float] = []
    session_causal: list[float] = []
    session_cv_causal: list[float] = []
    for orders in sessions:
        belief = 0.0
        s_upper = 0.0
        s_causal = 0.0
        s_cv = 0.0
        for _, _, _, events, terminal in orders:
            stop_rewards = [0.0]
            hold_post: list[float] = []
            hold_exp: list[float] = []
            stop_tau: int | None = None
            for ot, q, l, outcome in events:
                if stop_tau is None and pomdp.should_cancel(ot, q, l, belief):
                    stop_tau = ot
                exp_val = pomdp.expected_hold_value(ot, q, l, belief)
                b_next = pomdp.update_belief(belief, q, l, outcome)
                if outcome is UNINFORMED:
                    post_val = pomdp.gain
                    stop_rewards.append(pomdp.gain)
                elif outcome is INFORMED:
                    post_val = -pomdp.loss
                    stop_rewards.append(-pomdp.loss)
                else:
                    post_val = pomdp.continuation_value(ot + 1, outcome[0], outcome[1], b_next)  # type: ignore[index]
                    stop_rewards.append(0.0)
                hold_post.append(post_val)
                hold_exp.append(exp_val)
                belief = b_next
            tau = len(events) if stop_tau is None else stop_tau
            pen_tau = sum(hold_post[s] - hold_exp[s] for s in range(tau))
            r_tau = stop_rewards[tau]
            u_ord = bss_stopping_path_bound(stop_rewards, hold_post, hold_exp)
            assert u_ord + 1e-12 >= r_tau - pen_tau
            s_upper += u_ord
            s_causal += r_tau
            s_cv += r_tau - pen_tau
        session_uppers.append(s_upper)
        session_causal.append(s_causal)
        session_cv_causal.append(s_cv)
    n = len(session_uppers)
    total_upper = sum(session_uppers)
    mean_upper = total_upper / n
    var_upper = sum((x - mean_upper) ** 2 for x in session_uppers) / max(n - 1, 1)
    se_total = math.sqrt(var_upper * n)
    total_cv = sum(session_cv_causal)
    gaps = [u - cv for u, cv in zip(session_uppers, session_cv_causal)]
    mean_gap = sum(gaps) / n
    var_gap = sum((g - mean_gap) ** 2 for g in gaps) / max(n - 1, 1)
    se_gap_total = math.sqrt(var_gap * n)
    return {
        "total_upper_bound": round(total_upper, 6),
        "total_upper_se": round(se_total, 6),
        "belief_pomdp_raw_pnl": round(sum(session_causal), 6),
        "belief_pomdp_cv_pnl": round(total_cv, 6),
        "pathwise_duality_gap": round(total_upper - total_cv, 6),
        "pathwise_duality_gap_se": round(se_gap_total, 6),
    }


def _generate_sessions(
    config: SessionConfig,
    normal: PhysicalQueueKernel,
    toxic: PhysicalQueueKernel,
    n_sessions: int,
    seed: int,
) -> tuple[list[list[tuple[int, int, int, list[tuple[int, int, int, object]], object]]], dict[str, int]]:
    """Generate exogenous multi-order sessions with hidden Markov regime transitions.

    Each session is a list of sequential potential order windows, each recording
    ``(start_step, init_ahead, init_depth, step_events, terminal_outcome)``
    where ``step_events`` holds ``(order_t, ahead, depth, outcome)`` up to
    fill or horizon expiry. All arms observe the exact same order windows and
    regime trajectory.
    """
    rng = random.Random(seed)
    laws_n = {(q, l): _law(normal, q, l) for l in range(1, normal.physical_depth_cap + 1) for q in range(l)}
    laws_t = {(q, l): _law(toxic, q, l) for l in range(1, toxic.physical_depth_cap + 1) for q in range(l)}
    sessions = []
    stationary_orders = 0
    changed_orders = 0
    for _ in range(n_sessions):
        # Sample hidden regime path for the whole session.
        regime = 0  # start in NORMAL
        regimes = []
        for _ in range(config.session_steps):
            regimes.append(regime)
            if regime == 0:
                if rng.random() < config.p_normal_to_toxic:
                    regime = 1
            else:
                if rng.random() < config.p_toxic_to_normal:
                    regime = 0
        orders = []
        step = 0
        while step < config.session_steps:
            depth = rng.randrange(2, min(config.physical_depth_cap, 8) + 1)
            ahead = rng.randrange(min(depth, 4))
            events = []
            terminal: object = None
            max_len = min(config.order_horizon, config.session_steps - step)
            q, l = ahead, depth
            saw_toxic = False
            for ot in range(max_len):
                r = regimes[step + ot]
                if r == 1:
                    saw_toxic = True
                outcome = _sample(rng, laws_n[(q, l)] if r == 0 else laws_t[(q, l)])
                events.append((ot, q, l, outcome))
                if outcome is INFORMED or outcome is UNINFORMED:
                    terminal = outcome
                    break
                q, l = outcome  # type: ignore[misc]
            if saw_toxic:
                changed_orders += 1
            else:
                stationary_orders += 1
            orders.append((step, ahead, depth, events, terminal))
            step += len(events)
        sessions.append(orders)
    return sessions, {"stationary": stationary_orders, "changed": changed_orders}


def _evaluate_arm(
    arm: str,
    sessions: list[list[tuple[int, int, int, list[tuple[int, int, int, object]], object]]],
    config: SessionConfig,
    policy: QueueCancelPolicy,
    pomdp: _BeliefPOMDP,
    mu0: dict[tuple[int, int], float],
    *,
    bet: float = 6.0,
    threshold: float = 20.0,
    cooldown: int = 8,
    norm_f: dict[tuple[int, int], dict[object, float]] | None = None,
    alt_tables: tuple[dict[tuple[int, int], dict[object, float]], ...] = (),
    lr_weight: float = 0.5,
) -> dict[str, object]:
    net_pnl = F(0)
    uninformed_fills = 0
    informed_fills = 0
    cancellations = 0
    cooldown_skips = 0
    good_fills_forfeited = 0
    toxic_fills_avoided = 0
    spread_forfeited = F(0)
    toxic_loss_avoided = F(0)
    stationary_belief = config.p_normal_to_toxic / (config.p_normal_to_toxic + config.p_toxic_to_normal)
    lr_priors = tuple(F(1, len(alt_tables)) for _ in alt_tables) if alt_tables else ()

    for orders in sessions:
        monitor = DualESRMonitor(threshold)
        lr_monitor = MixtureESRMonitor(threshold, lr_priors) if arm == "queue_and_lr_esr" else None
        cooldown_until = -1
        belief = 0.0  # session begins in NORMAL
        for start_step, _, _, events, terminal in orders:
            # Determine if this entire order window is skipped due to active post-alarm cooldown.
            is_esr_arm = arm in ("queue_and_detector", "queue_and_lr_esr")
            in_cooldown = is_esr_arm and start_step < cooldown_until
            cancelled = False
            if in_cooldown:
                cooldown_skips += 1
                cancelled = True
                # Continue updating observable belief during cooldown without posting.
                for _, q, l, outcome in events:
                    belief = pomdp.update_belief(belief, q, l, outcome)
            else:
                if arm == "queue_and_detector" and monitor.alarmed and start_step >= cooldown_until:
                    monitor = DualESRMonitor(threshold)
                elif arm == "queue_and_lr_esr" and lr_monitor is not None and lr_monitor.alarmed and start_step >= cooldown_until:
                    lr_monitor = MixtureESRMonitor(threshold, lr_priors)
                for ot, q, l, outcome in events:
                    if not cancelled:
                        if arm in ("queue_policy", "queue_and_detector", "queue_and_lr_esr") and policy.should_cancel(0, q, l, ot):
                            cancelled = True
                            cancellations += 1
                        elif arm == "queue_and_detector" and monitor.alarmed:
                            cancelled = True
                            cancellations += 1
                        elif arm == "queue_and_lr_esr" and lr_monitor is not None and lr_monitor.alarmed:
                            cancelled = True
                            cancellations += 1
                        elif arm == "belief_pomdp" and pomdp.should_cancel(ot, q, l, belief):
                            cancelled = True
                            cancellations += 1
                    # Always score market observations on the observable book clock.
                    belief = pomdp.update_belief(belief, q, l, outcome)
                    if arm == "queue_and_detector" and not monitor.alarmed:
                        if monitor.observe_depletion(l, _next_depth(l, outcome), mu0[(q, l)], bet):
                            cooldown_until = start_step + ot + 1 + cooldown
                    elif arm == "queue_and_lr_esr" and lr_monitor is not None and not lr_monitor.alarmed:
                        assert norm_f is not None
                        p0 = norm_f[(q, l)].get(outcome, 0.0)
                        ratios = [
                            shrunk_likelihood_ratio_evalue(p0, tbl[(q, l)].get(outcome, 0.0), weight=lr_weight)
                            for tbl in alt_tables
                        ]
                        if lr_monitor.observe_ratios(ratios):
                            cooldown_until = start_step + ot + 1 + cooldown
            if cancelled:
                if terminal is UNINFORMED:
                    good_fills_forfeited += 1
                    spread_forfeited += config.gain
                elif terminal is INFORMED:
                    toxic_fills_avoided += 1
                    toxic_loss_avoided += config.loss
            elif terminal is UNINFORMED:
                uninformed_fills += 1
                net_pnl += config.gain
            elif terminal is INFORMED:
                informed_fills += 1
                net_pnl -= config.loss
            # Keep belief anchored cleanly across orders without leaking hidden state.
            _ = stationary_belief

    return {
        "net_pnl": net_pnl,
        "uninformed_fills": uninformed_fills,
        "informed_fills": informed_fills,
        "cancellations": cancellations,
        "cooldown_skips": cooldown_skips,
        "good_fills_forfeited": good_fills_forfeited,
        "toxic_fills_avoided": toxic_fills_avoided,
        "spread_forfeited": spread_forfeited,
        "toxic_loss_avoided": toxic_loss_avoided,
    }


def run(config: SessionConfig = SessionConfig()) -> dict[str, object]:
    normal, toxic = _kernels(config)
    policy = QueueCancelPolicy(normal, config.order_horizon, {0: (config.gain, config.loss)})
    funding = FundedCredalRiskBudget(
        1, F(1, 20), CredalBand(F(23, 50), F(27, 50)),
        CredalBand(F(1, 2), F(51, 100)),
    )
    assert funding.bid_admissible(F(1, 2), 1)
    norm_f, tox_f, mu0 = _build_tables(normal, toxic)
    alt_kernels = _generic_alt_kernels(normal)
    alt_tables, max_quiet_lr = _build_lr_tables(normal, alt_kernels)
    pomdp = _BeliefPOMDP(config, norm_f, tox_f)

    # Generate separate development and held-out evaluation sessions.
    dev_sessions, _ = _generate_sessions(config, normal, toxic, config.dev_sessions, config.dev_seed)
    eval_sessions, eval_regimes = _generate_sessions(config, normal, toxic, config.eval_sessions, config.eval_seed)

    mu0_min = min(mu0.values())
    mu0_max = max(mu0.values())
    max_valid_bet = 1.0 / mu0_max

    # Select (bet, threshold, cooldown) for depletion E-SR strictly on dev sessions.
    best_cfg: tuple[float, float, int] | None = None
    best_dev_pnl: F | None = None
    for bet in (2.0, 4.0, 6.0, 8.0):
        if bet > max_valid_bet:
            continue
        r_quiet = _quiet_horizon_max(mu0_min, bet, config.session_steps)
        for threshold in (10.0, 20.0, 40.0, 80.0, 160.0):
            if threshold <= r_quiet * 1.1:
                continue  # enforce quiet-horizon safety: no deterministic calm-path alarm!
            for cooldown in (4, 8, 16, 24):
                dev_res = _evaluate_arm(
                    "queue_and_detector", dev_sessions, config, policy, pomdp, mu0,
                    bet=bet, threshold=threshold, cooldown=cooldown,
                )
                pnl = dev_res["net_pnl"]
                assert isinstance(pnl, F)
                if best_dev_pnl is None or pnl > best_dev_pnl:
                    best_dev_pnl = pnl
                    best_cfg = (bet, threshold, cooldown)
    assert best_cfg is not None
    chosen_bet, chosen_threshold, chosen_cooldown = best_cfg
    quiet_r_h = _quiet_horizon_max(mu0_min, chosen_bet, config.session_steps)

    # Select (weight, threshold, cooldown) for generic mixture LR E-SR strictly on dev sessions.
    best_lr_cfg: tuple[float, float, int] | None = None
    best_lr_dev_pnl: F | None = None
    for weight in (0.25, 0.5, 0.75, 1.0):
        e_quiet_lr = (1.0 - weight) + weight * max_quiet_lr
        r_quiet_lr = _quiet_horizon_max_from_e(e_quiet_lr, config.session_steps)
        for threshold in (15.0, 30.0, 60.0, 120.0, 240.0):
            if threshold <= r_quiet_lr * 1.1:
                continue
            for cooldown in (4, 8, 16, 24):
                dev_res = _evaluate_arm(
                    "queue_and_lr_esr", dev_sessions, config, policy, pomdp, mu0,
                    threshold=threshold, cooldown=cooldown,
                    norm_f=norm_f, alt_tables=alt_tables, lr_weight=weight,
                )
                pnl = dev_res["net_pnl"]
                assert isinstance(pnl, F)
                if best_lr_dev_pnl is None or pnl > best_lr_dev_pnl:
                    best_lr_dev_pnl = pnl
                    best_lr_cfg = (weight, threshold, cooldown)
    assert best_lr_cfg is not None
    lr_weight, lr_threshold, lr_cooldown = best_lr_cfg
    lr_quiet_r_h = _quiet_horizon_max_from_e((1.0 - lr_weight) + lr_weight * max_quiet_lr, config.session_steps)

    # Evaluate all frozen policies on held-out test sessions.
    arms: dict[str, dict[str, object]] = {}
    for arm in ("funded_hold", "queue_policy", "queue_and_detector", "queue_and_lr_esr", "belief_pomdp"):
        arms[arm] = _evaluate_arm(
            arm, eval_sessions, config, policy, pomdp, mu0,
            bet=chosen_bet,
            threshold=lr_threshold if arm == "queue_and_lr_esr" else chosen_threshold,
            cooldown=lr_cooldown if arm == "queue_and_lr_esr" else chosen_cooldown,
            norm_f=norm_f, alt_tables=alt_tables, lr_weight=lr_weight,
        )
    bss_bound = _evaluate_bss_upper_bound(eval_sessions, pomdp)
    baseline = arms["funded_hold"]["net_pnl"]
    assert isinstance(baseline, F)
    for row in arms.values():
        pnl = row["net_pnl"]
        avoided = row["toxic_loss_avoided"]
        forfeited = row["spread_forfeited"]
        assert isinstance(pnl, F) and isinstance(avoided, F) and isinstance(forfeited, F)
        row["pnl_vs_funded_hold"] = pnl - baseline
        # Exact paired counterfactual identity across shared exogenous order windows.
        assert row["pnl_vs_funded_hold"] == avoided - forfeited

    return {
        "model": "persistent two-regime Markov FIFO; multi-order sessions; frozen dev->eval split",
        "dev_sessions": config.dev_sessions,
        "eval_sessions": config.eval_sessions,
        "session_steps": config.session_steps,
        "order_horizon": config.order_horizon,
        "physical_depth_cap": config.physical_depth_cap,
        "regimes": eval_regimes,
        "frozen_esr_policy": {
            "bet": chosen_bet,
            "threshold": chosen_threshold,
            "cooldown_steps": chosen_cooldown,
            "quiet_session_R_bound": round(quiet_r_h, 4),
            "quiet_guard_satisfied": quiet_r_h < chosen_threshold,
            "dev_net_pnl": float(best_dev_pnl),
        },
        "frozen_lr_esr_policy": {
            "generic_alt_multipliers": [2, 4, 6],
            "shrinkage_weight": lr_weight,
            "threshold": lr_threshold,
            "cooldown_steps": lr_cooldown,
            "quiet_session_R_bound": round(lr_quiet_r_h, 4),
            "quiet_guard_satisfied": lr_quiet_r_h < lr_threshold,
            "dev_net_pnl": float(best_lr_dev_pnl),
        },
        "information_relaxation_upper_bound": bss_bound,
        "arms": {
            arm: {k: float(v) if isinstance(v, F) else v for k, v in row.items()}
            for arm, row in arms.items()
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output")
    args = parser.parse_args()
    result = run()
    text = json.dumps(result, indent=2)
    if args.output:
        out_path = Path(args.output)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text + "\n")
    print(text)
