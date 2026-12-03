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
    PhysicalQueueKernel, QueueCancelPolicy, UNINFORMED,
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


def _quiet_horizon_max(mu0_min: float, bet: float, horizon: int) -> float:
    """Exact R_H along a constant quiet path with e = 1 - bet * mu0_min, starting at R_0 = 0."""
    e = max(1.0 - bet * mu0_min, 0.0)
    if e == 0.0:
        return 0.0
    if abs(1.0 - e) < 1e-12:
        return float(horizon)
    return e * (1.0 - e ** horizon) / (1.0 - e)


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

    for orders in sessions:
        monitor = DualESRMonitor(threshold)
        cooldown_until = -1
        belief = 0.0  # session begins in NORMAL
        for start_step, _, _, events, terminal in orders:
            # Determine if this entire order window is skipped due to active post-alarm cooldown.
            in_cooldown = arm == "queue_and_detector" and start_step < cooldown_until
            cancelled = False
            if in_cooldown:
                cooldown_skips += 1
                cancelled = True
                # Continue updating observable belief during cooldown without posting.
                for _, q, l, outcome in events:
                    belief = pomdp.update_belief(belief, q, l, outcome)
            else:
                if arm == "queue_and_detector" and monitor.alarmed and start_step >= cooldown_until:
                    # Cooldown expired: resume posting with a fresh persistent detection epoch.
                    monitor = DualESRMonitor(threshold)
                for ot, q, l, outcome in events:
                    if not cancelled:
                        if arm in ("queue_policy", "queue_and_detector") and policy.should_cancel(0, q, l, ot):
                            cancelled = True
                            cancellations += 1
                        elif arm == "queue_and_detector" and monitor.alarmed:
                            cancelled = True
                            cancellations += 1
                        elif arm == "belief_pomdp" and pomdp.should_cancel(ot, q, l, belief):
                            cancelled = True
                            cancellations += 1
                    # Always score market observations on the observable book clock.
                    belief = pomdp.update_belief(belief, q, l, outcome)
                    if arm == "queue_and_detector" and not monitor.alarmed:
                        if monitor.observe_depletion(l, _next_depth(l, outcome), mu0[(q, l)], bet):
                            # Trigger cooldown immediately upon alarm, even if this tick was terminal.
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
    pomdp = _BeliefPOMDP(config, norm_f, tox_f)

    # Generate separate development and held-out evaluation sessions.
    dev_sessions, _ = _generate_sessions(config, normal, toxic, config.dev_sessions, config.dev_seed)
    eval_sessions, eval_regimes = _generate_sessions(config, normal, toxic, config.eval_sessions, config.eval_seed)

    mu0_min = min(mu0.values())
    mu0_max = max(mu0.values())
    max_valid_bet = 1.0 / mu0_max

    # Select (bet, threshold, cooldown) strictly on dev sessions subject to quiet-horizon safety R_H < A.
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

    # Evaluate frozen policies on held-out test sessions.
    arms: dict[str, dict[str, object]] = {}
    for arm in ("funded_hold", "queue_policy", "queue_and_detector", "belief_pomdp"):
        arms[arm] = _evaluate_arm(
            arm, eval_sessions, config, policy, pomdp, mu0,
            bet=chosen_bet, threshold=chosen_threshold, cooldown=chosen_cooldown,
        )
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
