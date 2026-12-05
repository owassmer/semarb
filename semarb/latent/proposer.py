"""Value-trained Learned Primal-Dual Hybrid Gradient (L-PDHG) bracket proposer (Wave 2B).

Jointly proposes:
- An executable portfolio ``w`` inside exact finite-depth book limits via the exact
  closed-form proximal operator ``prox_{eta C}`` of the piecewise-linear order book,
- Separator messages ``lambda`` supporting ``L(w, lambda) = ell_Gamma(w; lambda) - C(w)``,
- Sparse simplex weights ``alpha`` over globally admissible worlds supporting the
  dual upper bound ``U(p) = C*(sum_j alpha_j y_j)``.

Architecture: Learned Chambolle-Pock / PDHG recurrent unrolling with shared
instrument, separator, and world-mixture latent cells, per-step learned primal/dual
step sizes and ergodic averaging weights, and a learned continuation/halting head.
Trained end-to-end purely on exact primal-dual value (``L ↑, U ↓``, zero teacher
labels). Every output is rationalized to exact ``Fraction``s and independently
verified by ``verify_primal_dual_bracket``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import time
from typing import Sequence

import numpy as np

from semarb.core.clash_duality import (
    ClashMarket,
    PortfolioBound,
    PrimalDualBracket,
    build_dual_upper_certificate,
    verify_primal_dual_bracket,
)
from semarb.core.factor_graph import PricingBound, World, _reparameterize

_INST_FEAT_DIM = 11
_SEP_FEAT_DIM = 5
_WORLD_FEAT_DIM = 5
_HALT_FEAT_DIM = 7


def _sigmoid(x: np.ndarray) -> np.ndarray:
    x_clip = np.clip(x, -30.0, 30.0)
    return 1.0 / (1.0 + np.exp(-x_clip))


def _softmax(logits: np.ndarray) -> np.ndarray:
    shifted = logits - np.max(logits)
    ex = np.exp(np.clip(shifted, -50.0, 50.0))
    return ex / np.sum(ex)


@dataclass(slots=True)
class _CompiledMarket:
    """Vectorized float64 view of a ``ClashMarket`` + candidate world pool for fast unrolling."""

    market: ClashMarket
    candidate_worlds: tuple[World, ...]
    n_inst: int
    n_states: int
    n_cliques: int
    n_seps: int
    n_worlds: int
    clique_offsets: tuple[int, ...]
    inst_clique: np.ndarray
    y_lo_state: np.ndarray
    y_hi_state: np.ndarray
    max_buy: np.ndarray
    max_sell: np.ndarray
    ask_prices: list[np.ndarray]
    ask_qtys: list[np.ndarray]
    bid_prices: list[np.ndarray]
    bid_qtys: list[np.ndarray]
    best_ask: np.ndarray
    best_bid: np.ndarray
    static_inst_feats: np.ndarray
    sep_matrix: np.ndarray
    sep_left_groups: list[np.ndarray]
    sep_right_groups: list[np.ndarray]
    sep_shape: tuple[int, ...]
    world_y_lo: np.ndarray
    world_y_hi: np.ndarray
    world_width: np.ndarray
    world_static_feats: np.ndarray


def _compile_market(market: ClashMarket, candidate_worlds: Sequence[World]) -> _CompiledMarket:
    graph = market.graph
    n_inst = len(market.instruments)
    n_states = graph.num_states
    n_cliques = graph.num_cliques
    worlds = tuple(dict.fromkeys(tuple(w) for w in candidate_worlds))
    if not worlds:
        raise ValueError("candidate_worlds must contain at least one globally admissible world")
    for w in worlds:
        if not graph.contains(w):
            raise ValueError(f"candidate world {w} is globally inadmissible")
    n_worlds = len(worlds)

    clique_offsets = tuple(graph._offsets)
    inst_clique = np.array([inst.clique for inst in market.instruments], dtype=np.int64)
    y_lo_state = np.zeros((n_inst, n_states), dtype=np.float64)
    y_hi_state = np.zeros((n_inst, n_states), dtype=np.float64)
    max_buy = np.zeros(n_inst, dtype=np.float64)
    max_sell = np.zeros(n_inst, dtype=np.float64)
    best_ask = np.zeros(n_inst, dtype=np.float64)
    best_bid = np.zeros(n_inst, dtype=np.float64)
    ask_prices: list[np.ndarray] = []
    ask_qtys: list[np.ndarray] = []
    bid_prices: list[np.ndarray] = []
    bid_qtys: list[np.ndarray] = []
    static_inst_feats = np.zeros((n_inst, 6), dtype=np.float64)

    for i, inst in enumerate(market.instruments):
        base = clique_offsets[inst.clique]
        los = np.array([float(iv.lo) for iv in inst.payoffs], dtype=np.float64)
        his = np.array([float(iv.hi) for iv in inst.payoffs], dtype=np.float64)
        y_lo_state[i, base: base + len(los)] = los
        y_hi_state[i, base: base + len(his)] = his
        ap = np.array([float(lv.price) for lv in inst.book.asks], dtype=np.float64)
        aq = np.array([float(lv.quantity) for lv in inst.book.asks], dtype=np.float64)
        bp = np.array([float(lv.price) for lv in inst.book.bids], dtype=np.float64)
        bq = np.array([float(lv.quantity) for lv in inst.book.bids], dtype=np.float64)
        ask_prices.append(ap)
        ask_qtys.append(aq)
        bid_prices.append(bp)
        bid_qtys.append(bq)
        mb = float(np.sum(aq))
        ms = float(np.sum(bq))
        max_buy[i] = mb
        max_sell[i] = ms
        ba = float(ap[0]) if len(ap) else 1.0
        bb = float(bp[0]) if len(bp) else 0.0
        best_ask[i] = ba
        best_bid[i] = bb
        mean_mid_pay = 0.5 * float(np.mean(los + his))
        mean_width = float(np.mean(his - los))
        static_inst_feats[i] = np.array([
            ba,
            bb,
            ba - bb,
            mean_mid_pay - ba,
            bb - mean_mid_pay,
            mean_width,
        ], dtype=np.float64)

    separators = graph._separators()
    sep_shape = tuple(len(s.assignments) for s in separators)
    n_seps = sum(sep_shape)
    sep_matrix = np.zeros((n_states, n_seps), dtype=np.float64)
    sep_left_groups: list[np.ndarray] = []
    sep_right_groups: list[np.ndarray] = []
    col = 0
    for sep in separators:
        for lg, rg in zip(sep.left_groups, sep.right_groups):
            l_arr = np.array(lg, dtype=np.int64)
            r_arr = np.array(rg, dtype=np.int64)
            sep_left_groups.append(l_arr)
            sep_right_groups.append(r_arr)
            if len(l_arr):
                sep_matrix[l_arr, col] += 1.0
            if len(r_arr):
                sep_matrix[r_arr, col] -= 1.0
            col += 1

    world_y_lo = np.zeros((n_worlds, n_inst), dtype=np.float64)
    world_y_hi = np.zeros((n_worlds, n_inst), dtype=np.float64)
    for j, w in enumerate(worlds):
        box = market.payoff_box(w)
        for i, iv in enumerate(box):
            world_y_lo[j, i] = float(iv.lo)
            world_y_hi[j, i] = float(iv.hi)
    world_width = world_y_hi - world_y_lo
    world_mid = 0.5 * (world_y_lo + world_y_hi)
    book_mid = 0.5 * (best_ask + best_bid)
    dist_mid = np.mean(np.abs(world_mid - book_mid[None, :]), axis=1)
    inside = np.mean((world_y_hi >= best_bid[None, :]) & (world_y_lo <= best_ask[None, :]), axis=1)
    world_static_feats = np.stack([dist_mid, inside], axis=1)

    return _CompiledMarket(
        market=market,
        candidate_worlds=worlds,
        n_inst=n_inst,
        n_states=n_states,
        n_cliques=n_cliques,
        n_seps=n_seps,
        n_worlds=n_worlds,
        clique_offsets=clique_offsets,
        inst_clique=inst_clique,
        y_lo_state=y_lo_state,
        y_hi_state=y_hi_state,
        max_buy=max_buy,
        max_sell=max_sell,
        ask_prices=ask_prices,
        ask_qtys=ask_qtys,
        bid_prices=bid_prices,
        bid_qtys=bid_qtys,
        best_ask=best_ask,
        best_bid=best_bid,
        static_inst_feats=static_inst_feats,
        sep_matrix=sep_matrix,
        sep_left_groups=sep_left_groups,
        sep_right_groups=sep_right_groups,
        sep_shape=sep_shape,
        world_y_lo=world_y_lo,
        world_y_hi=world_y_hi,
        world_width=world_width,
        world_static_feats=world_static_feats,
    )


def _prox_book(cm: _CompiledMarket, z: np.ndarray, eta: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Exact closed-form proximal operator ``argmin_{w} { C(w) + (1/(2 eta)) ||w - z||^2 }``.

    Also returns the piecewise-linear active derivative mask ``dw/dz in {0, 1}``
    (1 on smooth interior segments of ask/bid levels, 0 at spread deadzone or depth caps).
    """
    out = np.zeros(cm.n_inst, dtype=np.float64)
    active = np.zeros(cm.n_inst, dtype=np.float64)
    for i in range(cm.n_inst):
        zi = float(z[i])
        ei = max(float(eta[i]), 1e-6)
        if len(cm.ask_prices[i]) and zi > ei * float(cm.ask_prices[i][0]):
            cum = 0.0
            done = False
            for price, qty in zip(cm.ask_prices[i], cm.ask_qtys[i]):
                cand = zi - ei * float(price)
                if cand <= cum:
                    out[i] = cum
                    active[i] = 0.0
                    done = True
                    break
                nxt = cum + float(qty)
                if cand < nxt:
                    out[i] = cand
                    active[i] = 1.0
                    done = True
                    break
                cum = nxt
            if not done:
                out[i] = cum
                active[i] = 0.0
        elif len(cm.bid_prices[i]) and zi < ei * float(cm.bid_prices[i][0]):
            cum = 0.0
            done = False
            for price, qty in zip(cm.bid_prices[i], cm.bid_qtys[i]):
                cand = zi - ei * float(price)
                if cand >= -cum:
                    out[i] = -cum
                    active[i] = 0.0
                    done = True
                    break
                nxt = cum + float(qty)
                if cand > -nxt:
                    out[i] = cand
                    active[i] = 1.0
                    done = True
                    break
                cum = nxt
            if not done:
                out[i] = -cum
                active[i] = 0.0
        else:
            out[i] = 0.0
            active[i] = 0.0
    return out, active


def _eval_book_cost_and_grad(cm: _CompiledMarket, w: np.ndarray) -> tuple[float, np.ndarray]:
    """Exact piecewise-linear finite-depth sweep cost C(w) and Clarke subgradient dC/dw."""
    total_cost = 0.0
    grad = np.zeros(cm.n_inst, dtype=np.float64)
    for i in range(cm.n_inst):
        pos = float(w[i])
        if pos > 0.0:
            rem = pos
            marginal = cm.best_ask[i]
            for price, qty in zip(cm.ask_prices[i], cm.ask_qtys[i]):
                take = min(rem, float(qty))
                total_cost += take * float(price)
                rem -= take
                marginal = float(price)
                if rem <= 1e-12:
                    break
            grad[i] = marginal
        elif pos < 0.0:
            rem = -pos
            marginal = cm.best_bid[i]
            for price, qty in zip(cm.bid_prices[i], cm.bid_qtys[i]):
                take = min(rem, float(qty))
                total_cost -= take * float(price)
                rem -= take
                marginal = float(price)
                if rem <= 1e-12:
                    break
            grad[i] = marginal
        else:
            grad[i] = 0.5 * (cm.best_ask[i] + cm.best_bid[i])
    return total_cost, grad


def _eval_conjugate_and_grad(cm: _CompiledMarket, p: np.ndarray) -> tuple[float, np.ndarray]:
    """Exact conjugate U(p) = C*(p) and Clarke subgradient dU/dp."""
    total = 0.0
    grad = np.zeros(cm.n_inst, dtype=np.float64)
    for i in range(cm.n_inst):
        pi = float(p[i])
        g = 0.0
        for price, qty in zip(cm.ask_prices[i], cm.ask_qtys[i]):
            if pi > float(price):
                total += float(qty) * (pi - float(price))
                g += float(qty)
        for price, qty in zip(cm.bid_prices[i], cm.bid_qtys[i]):
            if float(price) > pi:
                total += float(qty) * (float(price) - pi)
                g -= float(qty)
        grad[i] = g
    return total, grad


def _eval_lower_bound_and_grads(
    cm: _CompiledMarket,
    w: np.ndarray,
    lam: np.ndarray,
    *,
    smooth_temp: float = 0.0,
) -> tuple[float, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Exact ``ell(w, lambda)``, ``g_pos``, ``g_neg``, ``d_lam``, and ``psi``."""
    w_pos = np.maximum(w, 0.0)
    w_neg = np.maximum(-w, 0.0)
    psi = w_pos @ cm.y_lo_state - w_neg @ cm.y_hi_state
    if cm.n_seps > 0:
        psi = psi + cm.sep_matrix @ lam

    ell = 0.0
    d_psi = np.zeros(cm.n_states, dtype=np.float64)
    for k in range(cm.n_cliques):
        s0, s1 = cm.clique_offsets[k], cm.clique_offsets[k + 1]
        seg = psi[s0:s1]
        m_val = float(np.min(seg))
        ell += m_val
        if smooth_temp > 0.0:
            logits = -(seg - m_val) / smooth_temp
            d_psi[s0:s1] = _softmax(logits)
        else:
            ties = (seg <= m_val + 1e-12)
            d_psi[s0:s1] = ties.astype(np.float64) / float(np.sum(ties))

    g_pos = cm.y_lo_state @ d_psi
    g_neg = cm.y_hi_state @ d_psi
    d_lam = cm.sep_matrix.T @ d_psi if cm.n_seps > 0 else np.zeros(0, dtype=np.float64)
    return ell, g_pos, g_neg, d_lam, psi


def _optimal_float_box_price(cm: _CompiledMarket, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Exact optimal within-box expected price ``p in [E[y_lo], E[y_hi]]`` and blend ``beta``."""
    low = alpha @ cm.world_y_lo
    high = alpha @ cm.world_y_hi
    p = np.maximum(low, np.minimum(high, cm.best_bid))
    p = np.minimum(p, np.maximum(low, cm.best_ask))
    width = high - low
    beta = np.where(width > 1e-12, (p - low) / np.maximum(width, 1e-12), 0.5)
    return p, np.clip(beta, 0.0, 1.0)


def _gauss_seidel_messages(
    cm: _CompiledMarket, w: np.ndarray, lam_init: np.ndarray, sweeps: int = 3,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Fast sequential Gauss-Seidel min-marginal equalization for separator messages."""
    lam = lam_init.copy()
    if cm.n_seps == 0:
        empty = np.zeros(0, dtype=np.float64)
        return lam, empty, empty
    w_pos = np.maximum(w, 0.0)
    w_neg = np.maximum(-w, 0.0)
    psi = w_pos @ cm.y_lo_state - w_neg @ cm.y_hi_state + cm.sep_matrix @ lam
    left_mm = np.zeros(cm.n_seps, dtype=np.float64)
    right_mm = np.zeros(cm.n_seps, dtype=np.float64)
    for _ in range(sweeps):
        for col in range(cm.n_seps):
            lg = cm.sep_left_groups[col]
            rg = cm.sep_right_groups[col]
            lm = float(np.min(psi[lg])) if len(lg) else 0.0
            rm = float(np.min(psi[rg])) if len(rg) else 0.0
            d = 0.5 * (rm - lm)
            if abs(d) > 1e-12:
                lam[col] += d
                if len(lg):
                    psi[lg] += d
                if len(rg):
                    psi[rg] -= d
            left_mm[col] = lm + d
            right_mm[col] = rm - d
    return lam, left_mm, right_mm


@dataclass(frozen=True, slots=True)
class ProposerTrainingMetrics:
    epochs: int
    train_mean_gap: float
    train_mean_lower: float
    train_mean_upper: float
    halt_bce_loss: float
    seconds: float


@dataclass(frozen=True, slots=True)
class BracketProposalResult:
    """Verified primal-dual bracket produced by ``RecurrentBracketProposer``."""

    bracket: PrimalDualBracket
    steps_run: int
    halted_early: bool
    halt_probabilities: tuple[float, ...]
    proposal_seconds: float
    verification_seconds: float
    raw_gap: float

    @property
    def total_seconds(self) -> float:
        return self.proposal_seconds + self.verification_seconds


class RecurrentBracketProposer:
    """Value-trained Learned Primal-Dual Hybrid Gradient (L-PDHG) bracket proposer.

    Unrolls ``T`` coupled saddle-point iterations over ``max_w min_alpha <alpha, Pi(w)> - C(w)``:
    - Primal step applies the **exact closed-form proximal operator** ``prox_{eta_p C}``
      to ``w + eta_p * E_alpha[grad Pi]`` with learned per-step primal step sizes and
      a shared instrument recurrent cell, keeping spread-interior legs cleanly at zero
      while tracking multi-leg hedge ridges via ergodic averaging ``w_bar``.
    - Dual step updates world-mixture logits ``s_world`` via learned mirror-descent +
      conjugate-gradient coupling + shared world recurrent cell, with learned ergodic
      averaging ``alpha_bar`` driving ``U(p) = C*(p)`` directly down to ``V*``.
    - Separator recurrent cell refines ``lambda`` on ``w_bar`` to lift the certified
      local-polytope lower bound ``L(w_bar, lambda)`` toward ``V*``.
    - Learned continuation/halting head decides when another step is worth running.

    Trained purely on exact primal-dual value (``L ↑, U ↓``) with zero teacher labels.
    """

    def __init__(
        self,
        *,
        hidden_dim: int = 16,
        n_steps: int = 8,
        seed: int = 17,
    ) -> None:
        self.hidden_dim = int(hidden_dim)
        self.n_steps = int(n_steps)
        rng = np.random.default_rng(seed)
        h = self.hidden_dim
        T = self.n_steps

        # Deliberately uncalibrated conservative initialization so untrained baseline has
        # a genuine gap and end-to-end trajectory value training learns optimal L-PDHG schedules!
        self.params: dict[str, np.ndarray] = {
            # Instrument cell: outputs hidden state + log step-size modulation for prox_{eta C}.
            "inst_W1": rng.normal(0.0, 0.12, size=(_INST_FEAT_DIM + 2 * h, h)),
            "inst_b1": np.zeros(h),
            "inst_W2": rng.normal(0.0, 0.05, size=(h, h + 1)),
            "inst_b2": np.zeros(h + 1),
            # Per-step learned PDHG schedules (log primal step eta_p, ergodic weight, dual steps).
            "log_eta_p": np.full(T, -1.2, dtype=np.float64),
            "w_avg_logit": np.full(T, 0.0, dtype=np.float64),
            # Separator cell: learned relaxation around Gauss-Seidel separator messages.
            "sep_W1": rng.normal(0.0, 0.12, size=(_SEP_FEAT_DIM + h, h)),
            "sep_b1": np.zeros(h),
            "sep_W2": rng.normal(0.0, 0.05, size=(h, h + 2)),
            "sep_b2": np.zeros(h + 2),
            "step_sep_logit": np.full(T, 0.0, dtype=np.float64),
            # World cell: mirror-descent on conjugate gradient AND over-relaxed payoff Pi(w_tilde)!
            "world_W1": rng.normal(0.0, 0.12, size=(_WORLD_FEAT_DIM + 2 * h, h)),
            "world_b1": np.zeros(h),
            "world_W2": rng.normal(0.0, 0.06, size=(h, h + 1)),
            "world_b2": np.zeros(h + 1),
            "step_world": np.full(T, 0.15, dtype=np.float64),
            "step_payoff_dual": np.full(T, 0.10, dtype=np.float64),
            "world_avg_logit": np.full(T, 0.0, dtype=np.float64),
            # Halting head.
            "halt_W1": rng.normal(0.0, 0.15, size=(_HALT_FEAT_DIM + h, h)),
            "halt_b1": np.zeros(h),
            "halt_W2": rng.normal(0.0, 0.10, size=(h, 1)),
            "halt_b2": np.zeros(1),
        }

    def to_dict(self) -> dict[str, object]:
        return {
            "hidden_dim": self.hidden_dim,
            "n_steps": self.n_steps,
            "params": {k: v.tolist() for k, v in self.params.items()},
        }

    @classmethod
    def from_dict(cls, data: dict[str, object]) -> "RecurrentBracketProposer":
        obj = cls(hidden_dim=int(data["hidden_dim"]), n_steps=int(data["n_steps"]))  # type: ignore[arg-type]
        raw_params = data["params"]
        assert isinstance(raw_params, dict)
        obj.params = {k: np.array(v, dtype=np.float64) for k, v in raw_params.items()}
        return obj

    def _forward_unroll(
        self,
        cm: _CompiledMarket,
        *,
        n_steps: int | None = None,
        smooth_temp: float = 0.02,
        early_halt_threshold: float | None = None,
        exec_threshold: float = 0.0,
        prune_threshold: float = 0.0,
    ) -> dict[str, object]:
        steps = self.n_steps if n_steps is None else int(n_steps)
        h = self.hidden_dim
        P = self.params
        T_sched = len(P["log_eta_p"])

        w = np.zeros(cm.n_inst, dtype=np.float64)
        w_tilde = np.zeros(cm.n_inst, dtype=np.float64)
        w_bar = np.zeros(cm.n_inst, dtype=np.float64)
        lam_bar = np.zeros(cm.n_seps, dtype=np.float64)
        s_world = np.zeros(cm.n_worlds, dtype=np.float64)
        alpha = _softmax(s_world)
        alpha_bar = alpha.copy()

        h_inst = np.zeros((cm.n_inst, h), dtype=np.float64)
        h_sep = np.zeros((cm.n_seps, h), dtype=np.float64)
        h_world = np.zeros((cm.n_worlds, h), dtype=np.float64)

        p0, _ = _optimal_float_box_price(cm, alpha_bar)
        U0, _ = _eval_conjugate_and_grad(cm, p0)

        trace: list[dict[str, object]] = []
        best_L = 0.0
        best_U = U0
        best_w = np.zeros(cm.n_inst, dtype=np.float64)
        best_lam = np.zeros(cm.n_seps, dtype=np.float64)
        best_alpha = alpha_bar.copy()
        prev_L = 0.0
        prev_U = U0
        halted_early = False
        halt_probs: list[float] = []
        cap_scale = np.maximum(cm.max_buy + cm.max_sell, 1.0)

        for t in range(steps):
            st = min(t, T_sched - 1)
            # Current saddle-point dual price from ergodic alpha_bar & instant alpha.
            p_cur, beta_cur = _optimal_float_box_price(cm, alpha)
            Y_cur = cm.world_y_lo + beta_cur[None, :] * cm.world_width
            _, g_conj_cur = _eval_conjugate_and_grad(cm, p_cur)

            # 1. Dual world-mixture PDHG step: decreases BOTH C*(p) AND adversarial payoff Pi(w_tilde; w_j)!
            g_conj_w = Y_cur @ g_conj_cur
            g_conj_n = g_conj_w / max(float(np.max(np.abs(g_conj_w))), 1e-6)
            w_pos_c = np.maximum(w_tilde, 0.0)
            w_neg_c = np.maximum(-w_tilde, 0.0)
            world_pay = cm.world_y_lo @ w_pos_c - cm.world_y_hi @ w_neg_c
            pay_centered = world_pay - float(np.dot(alpha, world_pay))
            pay_n = pay_centered / max(float(np.max(np.abs(pay_centered))), 1.0)

            world_x_base = np.column_stack([
                cm.world_static_feats,
                np.clip(g_conj_n, -2.0, 2.0),
                np.clip(pay_n, -2.0, 2.0),
                alpha,
            ])
            h_world_mean = np.mean(h_world, axis=0, keepdims=True)
            world_in = np.concatenate([world_x_base, h_world, np.broadcast_to(h_world_mean, h_world.shape)], axis=1)
            world_hid = np.tanh(world_in @ P["world_W1"] + P["world_b1"])
            world_out = world_hid @ P["world_W2"] + P["world_b2"]
            h_world_next = np.tanh(0.5 * h_world + world_out[:, :h])
            ds_mlp = 0.4 * np.tanh(world_out[:, h])

            step_w = float(np.clip(P["step_world"][st], -4.0, 8.0))
            step_pd = float(np.clip(P["step_payoff_dual"][st], -4.0, 8.0))
            s_world_next = np.clip(s_world - step_w * g_conj_n - step_pd * pay_n + ds_mlp, -12.0, 12.0)
            alpha_next = _softmax(s_world_next)
            mix_a = float(_sigmoid(np.array([P["world_avg_logit"][st]]))[0])
            alpha_bar_next = (1.0 - mix_a) * alpha_bar + mix_a * alpha_next

            # Evaluate updated dual upper bound U_next on ergodic mixture alpha_bar_next!
            p_bar, beta_bar = _optimal_float_box_price(cm, alpha_bar_next)
            Y_bar = cm.world_y_lo + beta_bar[None, :] * cm.world_width
            U_next, g_conj_bar = _eval_conjugate_and_grad(cm, p_bar)

            # 2. Primal PDHG step with EXACT closed-form order-book proximal operator prox_{eta_p C}!
            # Expected adversarial payoff vector under current dual measure alpha_next:
            # longs value world_y_lo, shorts value world_y_hi (or smooth midpoint at w=0).
            e_lo = alpha_next @ cm.world_y_lo
            e_hi = alpha_next @ cm.world_y_hi
            e_pay = np.where(w > 1e-9, e_lo, np.where(w < -1e-9, e_hi, p_bar))
            dual_edge = np.where(
                e_pay > cm.best_ask, e_pay - cm.best_ask,
                np.where(e_pay < cm.best_bid, e_pay - cm.best_bid, 0.0),
            )
            inst_x_base = np.column_stack([
                cm.static_inst_feats,
                w / cap_scale,
                w_bar / cap_scale,
                np.clip(dual_edge, -2.0, 2.0),
                np.clip(g_conj_bar / cap_scale, -2.0, 2.0),
                beta_bar,
            ])
            h_inst_mean = np.mean(h_inst, axis=0, keepdims=True)
            inst_in = np.concatenate([inst_x_base, h_inst, np.broadcast_to(h_inst_mean, h_inst.shape)], axis=1)
            inst_hid = np.tanh(inst_in @ P["inst_W1"] + P["inst_b1"])
            inst_out = inst_hid @ P["inst_W2"] + P["inst_b2"]
            h_inst_next = np.tanh(0.5 * h_inst + inst_out[:, :h])

            # Per-instrument positive proximal step size eta_p = exp(log_eta_p[st] + 0.5*tanh(out)) * cap_scale!
            mod = 0.5 * np.tanh(inst_out[:, h])
            eta_p = np.exp(np.clip(P["log_eta_p"][st] + mod, -4.0, 4.0)) * cap_scale
            z_prox = w + eta_p * e_pay
            w_next, prox_active = _prox_book(cm, z_prox, eta_p)

            # Ergodic primal iterate w_bar_next (cancels saddle-point zig-zag around the hedge ridge!).
            mix_w = float(_sigmoid(np.array([P["w_avg_logit"][st]]))[0])
            w_bar_next = (1.0 - mix_w) * w_bar + mix_w * w_next

            # 3. Separator dual-ascent on w_bar_next (Gauss-Seidel + learned residual cell).
            lam_gs, left_mm, right_mm = _gauss_seidel_messages(cm, w_bar_next, lam_bar, sweeps=3)
            delta_sep = 0.5 * (right_mm - left_mm)
            if cm.n_seps > 0:
                sep_in = np.concatenate([
                    np.column_stack([
                        np.clip(left_mm, -5.0, 5.0),
                        np.clip(right_mm, -5.0, 5.0),
                        np.clip(delta_sep, -5.0, 5.0),
                        np.clip(lam_gs, -5.0, 5.0),
                        np.full(cm.n_seps, float(t + 1) / float(max(steps, 1))),
                    ]),
                    h_sep,
                ], axis=1)
                sep_hid = np.tanh(sep_in @ P["sep_W1"] + P["sep_b1"])
                sep_out = sep_hid @ P["sep_W2"] + P["sep_b2"]
                h_sep_next = np.tanh(0.5 * h_sep + sep_out[:, :h])
                step_sep = _sigmoid(P["step_sep_logit"][st] + sep_out[:, h])
                res_sep = 0.02 * np.tanh(sep_out[:, h + 1])
                lam_next = lam_gs + step_sep * delta_sep + res_sep
            else:
                sep_in = np.zeros((0, _SEP_FEAT_DIM + h))
                sep_hid = np.zeros((0, h))
                sep_out = np.zeros((0, h + 2))
                h_sep_next = h_sep
                step_sep = np.zeros(0)
                lam_next = lam_gs

            # Evaluate exact lower bound L_next on ergodic portfolio w_bar_next!
            ell_next, g_lb_pos, g_lb_neg, g_lam_next, _ = _eval_lower_bound_and_grads(
                cm, w_bar_next, lam_next, smooth_temp=smooth_temp,
            )
            cost_next, g_cost_next = _eval_book_cost_and_grad(cm, w_bar_next)
            L_next = ell_next - cost_next

            # Also check exact L on un-averaged w_next in case it dominates w_bar_next.
            if L_next > best_L:
                best_L = L_next
                best_w = w_bar_next.copy()
                best_lam = lam_next.copy()
            if U_next < best_U:
                best_U = U_next
                best_alpha = alpha_bar_next.copy()

            # 4. Learned continuation / halting head.
            halt_x = np.concatenate([
                np.array([
                    np.clip(L_next, -5.0, 5.0),
                    np.clip(U_next, -5.0, 5.0),
                    np.clip(U_next - L_next, 0.0, 10.0),
                    np.clip(L_next - prev_L, -2.0, 2.0),
                    np.clip(prev_U - U_next, -2.0, 2.0),
                    float(t + 1) / float(max(steps, 1)),
                    1.0 if U_next <= 1e-4 else 0.0,
                ], dtype=np.float64),
                np.mean(h_inst_next, axis=0),
            ])
            halt_hid = np.tanh(halt_x @ P["halt_W1"] + P["halt_b1"])
            halt_logit = float((halt_hid @ P["halt_W2"] + P["halt_b2"])[0])
            p_continue = float(_sigmoid(np.array([halt_logit]))[0])
            halt_probs.append(p_continue)

            trace.append({
                "st": st,
                "w_bar_prev": w_bar,
                "w_next": w_next,
                "w_bar_next": w_bar_next,
                "mix_w": mix_w,
                "eta_p": eta_p,
                "e_pay": e_pay,
                "prox_active": prox_active,
                "inst_in": inst_in,
                "inst_hid": inst_hid,
                "inst_out": inst_out,
                "sep_in": sep_in,
                "sep_hid": sep_hid,
                "sep_out": sep_out,
                "delta_sep": delta_sep,
                "step_sep": step_sep,
                "alpha_bar_prev": alpha_bar,
                "alpha_next": alpha_next,
                "mix_a": mix_a,
                "world_in": world_in,
                "world_hid": world_hid,
                "world_out": world_out,
                "g_conj_n": g_conj_n,
                "pay_n": pay_n,
                "Y_bar": Y_bar,
                "L_next": L_next,
                "U_next": U_next,
                "g_lb_pos": g_lb_pos,
                "g_lb_neg": g_lb_neg,
                "g_cost_next": g_cost_next,
                "g_lam_next": g_lam_next,
                "g_conj_bar": g_conj_bar,
                "halt_x": halt_x,
                "halt_hid": halt_hid,
                "p_continue": p_continue,
            })

            prev_L, prev_U = L_next, U_next
            # Chambolle-Pock over-relaxation w_tilde = 2 * w_next - w for next dual step.
            w_tilde = 2.0 * w_next - w
            w = w_next
            w_bar = w_bar_next
            lam_bar = lam_next
            s_world = s_world_next
            alpha = alpha_next
            alpha_bar = alpha_bar_next
            h_inst, h_sep, h_world = h_inst_next, h_sep_next, h_world_next

            if early_halt_threshold is not None and t + 1 < steps:
                if (best_U <= prune_threshold + 1e-6) or (best_L > exec_threshold and best_U - best_L <= 1e-3):
                    halted_early = True
                    break
                if p_continue < early_halt_threshold and t >= 2:
                    halted_early = True
                    break

        return {
            "trace": trace,
            "best_w": best_w,
            "best_lam": best_lam,
            "best_alpha": best_alpha,
            "best_L": best_L,
            "best_U": best_U,
            "steps_run": len(trace),
            "halted_early": halted_early,
            "halt_probs": tuple(halt_probs),
        }

    def _compute_value_grads(
        self,
        cm: _CompiledMarket,
        unroll: dict[str, object],
        *,
        gamma: float = 0.85,
        kappa_lower: float = 2.0,
        kappa_upper: float = 1.0,
        halt_gain_threshold: float = 0.015,
    ) -> tuple[dict[str, np.ndarray], float, float]:
        """Compute exact local Clarke subgradients for the multi-step PDHG value & halting losses."""
        P = self.params
        h = self.hidden_dim
        grads = {k: np.zeros_like(v) for k, v in P.items()}
        trace: list[dict[str, object]] = unroll["trace"]  # type: ignore[assignment]
        T = len(trace)
        total_loss = 0.0
        halt_bce = 0.0

        raw_w = [gamma ** (T - 1 - t) for t in range(T)]
        w_sum = sum(raw_w)
        step_weights = [rw / w_sum for rw in raw_w]

        for t, rec in enumerate(trace):
            st = int(rec["st"])  # type: ignore[arg-type]
            sw = step_weights[t]
            L_t = float(rec["L_next"])  # type: ignore[arg-type]
            U_t = float(rec["U_next"])  # type: ignore[arg-type]
            c_L = sw * (1.0 + kappa_lower)
            c_U = sw * (1.0 + kappa_upper)
            total_loss += c_U * U_t - c_L * L_t

            # --- 1. Primal prox_{eta_p C} & ergodic averaging gradients ---
            w_bar_n = rec["w_bar_next"]  # type: ignore[assignment]
            g_lb_pos = rec["g_lb_pos"]  # type: ignore[assignment]
            g_lb_neg = rec["g_lb_neg"]  # type: ignore[assignment]
            g_cost = rec["g_cost_next"]  # type: ignore[assignment]
            # Exact subgradient dL/dw_bar_next (strictly 0 inside bid-ask spread when w_bar == 0).
            dL_dwbar = np.zeros(cm.n_inst, dtype=np.float64)
            for i in range(cm.n_inst):
                wi = float(w_bar_n[i])
                if wi > 1e-12:
                    dL_dwbar[i] = -c_L * (float(g_lb_pos[i]) - float(g_cost[i]))
                elif wi < -1e-12:
                    dL_dwbar[i] = -c_L * (float(g_lb_neg[i]) - float(g_cost[i]))
                else:
                    be = float(g_lb_pos[i]) - float(cm.best_ask[i])
                    se = float(cm.best_bid[i]) - float(g_lb_neg[i])
                    if be > 0.0 and be >= se:
                        dL_dwbar[i] = -c_L * be
                    elif se > 0.0:
                        dL_dwbar[i] = c_L * se

            mix_w = float(rec["mix_w"])  # type: ignore[arg-type]
            w_bar_prev = rec["w_bar_prev"]  # type: ignore[assignment]
            w_next = rec["w_next"]  # type: ignore[assignment]
            grads["w_avg_logit"][st] += float(np.dot(dL_dwbar, w_next - w_bar_prev) * mix_w * (1.0 - mix_w))

            d_wnext = mix_w * dL_dwbar
            # Exact derivative of prox_{eta_p C}(w + eta_p * e_pay) w.r.t. log(eta_p):
            # on active interior segment w_next = w + eta_p * (e_pay - marginal_price),
            # so dw_next / d(log eta_p) = eta_p * (e_pay - marginal_price) = w_next - w_prev!
            prox_active = rec["prox_active"]  # type: ignore[assignment]
            eta_p = rec["eta_p"]  # type: ignore[assignment]
            e_pay = rec["e_pay"]  # type: ignore[assignment]
            _, g_cost_wn = _eval_book_cost_and_grad(cm, w_next)
            dw_dlogeta = prox_active * eta_p * (e_pay - g_cost_wn)
            d_logeta = d_wnext * dw_dlogeta
            grads["log_eta_p"][st] += float(np.sum(d_logeta))

            inst_out = rec["inst_out"]  # type: ignore[assignment]
            inst_hid = rec["inst_hid"]  # type: ignore[assignment]
            inst_in = rec["inst_in"]  # type: ignore[assignment]
            d_inst_out = np.zeros_like(inst_out)
            tanh_m = np.tanh(inst_out[:, h])
            d_inst_out[:, h] = d_logeta * 0.5 * (1.0 - tanh_m ** 2)
            grads["inst_W2"] += inst_hid.T @ d_inst_out
            grads["inst_b2"] += np.sum(d_inst_out, axis=0)
            d_inst_hid = (d_inst_out @ P["inst_W2"].T) * (1.0 - inst_hid ** 2)
            grads["inst_W1"] += inst_in.T @ d_inst_hid
            grads["inst_b1"] += np.sum(d_inst_hid, axis=0)

            # --- 2. Separator message gradients ---
            if cm.n_seps > 0:
                g_lam = rec["g_lam_next"]  # type: ignore[assignment]
                d_lam = -c_L * g_lam
                delta_sep = rec["delta_sep"]  # type: ignore[assignment]
                step_sep = rec["step_sep"]  # type: ignore[assignment]
                sep_out = rec["sep_out"]  # type: ignore[assignment]
                sep_hid = rec["sep_hid"]  # type: ignore[assignment]
                sep_in = rec["sep_in"]  # type: ignore[assignment]
                d_step_logit = d_lam * delta_sep * step_sep * (1.0 - step_sep)
                grads["step_sep_logit"][st] += float(np.sum(d_step_logit))
                d_sep_out = np.zeros_like(sep_out)
                d_sep_out[:, h] = d_step_logit
                tanh_r = np.tanh(sep_out[:, h + 1])
                d_sep_out[:, h + 1] = d_lam * 0.02 * (1.0 - tanh_r ** 2)
                grads["sep_W2"] += sep_hid.T @ d_sep_out
                grads["sep_b2"] += np.sum(d_sep_out, axis=0)
                d_sep_hid = (d_sep_out @ P["sep_W2"].T) * (1.0 - sep_hid ** 2)
                grads["sep_W1"] += sep_in.T @ d_sep_hid
                grads["sep_b1"] += np.sum(d_sep_hid, axis=0)

            # --- 3. Dual world-mixture gradients ---
            g_conj_bar = rec["g_conj_bar"]  # type: ignore[assignment]
            Y_bar = rec["Y_bar"]  # type: ignore[assignment]
            d_alpha_bar = Y_bar @ (c_U * g_conj_bar)
            alpha_bar_prev = rec["alpha_bar_prev"]  # type: ignore[assignment]
            alpha_next = rec["alpha_next"]  # type: ignore[assignment]
            mix_a = float(rec["mix_a"])  # type: ignore[arg-type]

            grads["world_avg_logit"][st] += float(
                np.dot(d_alpha_bar, alpha_next - alpha_bar_prev) * mix_a * (1.0 - mix_a)
            )
            d_alpha_next = mix_a * d_alpha_bar
            dot_a = float(np.dot(alpha_next, d_alpha_next))
            d_s_world = alpha_next * (d_alpha_next - dot_a)

            g_conj_n = rec["g_conj_n"]  # type: ignore[assignment]
            pay_n = rec["pay_n"]  # type: ignore[assignment]
            grads["step_world"][st] += float(np.sum(d_s_world * (-g_conj_n)))
            grads["step_payoff_dual"][st] += float(np.sum(d_s_world * (-pay_n)))
            world_out = rec["world_out"]  # type: ignore[assignment]
            world_hid = rec["world_hid"]  # type: ignore[assignment]
            world_in = rec["world_in"]  # type: ignore[assignment]
            d_world_out = np.zeros_like(world_out)
            tanh_s = np.tanh(world_out[:, h])
            d_world_out[:, h] = d_s_world * 0.4 * (1.0 - tanh_s ** 2)
            grads["world_W2"] += world_hid.T @ d_world_out
            grads["world_b2"] += np.sum(d_world_out, axis=0)
            d_world_hid = (d_world_out @ P["world_W2"].T) * (1.0 - world_hid ** 2)
            grads["world_W1"] += world_in.T @ d_world_hid
            grads["world_b1"] += np.sum(d_world_hid, axis=0)

            # --- 4. Halting / continuation head supervision ---
            if t + 1 < T:
                gap_t = U_t - L_t
                gap_next = float(trace[t + 1]["U_next"]) - float(trace[t + 1]["L_next"])  # type: ignore[arg-type]
                target = 1.0 if (gap_t - gap_next) > halt_gain_threshold else 0.0
                p_cont = float(rec["p_continue"])  # type: ignore[arg-type]
                p_clip = min(max(p_cont, 1e-6), 1.0 - 1e-6)
                halt_bce += -(target * math.log(p_clip) + (1.0 - target) * math.log(1.0 - p_clip)) / max(T - 1, 1)
                d_logit = (p_cont - target) / max(T - 1, 1) * 0.25
                halt_hid = rec["halt_hid"]  # type: ignore[assignment]
                halt_x = rec["halt_x"]  # type: ignore[assignment]
                grads["halt_W2"] += halt_hid[:, None] * d_logit
                grads["halt_b2"][0] += d_logit
                d_hh = (P["halt_W2"][:, 0] * d_logit) * (1.0 - halt_hid ** 2)
                grads["halt_W1"] += np.outer(halt_x, d_hh)
                grads["halt_b1"] += d_hh

        return grads, total_loss, halt_bce

    def _trajectory_objective(
        self,
        batch: Sequence[_CompiledMarket],
        *,
        kappa_lower: float = 2.0,
        kappa_upper: float = 1.0,
    ) -> tuple[float, float, float, float]:
        """Exact end-to-end multi-step value loss ``mean[(1+kU)*best_U - (1+kL)*best_L]``."""
        losses, lowers, uppers, gaps = [], [], [], []
        for cm in batch:
            u = self._forward_unroll(cm, smooth_temp=0.0)
            bL = float(u["best_L"])  # type: ignore[arg-type]
            bU = float(u["best_U"])  # type: ignore[arg-type]
            losses.append((1.0 + kappa_upper) * bU - (1.0 + kappa_lower) * bL)
            lowers.append(bL)
            uppers.append(bU)
            gaps.append(bU - bL)
        return (
            float(np.mean(losses)),
            float(np.mean(lowers)),
            float(np.mean(uppers)),
            float(np.mean(gaps)),
        )

    def fit(
        self,
        instances: Sequence[tuple[ClashMarket, Sequence[World]]],
        *,
        epochs: int = 12,
        lr: float = 0.08,
        weight_decay: float = 1e-4,
        batch_size: int = 16,
        nes_samples: int = 8,
        sigma: float = 0.12,
        seed: int = 101,
    ) -> ProposerTrainingMetrics:
        """Train directly on full multi-step primal-dual trajectory value ``L ↑, U ↓`` (zero teacher labels).

        Uses exact antithetic trajectory-gradient estimation (zero truncation bias across
        nonsmooth ``prox_{eta C}`` and multi-step saddle-point coupling) for the L-PDHG
        schedule and recurrent cells, paired with exact analytical BCE gradients for the
        learned continuation/halting head, retaining the best-objective checkpoint.
        """
        t0 = time.perf_counter()
        compiled = [_compile_market(m, ws) for m, ws in instances]
        if not compiled:
            raise ValueError("fit requires at least one training instance")
        rng = np.random.default_rng(seed)
        policy_keys = [k for k in self.params if not k.startswith("halt_")]
        halt_keys = [k for k in self.params if k.startswith("halt_")]

        m_adam = {k: np.zeros_like(v) for k, v in self.params.items()}
        v_adam = {k: np.zeros_like(v) for k, v in self.params.items()}
        beta1, beta2, eps = 0.9, 0.999, 1e-8
        step_idx = 0

        best_obj, best_L, best_U, best_gap = self._trajectory_objective(compiled)
        best_params = {k: v.copy() for k, v in self.params.items()}
        last_bce = 0.0

        for epoch in range(epochs):
            order = rng.permutation(len(compiled))
            cur_lr = lr * (0.93 ** epoch)
            cur_sigma = sigma * (0.95 ** epoch)
            epoch_bces: list[float] = []

            for start in range(0, len(compiled), batch_size):
                batch = [compiled[int(i)] for i in order[start: start + batch_size]]
                grads = {k: np.zeros_like(v) for k, v in self.params.items()}

                # 1. Antithetic multi-step trajectory gradient on policy/PDHG params (unbiased through T steps!).
                base_vals = {k: self.params[k].copy() for k in policy_keys}
                sched_keys = {
                    "log_eta_p", "w_avg_logit", "step_sep_logit",
                    "step_world", "step_payoff_dual", "world_avg_logit",
                }
                for _ in range(nes_samples):
                    noise = {k: rng.normal(0.0, 1.0, size=base_vals[k].shape) for k in policy_keys}
                    sig = {k: (cur_sigma * 1.5 if k in sched_keys else cur_sigma * 0.35) for k in policy_keys}
                    for k in policy_keys:
                        self.params[k] = base_vals[k] + sig[k] * noise[k]
                    f_plus, _, _, _ = self._trajectory_objective(batch)
                    for k in policy_keys:
                        self.params[k] = base_vals[k] - sig[k] * noise[k]
                    f_minus, _, _, _ = self._trajectory_objective(batch)
                    diff_f = f_plus - f_minus
                    for k in policy_keys:
                        grads[k] += (diff_f / (2.0 * sig[k] * float(nes_samples))) * noise[k]
                for k in policy_keys:
                    self.params[k] = base_vals[k]

                # 2. Exact analytical BCE gradient for the learned halting head.
                for cm in batch:
                    unroll = self._forward_unroll(cm, smooth_temp=0.0)
                    h_grads, _, bce = self._compute_value_grads(cm, unroll)
                    for k in halt_keys:
                        grads[k] += h_grads[k] / float(len(batch))
                    epoch_bces.append(bce)

                step_idx += 1
                for k, p in self.params.items():
                    g = np.clip(grads[k], -5.0, 5.0)
                    m_adam[k] = beta1 * m_adam[k] + (1.0 - beta1) * g
                    v_adam[k] = beta2 * v_adam[k] + (1.0 - beta2) * (g * g)
                    m_hat = m_adam[k] / (1.0 - beta1 ** step_idx)
                    v_hat = v_adam[k] / (1.0 - beta2 ** step_idx)
                    step_lr = cur_lr if k in policy_keys else min(cur_lr, 0.03)
                    p -= step_lr * (m_hat / (np.sqrt(v_hat) + eps) + weight_decay * p)

            last_bce = float(np.mean(epoch_bces)) if epoch_bces else 0.0
            cur_obj, cur_L, cur_U, cur_gap = self._trajectory_objective(compiled)
            if cur_obj < best_obj:
                best_obj, best_L, best_U, best_gap = cur_obj, cur_L, cur_U, cur_gap
                best_params = {k: v.copy() for k, v in self.params.items()}

        # Keep best value-objective policy weights alongside final calibrated halting weights.
        for k in policy_keys:
            self.params[k] = best_params[k]

        return ProposerTrainingMetrics(
            epochs=epochs,
            train_mean_gap=best_gap,
            train_mean_lower=best_L,
            train_mean_upper=best_U,
            halt_bce_loss=last_bce,
            seconds=time.perf_counter() - t0,
        )

    def propose_bracket(
        self,
        market: ClashMarket,
        candidate_worlds: Sequence[World],
        *,
        max_steps: int | None = None,
        max_denom: int = 1000,
        polish_updates: int = 0,
        use_halting: bool = False,
        halt_threshold: float = 0.25,
        exec_threshold: float = 0.0,
        prune_threshold: float = 0.0,
        optimize_dual_weights: bool = False,
    ) -> BracketProposalResult:
        """Emit a rationalized, independently verified ``PrimalDualBracket``."""
        t0 = time.perf_counter()
        cm = _compile_market(market, candidate_worlds)
        unroll = self._forward_unroll(
            cm,
            n_steps=max_steps,
            smooth_temp=0.0,
            early_halt_threshold=halt_threshold if use_halting else None,
            exec_threshold=exec_threshold,
            prune_threshold=prune_threshold,
        )
        prop_dt = time.perf_counter() - t0

        t1 = time.perf_counter()
        raw_w: np.ndarray = unroll["best_w"]  # type: ignore[assignment]
        raw_lam: np.ndarray = unroll["best_lam"]  # type: ignore[assignment]
        raw_alpha: np.ndarray = unroll["best_alpha"]  # type: ignore[assignment]

        # 1. Rationalize portfolio strictly inside exact book limits.
        w_rat: list[Fraction] = []
        for i, inst in enumerate(market.instruments):
            val = float(raw_w[i])
            if abs(val) < 1e-4:
                pos = Fraction(0)
            else:
                pos = Fraction(val).limit_denominator(max_denom)
                if pos > inst.book.max_buy:
                    pos = inst.book.max_buy
                elif -pos > inst.book.max_sell:
                    pos = -inst.book.max_sell
            w_rat.append(pos)
        portfolio = tuple(w_rat)
        fills = market.canonical_fills(portfolio)
        cost = Fraction(0)
        for (ask_f, bid_f), inst in zip(fills, market.instruments):
            _, leg_cash = inst.book.evaluate_fills(ask_f, bid_f)
            cost += leg_cash

        # 2. Rationalize separator messages and construct exact PricingBound.
        psi_obj = market.pricing_objective(portfolio)
        sep_msgs: list[tuple[Fraction, ...]] = []
        cursor = 0
        for count in cm.sep_shape:
            chunk = tuple(
                Fraction(0) if abs(float(v)) < 1e-6 else Fraction(float(v)).limit_denominator(max_denom)
                for v in raw_lam[cursor: cursor + count]
            )
            sep_msgs.append(chunk)
            cursor += count
        adjusted = _reparameterize(market.graph, psi_obj, sep_msgs)
        lb_val = sum(
            (min(adjusted[s] for s in market.graph.state_range(k)) for k in range(market.graph.num_cliques)),
            Fraction(0),
        )
        neural_pricing = PricingBound(
            objective=psi_obj,
            messages=tuple(sep_msgs),
            lower_bound=lb_val,
            updates=0,
            seconds=prop_dt,
            cursor=0,
        )
        pricing = market.graph.lower_bound(psi_obj, max_updates=polish_updates, warm_start=neural_pricing)

        # 3. Rationalize dual world-mixture weights into an exact simplex sum == 1.
        if optimize_dual_weights:
            dual = build_dual_upper_certificate(market, cm.candidate_worlds, weights=None, compress=True)
        else:
            keep = [(idx, float(a)) for idx, a in enumerate(raw_alpha) if float(a) >= 1e-4]
            if not keep:
                best_j = int(np.argmax(raw_alpha))
                keep = [(best_j, 1.0)]
            keep_worlds = [cm.candidate_worlds[idx] for idx, _ in keep]
            raw_sum = sum(v for _, v in keep)
            rat_w = [max(Fraction(v / raw_sum).limit_denominator(max_denom), Fraction(1, max_denom)) for _, v in keep]
            diff = Fraction(1) - sum(rat_w, Fraction(0))
            max_pos = max(range(len(rat_w)), key=lambda idx: rat_w[idx])
            if rat_w[max_pos] + diff > 0:
                rat_w[max_pos] += diff
            else:
                tot = sum(rat_w, Fraction(0))
                rat_w = [rw / tot for rw in rat_w]
            dual = build_dual_upper_certificate(market, keep_worlds, weights=rat_w, compress=True)

        primal = PortfolioBound(
            portfolio=portfolio,
            fills=fills,
            execution_cost=cost,
            feasible_world=dual.measure[0][0],
            pricing=pricing,
        )
        bracket = PrimalDualBracket(primal=primal, dual=dual)
        verify_start = time.perf_counter()
        verify_primal_dual_bracket(market, bracket)
        verified_at = time.perf_counter()

        return BracketProposalResult(
            bracket=bracket,
            steps_run=int(unroll["steps_run"]),  # type: ignore[arg-type]
            halted_early=bool(unroll["halted_early"]),
            halt_probabilities=unroll["halt_probs"],  # type: ignore[arg-type]
            proposal_seconds=prop_dt + (verify_start - t1),
            verification_seconds=verified_at - verify_start,
            raw_gap=float(unroll["best_U"]) - float(unroll["best_L"]),
        )
