"""Learned structural-refinement selector for higher-order clique merging (Wave 2B).

Pairwise local-polytope message passing has a fundamental integrality gap on
frustrated cycles (``sup_lambda ell_local(w; lambda) < min_omega Pi(w; omega)``).
This module enumerates candidate small regions (short cycles and overlapping
pairs), extracts frustration/min-marginal-tie features from the current
``PricingBound``, and trains a compact neural ranker directly on exact usable
bound improvement per unit time (``bound_gain`` and ``gain_per_second``).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import time
from typing import Sequence

import numpy as np

from semarb.core.epistemic import FactualContradiction, Number, as_fraction
from semarb.core.factor_graph import (
    PricingBound,
    RefinementCandidate,
    SemanticFactorGraph,
    _reparameterize,
    verify_pricing_bound,
)

_REF_FEAT_DIM = 9


def enumerate_merge_regions(
    graph: SemanticFactorGraph,
    *,
    max_cycle_len: int = 5,
    max_regions: int = 32,
) -> tuple[tuple[int, ...], ...]:
    """Enumerate candidate short chordless cycles and overlapping pairs without merging them yet."""
    adj: list[set[int]] = [set() for _ in range(graph.num_cliques)]
    for sep in graph._separators():
        adj[sep.left].add(sep.right)
        adj[sep.right].add(sep.left)

    regions: list[tuple[int, ...]] = []
    seen: set[tuple[int, ...]] = set()
    for start in range(graph.num_cliques):
        queue: list[tuple[int, tuple[int, ...]]] = [(start, (start,))]
        while queue and len(regions) < max_regions:
            node, path = queue.pop(0)
            for nxt in sorted(adj[node]):
                if nxt == start and len(path) >= 3:
                    key = tuple(sorted(path))
                    if key not in seen:
                        seen.add(key)
                        regions.append(key)
                elif len(path) < max_cycle_len and nxt > start and nxt not in path:
                    queue.append((nxt, path + (nxt,)))
    if len(regions) < max_regions:
        for sep in graph._separators():
            if len(regions) >= max_regions:
                break
            key = (sep.left, sep.right)
            if key not in seen:
                seen.add(key)
                regions.append(key)
    return tuple(regions)


def extract_region_features(
    graph: SemanticFactorGraph,
    psi: Sequence[Fraction],
    base_bound: PricingBound,
    regions: Sequence[tuple[int, ...]],
) -> np.ndarray:
    """Extract frustration and structural-cost features for each candidate merge region."""
    adjusted = _reparameterize(graph, psi, base_bound.messages)
    adj_f = [float(v) for v in adjusted]
    separators = graph._separators()

    # Precompute per-clique min, max, tied-argmin count, and argmin state sets.
    clique_min = [0.0] * graph.num_cliques
    clique_range = [0.0] * graph.num_cliques
    clique_tie = [0.0] * graph.num_cliques
    clique_argmins: list[set[int]] = []
    clique_antiferro = [0.0] * graph.num_cliques

    for k in range(graph.num_cliques):
        sr = graph.state_range(k)
        vals = [adj_f[s] for s in sr]
        mn = min(vals)
        mx = max(vals)
        clique_min[k] = mn
        clique_range[k] = mx - mn
        argmins = {s for s, v in zip(sr, vals) if v <= mn + 1e-9}
        clique_argmins.append(argmins)
        clique_tie[k] = 1.0 if len(argmins) >= 2 else 0.0
        # For binary pairwise cliques with 4 states (00, 01, 10, 11), measure anti-ferromagnetic parity.
        if len(graph.cliques[k]) == 2 and len(graph.tables[k]) == 4:
            e00, e01, e10, e11 = vals[0], vals[1], vals[2], vals[3]
            clique_antiferro[k] = 1.0 if (e00 + e11) > (e01 + e10) + 1e-9 else 0.0

    # Precompute per-separator argmin disagreement indicator.
    sep_by_pair: dict[tuple[int, int], float] = {}
    for sep in separators:
        l_arg = clique_argmins[sep.left]
        r_arg = clique_argmins[sep.right]
        common_opt = False
        for lg, rg in zip(sep.left_groups, sep.right_groups):
            if any(s in l_arg for s in lg) and any(s in r_arg for s in rg):
                common_opt = True
                break
        sep_by_pair[(sep.left, sep.right)] = 0.0 if common_opt else 1.0

    feats = np.zeros((len(regions), _REF_FEAT_DIM), dtype=np.float64)
    for idx, cliques in enumerate(regions):
        cset = set(cliques)
        n_c = len(cliques)
        scope = set().union(*(graph.cliques[k] for k in cliques))
        log_table = sum(math.log2(graph.alphabet_sizes[v]) for v in scope)
        internal_seps = [
            sep_by_pair[(a, b)]
            for a in cliques for b in cliques if a < b and (a, b) in sep_by_pair
        ]
        n_int_seps = len(internal_seps)
        disagree_frac = float(sum(internal_seps)) / max(n_int_seps, 1)
        tie_frac = sum(clique_tie[k] for k in cliques) / max(n_c, 1)
        mean_range = sum(clique_range[k] for k in cliques) / max(n_c, 1)
        anti_count = sum(1 for k in cliques if clique_antiferro[k] > 0.5)
        odd_frustrated_parity = 1.0 if (n_c >= 3 and (anti_count % 2 == 1)) else 0.0
        anti_frac = anti_count / max(n_c, 1)
        is_odd_cycle = 1.0 if (n_c >= 3 and n_c % 2 == 1 and n_int_seps >= n_c) else 0.0
        feats[idx] = np.array([
            float(n_c) / 5.0,
            float(len(scope)) / 6.0,
            log_table / 8.0,
            is_odd_cycle,
            float(n_int_seps) / max(n_c, 1),
            tie_frac,
            disagree_frac,
            min(mean_range, 10.0) / 5.0,
            0.5 * anti_frac + 0.5 * odd_frustrated_parity,
        ], dtype=np.float64)
    return feats


@dataclass(frozen=True, slots=True)
class RefinementSelectorMetrics:
    epochs: int
    train_instances: int
    train_top1_capture_ratio: float
    ranking_loss: float
    seconds: float


@dataclass(frozen=True, slots=True)
class RefinementSelectionResult:
    best: RefinementCandidate | None
    evaluated_candidates: tuple[RefinementCandidate, ...]
    regions_considered: int
    regions_evaluated: int
    scoring_seconds: float
    eval_seconds: float


class LearnedRefinementSelector:
    """Compact MLP trained on pairwise ranking + value gain to pick clique merges."""

    def __init__(self, *, hidden_dim: int = 16, seed: int = 23) -> None:
        self.hidden_dim = int(hidden_dim)
        rng = np.random.default_rng(seed)
        self.W1 = rng.normal(0.0, 0.25, size=(_REF_FEAT_DIM, self.hidden_dim))
        self.b1 = np.zeros(self.hidden_dim, dtype=np.float64)
        self.W2 = rng.normal(0.0, 0.15, size=(self.hidden_dim, 1))
        self.b2 = np.zeros(1, dtype=np.float64)

    def score_features(self, X: np.ndarray) -> np.ndarray:
        if len(X) == 0:
            return np.zeros(0, dtype=np.float64)
        hid = np.tanh(X @ self.W1 + self.b1)
        return (hid @ self.W2 + self.b2)[:, 0]

    def to_dict(self) -> dict[str, object]:
        return {
            "hidden_dim": self.hidden_dim,
            "W1": self.W1.tolist(),
            "b1": self.b1.tolist(),
            "W2": self.W2.tolist(),
            "b2": self.b2.tolist(),
        }

    @classmethod
    def from_dict(cls, data: dict[str, object]) -> "LearnedRefinementSelector":
        obj = cls(hidden_dim=int(data["hidden_dim"]))  # type: ignore[arg-type]
        obj.W1 = np.array(data["W1"], dtype=np.float64)
        obj.b1 = np.array(data["b1"], dtype=np.float64)
        obj.W2 = np.array(data["W2"], dtype=np.float64)
        obj.b2 = np.array(data["b2"], dtype=np.float64)
        return obj

    def fit(
        self,
        instances: Sequence[tuple[SemanticFactorGraph, Sequence[Number]]],
        *,
        epochs: int = 35,
        lr: float = 0.03,
        weight_decay: float = 1e-4,
        max_cycle_len: int = 5,
        max_table_size: int = 2048,
        max_updates: int = 120,
        seed: int = 29,
    ) -> RefinementSelectorMetrics:
        """Supervise directly on exact bound improvement per unit time across candidate regions."""
        t0 = time.perf_counter()
        dataset: list[tuple[np.ndarray, np.ndarray, np.ndarray]] = []
        for graph, raw_psi in instances:
            psi = tuple(as_fraction(v) for v in raw_psi)
            base = graph.lower_bound(psi, max_updates=max_updates)
            regions = enumerate_merge_regions(graph, max_cycle_len=max_cycle_len)
            if not regions:
                continue
            X = extract_region_features(graph, psi, base, regions)
            gains = np.zeros(len(regions), dtype=np.float64)
            rates = np.zeros(len(regions), dtype=np.float64)
            for idx, cliques in enumerate(regions):
                s0 = time.perf_counter()
                try:
                    mm = graph.merge_cliques(cliques, max_table_size=max_table_size)
                    lifted = mm.lift_objective(psi)
                    rb = mm.refined.lower_bound(lifted, max_updates=max_updates)
                except (ValueError, FactualContradiction):
                    continue
                dt = max(time.perf_counter() - s0, 1e-5)
                g = float(rb.lower_bound - base.lower_bound)
                gains[idx] = g
                rates[idx] = g / (dt * 1000.0)  # bound gain per millisecond
            if float(np.max(gains)) > 0.0:
                dataset.append((X, gains, rates))

        if not dataset:
            raise ValueError("no training instance exhibited a positive refinement bound gain")

        rng = np.random.default_rng(seed)
        params = [self.W1, self.b1, self.W2, self.b2]
        m_adam = [np.zeros_like(p) for p in params]
        v_adam = [np.zeros_like(p) for p in params]
        step = 0
        last_loss = 0.0

        for _ in range(epochs):
            order = rng.permutation(len(dataset))
            epoch_loss = 0.0
            for idx in order:
                X, gains, rates = dataset[int(idx)]
                # Target utility combines exact bound gain and log-scaled gain per ms.
                target = gains + 0.15 * np.log1p(np.maximum(rates, 0.0))
                hid = np.tanh(X @ self.W1 + self.b1)
                scores = (hid @ self.W2 + self.b2)[:, 0]

                # Pairwise Bradley-Terry ranking loss over all pairs (i, j) with target[i] > target[j] + eps.
                d_scores = np.zeros_like(scores)
                pair_count = 0
                loss_inst = 0.0
                for i in range(len(scores)):
                    for j in range(len(scores)):
                        diff_t = target[i] - target[j]
                        if diff_t > 1e-4:
                            margin = scores[i] - scores[j]
                            prob = 1.0 / (1.0 + math.exp(-max(min(margin, 30.0), -30.0)))
                            w_pair = 1.0 + diff_t
                            loss_inst += -w_pair * math.log(max(prob, 1e-9))
                            grad_m = w_pair * (prob - 1.0)
                            d_scores[i] += grad_m
                            d_scores[j] -= grad_m
                            pair_count += 1
                if pair_count > 0:
                    d_scores /= float(pair_count)
                    loss_inst /= float(pair_count)
                # Mild MSE calibration toward exact gain.
                mse_err = scores - target
                loss_inst += 0.1 * float(np.mean(mse_err ** 2))
                d_scores += 0.2 * mse_err / float(len(scores))
                epoch_loss += loss_inst

                g_W2 = hid.T @ d_scores[:, None]
                g_b2 = np.array([float(np.sum(d_scores))])
                d_hid = (d_scores[:, None] @ self.W2.T) * (1.0 - hid ** 2)
                g_W1 = X.T @ d_hid
                g_b1 = np.sum(d_hid, axis=0)

                step += 1
                for k, (p, g) in enumerate(zip(params, (g_W1, g_b1, g_W2, g_b2))):
                    g_clip = np.clip(g, -5.0, 5.0)
                    m_adam[k] = 0.9 * m_adam[k] + 0.1 * g_clip
                    v_adam[k] = 0.999 * v_adam[k] + 0.001 * (g_clip * g_clip)
                    m_hat = m_adam[k] / (1.0 - 0.9 ** step)
                    v_hat = v_adam[k] / (1.0 - 0.999 ** step)
                    p -= lr * (m_hat / (np.sqrt(v_hat) + 1e-8) + weight_decay * p)
            last_loss = epoch_loss / len(dataset)

        # Measure training top-1 exact gain capture ratio.
        captures = []
        for X, gains, _ in dataset:
            best_pred = int(np.argmax(self.score_features(X)))
            captures.append(float(gains[best_pred]) / float(np.max(gains)))

        return RefinementSelectorMetrics(
            epochs=epochs,
            train_instances=len(dataset),
            train_top1_capture_ratio=float(np.mean(captures)),
            ranking_loss=float(last_loss),
            seconds=time.perf_counter() - t0,
        )

    def select_and_refine(
        self,
        graph: SemanticFactorGraph,
        psi: Sequence[Number],
        base_bound: PricingBound | None = None,
        *,
        top_k: int = 1,
        max_cycle_len: int = 5,
        max_table_size: int = 2048,
        max_updates: int = 120,
    ) -> RefinementSelectionResult:
        """Score all candidate regions with the learned selector and verify only the top-``k``."""
        objective = tuple(as_fraction(v) for v in psi)
        if base_bound is None:
            base_bound = graph.lower_bound(objective, max_updates=max_updates)

        t0 = time.perf_counter()
        regions = enumerate_merge_regions(graph, max_cycle_len=max_cycle_len)
        if not regions:
            return RefinementSelectionResult(None, (), 0, 0, time.perf_counter() - t0, 0.0)
        X = extract_region_features(graph, objective, base_bound, regions)
        scores = self.score_features(X)
        ranked = [regions[int(i)] for i in np.argsort(-scores)]
        score_dt = time.perf_counter() - t0

        t1 = time.perf_counter()
        evaluated: list[RefinementCandidate] = []
        for cliques in ranked[: max(1, int(top_k))]:
            c0 = time.perf_counter()
            try:
                mm = graph.merge_cliques(cliques, max_table_size=max_table_size)
                lifted = mm.lift_objective(objective)
                rb = mm.refined.lower_bound(lifted, max_updates=max_updates)
                verify_pricing_bound(mm.refined, lifted, rb)
            except (ValueError, FactualContradiction):
                continue
            evaluated.append(RefinementCandidate(
                cliques=cliques,
                merged_table_size=len(mm.refined.tables[mm.merged_clique_index]),
                bound_gain=rb.lower_bound - base_bound.lower_bound,
                refined_bound=rb,
                seconds=time.perf_counter() - c0,
                merged_map=mm,
            ))
        eval_dt = time.perf_counter() - t1
        best = max(evaluated, key=lambda c: (c.bound_gain, c.gain_per_second)) if evaluated else None
        return RefinementSelectionResult(
            best=best,
            evaluated_candidates=tuple(evaluated),
            regions_considered=len(regions),
            regions_evaluated=len(evaluated),
            scoring_seconds=score_dt,
            eval_seconds=eval_dt,
        )
