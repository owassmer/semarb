"""Online learned basis-region router wrapping ``PersistentContextualSession`` (Wave 2B).

When a persistent contextual session accumulates many certified structural basis
regions across streaming quote updates, linearly probing every ``B^{-1} b' >= 0``
in exact rational FLINT arithmetic scales linearly in the number of cached regions.
``LearnedBasisRouter`` maintains online-updated normalized prototype weights per
region, ranks all cached regions in one vectorized NumPy dot product, and checks
exact rational feasibility starting from the top-ranked candidates.

Soundness is unconditional: exact FLINT rational arithmetic verifies every hit.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import time
from typing import Iterable, Sequence

import numpy as np

from semarb.core.contextual_sep import (
    ContextualCertificate,
    ContextualRegime,
    PersistentContextualSession,
)
from semarb.core.epistemic import Number, as_fraction
from semarb.core.factor_graph import World


@dataclass(frozen=True, slots=True)
class RouterStatistics:
    total_queries: int
    basis_region_hits: int
    top1_hits: int
    total_exact_region_checks: int
    router_seconds: float
    session_seconds: float

    @property
    def top1_hit_rate(self) -> float:
        return self.top1_hits / self.basis_region_hits if self.basis_region_hits else 0.0

    @property
    def avg_checks_per_hit(self) -> float:
        return self.total_exact_region_checks / self.basis_region_hits if self.basis_region_hits else 0.0


class LearnedBasisRouter:
    """Online multiclass prototype router for ``PersistentContextualSession``."""

    def __init__(
        self,
        session: PersistentContextualSession,
        *,
        lr: float = 0.25,
        probe_budget: int | None = None,
    ) -> None:
        self.session = session
        self.lr = float(lr)
        self.probe_budget = probe_budget
        self._m_red = len(session._reduction.retained_rows)
        # Map region_id -> (weight_vector, bias, cached float64 B_inv, real_mask, non_ctx_minus_mask)
        self._weights: dict[int, np.ndarray] = {}
        self._bias: dict[int, float] = {}
        self._binv_f64: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray]] = {}
        self._total_queries = 0
        self._basis_hits = 0
        self._top1_hits = 0
        self._total_checks = 0
        self._router_seconds = 0.0
        self._session_seconds = 0.0

    @property
    def statistics(self) -> RouterStatistics:
        return RouterStatistics(
            total_queries=self._total_queries,
            basis_region_hits=self._basis_hits,
            top1_hits=self._top1_hits,
            total_exact_region_checks=self._total_checks,
            router_seconds=self._router_seconds,
            session_seconds=self._session_seconds,
        )

    def _feature(self, reduced_rhs: Sequence[Fraction]) -> np.ndarray:
        vec = np.array([float(v) for v in reduced_rhs], dtype=np.float64)
        norm = float(np.linalg.norm(vec))
        return vec / norm if norm > 1e-12 else vec

    def _sync_regions(self, x: np.ndarray) -> None:
        """Ensure every cached region in ``session`` has an initialized prototype and float64 B^-1 view."""
        active_ids = {reg.region_id for reg in self.session.regions}
        for stale in list(self._weights):
            if stale not in active_ids:
                del self._weights[stale]
                del self._bias[stale]
                self._binv_f64.pop(stale, None)
        for reg in self.session.regions:
            if reg.region_id not in self._weights:
                self._weights[reg.region_id] = x.copy()
                self._bias[reg.region_id] = 0.0
            if reg.region_id not in self._binv_f64 and self._m_red > 0:
                if reg.basis_inverse is None:
                    reg.basis_inverse = reg.basis_matrix.inv()
                m = self._m_red
                arr = np.empty((m, m), dtype=np.float64)
                inv_m = reg.basis_inverse
                for r in range(m):
                    for c in range(m):
                        val = inv_m[r, c]
                        arr[r, c] = int(val.p) / int(val.q)
                zero_mask = np.array([
                    (w is None) or (reg.is_non_contextual and is_m)
                    for w, is_m in zip(reg.basis_worlds, reg.basis_is_minus)
                ], dtype=bool)
                nonneg_mask = ~zero_mask
                self._binv_f64[reg.region_id] = (arr, nonneg_mask, zero_mask)

    def rank_regions(self, reduced_rhs: Sequence[Fraction]) -> list[int]:
        """Rank cached ``region_id``s using hybrid float64 cone-margin + learned online prototype score."""
        regions = self.session.regions
        if not regions:
            return []
        b_raw = np.array([float(v) for v in reduced_rhs], dtype=np.float64)
        norm = float(np.linalg.norm(b_raw))
        x = b_raw / norm if norm > 1e-12 else b_raw
        self._sync_regions(x)
        rids = [reg.region_id for reg in regions]
        W = np.stack([self._weights[rid] for rid in rids], axis=0)
        b = np.array([self._bias[rid] for rid in rids], dtype=np.float64)
        proto_scores = W @ x + b
        if self._m_red > 0:
            margins = np.zeros(len(rids), dtype=np.float64)
            for idx, rid in enumerate(rids):
                arr, nonneg_mask, zero_mask = self._binv_f64[rid]
                x_est = arr @ b_raw
                # Feasibility margin: negative if any nonnegative slot < 0 or zero-constrained slot != 0.
                m_nonneg = float(np.min(x_est[nonneg_mask])) if np.any(nonneg_mask) else 0.0
                m_zero = -float(np.max(np.abs(x_est[zero_mask]))) if np.any(zero_mask) else 0.0
                margins[idx] = min(m_nonneg, m_zero)
            # Combine feasibility indicator + margin with learned online prototype tie-breaker.
            feasible_bonus = np.where(margins >= -1e-9, 10.0, 0.0)
            scores = feasible_bonus + margins * 20.0 + 0.1 * proto_scores
        else:
            scores = proto_scores
        order = np.argsort(-scores)
        return [rids[int(i)] for i in order]

    def _online_update(self, x: np.ndarray, winner_id: int) -> None:
        """One online softmax cross-entropy step moving ``winner_id`` above competing regions."""
        self._sync_regions(x)
        rids = list(self._weights.keys())
        if winner_id not in self._weights or len(rids) <= 1:
            if winner_id in self._weights:
                self._weights[winner_id] = 0.85 * self._weights[winner_id] + 0.15 * x
            return
        W = np.stack([self._weights[rid] for rid in rids], axis=0)
        b = np.array([self._bias[rid] for rid in rids], dtype=np.float64)
        logits = (W @ x + b) * 4.0
        logits -= np.max(logits)
        ex = np.exp(np.clip(logits, -30.0, 30.0))
        probs = ex / np.sum(ex)
        for idx, rid in enumerate(rids):
            target = 1.0 if rid == winner_id else 0.0
            err = target - float(probs[idx])
            self._weights[rid] = self._weights[rid] + self.lr * err * x
            # Re-normalize prototype gently to keep cosine geometry crisp.
            nrm = float(np.linalg.norm(self._weights[rid]))
            if nrm > 2.0:
                self._weights[rid] /= (nrm / 2.0)
            self._bias[rid] += 0.1 * self.lr * err

    def separate(
        self,
        nu: Sequence[Number],
        *,
        initial_worlds: Iterable[World] = (),
    ) -> ContextualCertificate:
        """Route ``nu`` through learned region rankings, then certify exactly via ``session``."""
        t_start = time.perf_counter()
        self._total_queries += 1
        prices = tuple(as_fraction(v) for v in nu)
        if len(prices) != self.session.graph.num_states:
            raise ValueError("nu needs one price per clique state")

        reduction = self.session._reduction
        full_rhs = prices + (Fraction(1),)

        # Fast structural Farkas check first (delegated cleanly to session).
        for identity in reduction.identities:
            if sum((coeff * full_rhs[col] for col, coeff in identity), Fraction(0)) != 0:
                cert = self.session.separate(prices, initial_worlds=initial_worlds)
                self._session_seconds += time.perf_counter() - t_start
                return cert

        reduced_rhs = tuple(full_rhs[orig] for orig in reduction.retained_rows)
        t_r0 = time.perf_counter()
        x = self._feature(reduced_rhs)
        ranked = self.rank_regions(reduced_rhs)
        self._router_seconds += time.perf_counter() - t_r0

        # Probe cached regions in router-ranked order using exact FLINT rational checks.
        if ranked:
            reg_by_id = {reg.region_id: reg for reg in self.session._regions}
            limit = len(ranked) if self.probe_budget is None else min(len(ranked), max(1, int(self.probe_budget)))
            for probe_idx, rid in enumerate(ranked[:limit]):
                self._total_checks += 1
                reg = reg_by_id[rid]
                cert = self.session._try_region(reg, prices, reduced_rhs, t_start)
                if cert is not None:
                    self.session._total_queries += 1
                    self._basis_hits += 1
                    if probe_idx == 0:
                        self._top1_hits += 1
                    t_u0 = time.perf_counter()
                    self._online_update(x, rid)
                    self._router_seconds += time.perf_counter() - t_u0
                    self._session_seconds += time.perf_counter() - t_start
                    return cert

        # Cache miss (or outside probe_budget): let session run warm-started CG & cache new region.
        before_count = len(self.session._regions)
        cert = self.session.separate(prices, region_hint=ranked[0] if ranked else None, initial_worlds=initial_worlds)
        t_u0 = time.perf_counter()
        if len(self.session._regions) > before_count:
            new_rid = self.session._regions[-1].region_id
            self._weights[new_rid] = x.copy()
            self._bias[new_rid] = 0.0
            self._online_update(x, new_rid)
        elif cert.telemetry.lp_routes and cert.telemetry.lp_routes[0].startswith("cached-basis-region:"):
            hit_rid = int(cert.telemetry.lp_routes[0].split(":")[1])
            self._basis_hits += 1
            self._online_update(x, hit_rid)
        self._router_seconds += time.perf_counter() - t_u0
        self._session_seconds += time.perf_counter() - t_start
        return cert
