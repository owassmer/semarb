"""Single-source offline loader consuming strictly `PermittedTransitionBatch` JSONL exported by
`rust/dataset` (`PermittedTapeExporter` / `desk dataset export-permitted`).

Architectural invariants (`sierra-centre-a399a10.md` §1, `AGENTS.md`, Owen's "no arbitrary thresholds"):
1. **ZERO duplicate tape JSONL parsing & ZERO un-cut REST catalog caches:** Every assertion,
   source admission/withdrawal, coverage summary, clock bridge, posing, issuance, and assessment
   comes exclusively from the authenticated `PermittedTransitionBatch` stream. Admitted text
   payloads (`source_blobs`) are cryptographically SHA-256 verified against `payload_digest`!
2. **Exact Rust parity (`encode_permitted_assertion` + multi-hop bridged `elapsed_tau_and_sigma`):**
   Uses typed `BookSide` (`"Bid" | "Ask"`) & `TradeSide` (`"Buy" | "Sell"`), bijective
   `asinh(logit(p))` (ZERO `0.002/0.998` clamp and ZERO `/ 6.0` divisor!), and canonical unit nat
   `(0.0, 1.0)` on `Uncomparable` clocks (ZERO invented `5.0`s constant!).
3. **Full Cross-Entity Universe Timeline (`PermittedUniverseTimeline`):** Preserves the exact
   chronological multi-entity stream across ALL co-active venues & sources (Kalshi, PMUS, Coinbase,
   IBKR, System One) so training rolls ONE shared `g_t` (`market_factor`) AND genuine cross-entity
   multi-head attention `c_rel` in `init_subject_from_meaning` — NEVER isolated `g_0=0, c_rel=s_vec`!
4. **General Multi-Outcome & Taped Funded Continuation Targets:** Retains arbitrary graded cash
   completions (`outcome_cash` in `R`), multi-leg vectors, discrete distributions, AND actual taped
   after-fee `funded_net_cash`, `capital_occupancy_secs`, `funded_capital_velocity`, and
   `incomplete_fill_ratio` from taped `FillPosting`/`OrderEvent` records (NEVER fake `y - px`!).
5. **Cut-authenticated causal roles (`DecisionPopulation` / `CausalEvaluationRole`):** Zero
   arbitrary percentage or wall-clock split thresholds; retains ALL right-censored OOS rows
   (`outcome_y=None`, `censoring_status="right_censored"`).
"""
from __future__ import annotations

import hashlib
import heapq
import json
import math
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Protocol

import numpy as np

from model.semantic_blocks import compute_blocks_digest, compute_transform_digest


class SemanticEncoderLike(Protocol):
    encoder_digest: str

    def encode_many_texts(self, texts: list[str], **kwargs: Any) -> dict[str, np.ndarray]: ...


def parse_exact_rat(val: Any) -> Fraction:
    """Parse exact rational from `\"num/den\"`, `{\"num\": int, \"den\": int}`, int, or string."""
    if isinstance(val, Fraction):
        return val
    if isinstance(val, dict):
        return Fraction(int(val["num"]), int(val["den"]))
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        if "/" in s:
            num_s, den_s = s.split("/", 1)
            return Fraction(int(num_s), int(den_s))
        return Fraction(s)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Non-finite rational float: {val}")
        return Fraction(val).limit_denominator(1_000_000_000)
    raise ValueError(f"Unsupported ExactRat encoding: {val!r}")


def _domain_key(domain: dict[str, Any]) -> tuple[str, ...]:
    kind = str(domain["kind"])
    if kind == "HostMonotonic":
        return ("HostMonotonic", str(domain["host_boot"]), str(domain["clock_name"]))
    if kind == "HostWallUtc":
        return ("HostWallUtc", str(domain["host"]))
    if kind == "OriginClock":
        return ("OriginClock", str(domain["origin"]), str(domain["clock_name"]))
    raise ValueError(f"Unknown ClockDomain kind: {kind!r}")


def _precision_quantum_ns(precision: str | int) -> int:
    if isinstance(precision, int):
        return precision
    table = {
        "Seconds": 1_000_000_000,
        "Milliseconds": 1_000_000,
        "Microseconds": 1_000,
        "Nanoseconds": 1,
    }
    if precision not in table:
        raise ValueError(f"Unknown TimePrecision: {precision!r}")
    return table[precision]


def _instant_bounds_ns(inst: dict[str, Any]) -> tuple[int, int]:
    val = int(inst["value_ns"])
    q = _precision_quantum_ns(inst["precision"])
    return val, val + q - 1


def resolve_bridge_offset(
    from_domain: dict[str, Any],
    to_domain: dict[str, Any],
    bridges: list[dict[str, Any]],
) -> tuple[int, int] | None:
    """Multi-hop acyclic transitive bridge composition matching `rust/dataset/src/clock.rs`."""
    src = _domain_key(from_domain)
    dst = _domain_key(to_domain)
    if src == dst:
        return (0, 0)

    adj: dict[tuple[str, ...], list[tuple[tuple[str, ...], int, int]]] = {}
    for b in bridges:
        u = _domain_key(b["from_domain"])
        v = _domain_key(b["to_domain"])
        lo = int(b["min_offset_ns"])
        hi = int(b["max_offset_ns"])
        if lo > hi:
            continue
        adj.setdefault(u, []).append((v, lo, hi))
        adj.setdefault(v, []).append((u, -hi, -lo))

    pq: list[tuple[int, int, tuple[str, ...], int, int, frozenset[tuple[str, ...]]]] = [
        (0, 0, src, 0, 0, frozenset({src}))
    ]
    best_cost: dict[tuple[str, ...], tuple[int, int]] = {src: (0, 0)}

    while pq:
        width, hops, node, lo, hi, visited = heapq.heappop(pq)
        if node == dst:
            return (lo, hi)
        if (width, hops) > best_cost.get(node, (10**36, 10**9)):
            continue
        for nxt, e_lo, e_hi in adj.get(node, ()):
            if nxt in visited:
                continue
            n_lo = lo + e_lo
            n_hi = hi + e_hi
            n_width = n_hi - n_lo
            n_hops = hops + 1
            if (n_width, n_hops) < best_cost.get(nxt, (10**36, 10**9)):
                best_cost[nxt] = (n_width, n_hops)
                heapq.heappush(pq, (n_width, n_hops, nxt, n_lo, n_hi, visited | {nxt}))
    return None


def elapsed_tau_and_sigma(
    prev_inst: dict[str, Any] | None,
    curr_inst: dict[str, Any] | None,
    bridges: list[dict[str, Any]],
) -> tuple[float, float]:
    """Exact mirror of `rust/latent/src/engine.rs::elapsed_tau_and_sigma`!

    Returns `(tau = ln(1 + mid_s), sigma_dt = ln(1 + width_s))` on comparable bridged intervals,
    and canonical unit uncertainty `(0.0, 1.0)` on `Uncomparable` domains (ZERO invented `5.0`s!).
    """
    if prev_inst is None or curr_inst is None:
        return (0.0, 0.0)
    off = resolve_bridge_offset(prev_inst["domain"], curr_inst["domain"], bridges)
    if off is None:
        return (0.0, 1.0)
    a_lo, a_hi = _instant_bounds_ns(prev_inst)
    b_lo, b_hi = _instant_bounds_ns(curr_inst)
    adj_a_lo = a_lo + off[0]
    adj_a_hi = a_hi + off[1]

    if adj_a_hi < b_lo:
        min_gap_ns = max(0, b_lo - adj_a_hi)
        max_gap_ns = max(min_gap_ns, b_hi - adj_a_lo)
        min_s = float(min_gap_ns) / 1e9
        max_s = float(max_gap_ns) / 1e9
        mid_s = 0.5 * (min_s + max_s)
        width_s = max(0.0, max_s - min_s)
        return (math.log1p(max(0.0, mid_s)), math.log1p(width_s))
    if b_hi < adj_a_lo or (adj_a_lo == adj_a_hi == b_lo == b_hi):
        return (0.0, 0.0)
    min_diff = adj_a_lo - b_hi
    max_diff = adj_a_hi - b_lo
    min_s = max(0.0, float(-max_diff) / 1e9)
    max_s = max(min_s, float(-min_diff) / 1e9)
    mid_s = 0.5 * (min_s + max_s)
    width_s = max(0.0, max_s - min_s)
    return (math.log1p(mid_s), math.log1p(width_s))


def _signed_log1p(v: float) -> float:
    if v == 0.0:
        return 0.0
    sign = 1.0 if v > 0.0 else -1.0
    return sign * math.log1p(abs(v))


def encode_permitted_assertion(
    assertion: dict[str, Any],
    coverage: dict[str, Any],
    d_obs: int = 32,
) -> tuple[np.ndarray, float | None]:
    """Channel-for-channel parity mirror of `rust/latent/src/engine.rs::encode_permitted_assertion`.

    Uses strictly typed `BookSide` (`"Bid" | "Ask"`) & `TradeSide` (`"Buy" | "Sell"`), and bijective
    `asinh(logit(p))` on channel 12 (ZERO `0.002/0.998` clamp, ZERO `/ 6.0` divisor, ZERO surface-
    string hacks!).
    """
    if d_obs < 24:
        raise ValueError(f"d_obs ({d_obs}) must be >= 24")
    x = np.zeros((d_obs,), dtype=np.float32)
    price_hint: float | None = None

    content = assertion["content"]
    kind = str(content["kind"])

    if kind == "Scalar":
        x[0] = 1.0
        val = content["value"]
        vkind = str(val["kind"])
        if vkind == "Boolean":
            v = 1.0 if bool(val["value"]) else 0.0
            x[9] = np.float32(v)
            price_hint = v
        elif vkind == "GradedRational":
            v = float(parse_exact_rat(val["value"]))
            x[9] = np.float32(_signed_log1p(v))
            if 0.0 < v < 1.0:
                price_hint = v
        elif vkind == "Instant":
            x[10] = 1.0
        elif vkind == "Symbol":
            x[10] = np.float32(math.log1p(len(str(val["token"]))))
        elif vkind == "CashCompletionVector":
            vec = val["values"]
            if vec:
                vals = [_signed_log1p(float(parse_exact_rat(r))) for r in vec]
                x[9] = np.float32(sum(vals) / len(vals))
                x[10] = np.float32(math.log1p(len(vals)))
        elif vkind == "Distribution":
            entries = val["entries"]
            if entries:
                pf = min(max(float(parse_exact_rat(entries[0]["prob"])), 0.0), 1.0)
                x[9] = np.float32(pf)
                price_hint = pf
            x[10] = np.float32(math.log1p(len(entries)))
        else:
            raise ValueError(f"Unknown AnswerValue kind: {vkind!r}")
    elif kind == "CashCompletion":
        x[1] = 1.0
        pvec = [float(parse_exact_rat(r)) for r in content["payout_vector"]]
        if pvec:
            x[9] = np.float32(sum(pvec) / len(pvec))
            x[10] = np.float32(min(pvec))
            x[11] = np.float32(max(pvec))
            x[12] = np.float32(math.log1p(len(pvec)))
    elif kind == "Settlement":
        x[2] = 1.0
        pf = float(parse_exact_rat(content["payout"]))
        x[9] = np.float32(pf)
        prelim = content.get("is_preliminary")
        x[10] = np.float32(1.0 if prelim is False else (-1.0 if prelim is True else 0.0))
        if 0.0 <= pf <= 1.0:
            price_hint = pf
    elif kind == "OrderBookLevel":
        x[3] = 1.0
        pf = float(parse_exact_rat(content["price"]))
        sf = max(0.0, float(parse_exact_rat(content["size"])))
        side = str(content["side"])
        if side == "Bid":
            x[11] = 1.0
        elif side == "Ask":
            x[11] = -1.0
        else:
            raise ValueError(f"OrderBookLevel expects typed BookSide 'Bid' or 'Ask', got {side!r}")
        x[9] = np.float32(pf)
        x[10] = np.float32(math.log1p(sf))
        if 0.0 < pf < 1.0:
            price_hint = pf
    elif kind == "TradePrint":
        x[4] = 1.0
        pf = float(parse_exact_rat(content["price"]))
        sf = max(0.0, float(parse_exact_rat(content["size"])))
        agg = content.get("aggressor_side")
        x[9] = np.float32(pf)
        x[10] = np.float32(math.log1p(sf))
        if agg == "Buy":
            x[11] = 1.0
        elif agg == "Sell":
            x[11] = -1.0
        elif agg is None:
            x[11] = 0.0
        else:
            raise ValueError(
                f"TradePrint expects typed TradeSide 'Buy' | 'Sell' | None, got {agg!r}"
            )
        if 0.0 < pf < 1.0:
            price_hint = pf
    elif kind == "CoverageUpdate":
        x[5] = 1.0
        ckpt = content["checkpoint"]
        x[9] = 1.0 if bool(ckpt["licenses_whole"]) else -1.0
        x[10] = np.float32(math.log1p(int(ckpt["breaks"])))
    elif kind == "ClockBridgeUpdate":
        x[6] = 1.0
        width_s = max(
            0.0, float(int(content["max_offset_ns"]) - int(content["min_offset_ns"])) / 1e9
        )
        x[9] = np.float32(math.log1p(width_s))
    elif kind == "Trigger":
        x[7] = 1.0
    elif kind == "StructuredSchema":
        x[8] = 1.0
        raw_len = int(content.get("canonical_bytes_len", len(content.get("canonical_bytes", b""))))
        x[9] = np.float32(math.log1p(raw_len))
    elif kind == "OrderBookSnapshot":
        x[3] = 1.0
        bids = content.get("bids") or []
        asks = content.get("asks") or []
        best_bid = float(parse_exact_rat(bids[0][0])) if bids else None
        best_ask = float(parse_exact_rat(asks[0][0])) if asks else None
        if best_bid is not None and best_ask is not None:
            x[13] = np.float32(max(0.0, best_ask - best_bid))
            mid: float | None = 0.5 * (best_bid + best_ask)
        elif best_bid is not None:
            mid = best_bid
        elif best_ask is not None:
            mid = best_ask
        else:
            mid = None
        if mid is not None:
            x[9] = np.float32(mid)
            if 0.0 < mid < 1.0:
                price_hint = mid
        bid_sz = max(0.0, float(parse_exact_rat(bids[0][1]))) if bids else 0.0
        ask_sz = max(0.0, float(parse_exact_rat(asks[0][1]))) if asks else 0.0
        total_sz = bid_sz + ask_sz
        x[10] = np.float32(math.log1p(total_sz))
        if total_sz > 0.0:
            x[14] = np.float32((bid_sz - ask_sz) / total_sz)
        x[15] = np.float32(math.log1p(len(bids) + len(asks)))
    elif kind == "ReferenceQuote":
        x[8] = 1.0
        vf = float(parse_exact_rat(content["value"]))
        x[13] = 1.0
        x[14] = np.float32(_signed_log1p(vf))
    elif kind == "SystemOneReply":
        x[8] = 1.0
        x[13] = -1.0
        plen = int(content.get("payload_bytes_len", len(content.get("payload_bytes", b""))))
        x[14] = np.float32(math.log1p(plen))
    elif kind == "AccountStatement":
        x[8] = 1.0
        x[14] = np.float32(_signed_log1p(float(parse_exact_rat(content["free_cash"]))))
        x[15] = np.float32(_signed_log1p(float(parse_exact_rat(content["reserved_cash"]))))
    elif kind == "OrderEvent":
        x[8] = 1.0
        x[13] = np.float32(_signed_log1p(float(parse_exact_rat(content["limit_price"]))))
        x[14] = np.float32(math.log1p(max(0.0, float(parse_exact_rat(content["requested_qty"])))))
        x[15] = np.float32(math.log1p(max(0.0, float(parse_exact_rat(content["filled_qty"])))))
    elif kind == "FillPosting":
        x[8] = 1.0
        x[13] = np.float32(_signed_log1p(float(parse_exact_rat(content["fill_price"]))))
        x[14] = np.float32(math.log1p(max(0.0, float(parse_exact_rat(content["fill_qty"])))))
        x[15] = np.float32(_signed_log1p(float(parse_exact_rat(content["balance_delta"]))))
    elif kind in (
        "WeightActivationAuthorization",
        "TransformAttestation",
        "SourceBindingAdmission",
        "SourceWithdrawal",
        "ForecastIssuance",
    ):
        x[8] = 1.0
    else:
        raise ValueError(f"Unknown AssertionContent kind: {kind!r}")

    # Channels 16..20: Force + Stratum.
    force = str(assertion["force"])
    if force == "Constitutive":
        x[16] = 1.0
    elif force == "Reportive":
        x[16] = -1.0
    else:
        raise ValueError(f"Unknown AssertionForce: {force!r}")

    stratum = str(assertion["stratum"])
    if stratum == "RecordObs":
        x[17] = 1.0
    elif stratum == "CorpusDecl":
        x[18] = 1.0
    elif stratum == "DefEq":
        x[19] = 1.0
    elif stratum == "NormConseq":
        x[20] = 1.0
    elif stratum == "QueryHyp":
        raise ValueError("QueryHyp assertion is forbidden in permitted dataset stream")
    else:
        raise ValueError(f"Unknown ProvenanceStratum: {stratum!r}")

    # Channels 21..24: Active coverage wholeness & attested stream density.
    streams = coverage.get("streams") or []
    n_streams = len(streams)
    if n_streams > 0:
        attested = sum(1 for s in streams if bool(s.get("has_attested_basis")))
        whole_ckpts = sum(
            1
            for s in streams
            if any(bool(c.get("licenses_whole")) for c in (s.get("licensed_checkpoints") or []))
        )
        x[21] = np.float32(attested / n_streams)
        x[22] = np.float32(whole_ckpts / n_streams)
        x[23] = np.float32(math.log1p(n_streams) * 0.25)

    # Channel 12: smooth bijective asinh(logit(p)) (ZERO [0.002, 0.998] clamp, ZERO `/ 6.0`!)
    if kind != "CashCompletion" and price_hint is not None and 0.0 < price_hint < 1.0:
        lg = math.log(price_hint / (1.0 - price_hint))
        if math.isfinite(lg):
            x[12] = np.float32(math.asinh(lg))

    return x, price_hint


@dataclass(frozen=True)
class RecordedFillRecord:
    """Actual taped `AssertionContent::FillPosting` attached to a posing/subject (never simulated!)."""

    account_key: str
    client_order_id: str
    fill_id: str
    instrument_id: str
    side: str
    fill_price: Fraction
    fill_qty: Fraction
    fee_charged: Fraction
    balance_delta: Fraction
    currency: str
    tape_cut_next: int


@dataclass(frozen=True)
class UniverseTimelineStep:
    """One chronological cross-entity permitted transition step across the WHOLE active universe!

    Enables `train_and_export.py` to roll ONE shared `g_t` (`market_factor`) AND genuine cross-
    entity multi-head attention `c_rel` across Coinbase, Kalshi, PMUS, IBKR, and System One
    identically to `rust/latent/src/engine.rs`!
    """

    tape_cut_next: int
    subject_key: tuple[str, str]
    obs_vec: np.ndarray  # `[d_obs]` float32
    tau: float
    sigma_dt: float
    tau_g: float
    price_hint: float | None
    admitted_payload_digests: tuple[str, ...]
    issued_posing_ids: tuple[int, ...]


@dataclass(frozen=True)
class PermittedTrajectory:
    """One cut-authenticated causal trajectory reconstructed strictly from `PermittedTransitionBatch`es.

    Carries general multi-outcome targets (`outcome_kind`, `outcome_y`, `outcome_cash`,
    `outcome_cash_vec`) AND actual taped funded continuation targets (`funded_net_cash`,
    `capital_occupancy_secs`, `funded_capital_velocity`, `incomplete_fill_ratio`,
    `acquisition_cost_usd`) — ZERO fake `y - px` proxy and ZERO truncation!
    """

    posing_id: int
    query_id: str
    subject_namespace: str
    subject_key: str
    event_cluster: str
    causal_role: str  # "PriorToSelectionCut" | "OutOfSampleFromSelectionCut"
    issued_cut_next: int
    issued_cut_digest: str
    issued_permitted_step: int
    issued_wall_ns: int
    last_observation_wall_ns: int | None
    observation_age_ns: int | None
    assessment_evaluation_cut_next: int | None
    assessment_wall_ns: int | None
    censoring_status: str  # "uncensored" | "right_censored" | "interval_censored" | "conflict"
    outcome_kind: str  # "boolean" | "graded_rational" | "cash_vector" | "distribution" | "censored"
    outcome_y: float | None  # Probability/binary [0,1] target when applicable, else None
    outcome_cash: float | None  # Unbounded graded cash completion in `R` when applicable!
    outcome_cash_vec: tuple[float, ...] | None
    outcome_value: Any
    semantic_blocks: np.ndarray  # `[K_i, d_sem]` variable-length float32 (zero `max_blocks` cap!)
    has_admitted_source_text: bool
    source_payload_digests: tuple[str, ...]
    transform_digests: tuple[str, ...]
    obs_seq: np.ndarray  # `[T_i, d_obs]` variable-length float32 (zero `max_obs` cap!)
    tau_seq: np.ndarray  # `[T_i, 1]` float32
    sigma_dt_seq: np.ndarray  # `[T_i, 1]` float32
    last_price_hint: float | None
    last_bid: float | None
    last_ask: float | None
    last_content_kind: str | None
    recorded_fills: tuple[RecordedFillRecord, ...]
    funded_net_cash: float | None  # Actual taped after-fee sum(balance_delta) carrying partial fills!
    capital_occupancy_secs: float | None
    funded_capital_velocity: float | None
    incomplete_fill_ratio: float | None
    acquisition_cost_usd: float
    system_one_reply_count: int


@dataclass(frozen=True)
class PermittedDataset:
    """Authenticated multi-venue offline dataset reconstructed strictly from `PermittedTransitionBatch`es."""

    export_path: str
    information_term: dict[str, Any]
    permitted_training_digest: str
    final_tape_cut_next: int
    final_tape_cut_digest: str
    final_permitted_step: int
    selection_cut_next: int
    validation_cut_next: int | None
    window_end_cut_next: int | None
    prior_train: list[PermittedTrajectory]
    prior_val: list[PermittedTrajectory]
    oos_all: list[PermittedTrajectory]  # Includes BOTH resolved AND right-censored (`outcome_y=None`)!
    universe_timeline: list[UniverseTimelineStep]
    encoded_sources_by_digest: dict[str, np.ndarray]
    total_batches: int
    total_permitted_assertions: int
    unique_admitted_sources: int

    @property
    def oos_resolved(self) -> list[PermittedTrajectory]:
        return [t for t in self.oos_all if t.outcome_kind != "censored"]

    @property
    def oos_censored(self) -> list[PermittedTrajectory]:
        return [t for t in self.oos_all if t.outcome_kind == "censored"]


def _extract_outcome_from_assessment(
    assessment: dict[str, Any],
) -> tuple[str, str, float | None, float | None, tuple[float, ...] | None, Any]:
    support = assessment["support"]
    censoring = assessment.get("censoring", {"kind": "Uncensored"})
    ckind = str(censoring.get("kind", "Uncensored"))
    skind = str(support["kind"])

    if skind == "Conflict":
        return "conflict", "censored", None, None, None, None
    if skind == "Established":
        val = support["value"]
        vkind = str(val["kind"])
        if vkind == "Boolean":
            yv = 1.0 if bool(val["value"]) else 0.0
            return "uncensored", "boolean", yv, yv, None, val
        if vkind == "GradedRational":
            cv = float(parse_exact_rat(val["value"]))
            yv = cv if (0.0 <= cv <= 1.0) else None
            return "uncensored", "graded_rational", yv, cv, None, val
        if vkind == "CashCompletionVector":
            vec = tuple(float(parse_exact_rat(r)) for r in val["values"])
            mean_c = (sum(vec) / len(vec)) if vec else None
            return "uncensored", "cash_vector", None, mean_c, vec, val
        if vkind == "Distribution":
            entries = val["entries"]
            p0 = float(parse_exact_rat(entries[0]["prob"])) if entries else None
            return "uncensored", "distribution", p0, p0, None, val
        return "uncensored", "graded_rational", None, None, None, val
    if ckind == "IntervalCensored":
        return "interval_censored", "censored", None, None, None, None
    return "right_censored", "censored", None, None, None, None


def load_permitted_dataset(
    export_jsonl_path: Path | str,
    encoder: SemanticEncoderLike,
    *,
    selection_cut_next: int,
    validation_cut_next: int | None = None,
    window_end_cut_next: int | None = None,
    d_obs: int = 32,
    d_sem: int = 384,
) -> PermittedDataset:
    """Reconstruct a strictly causal multi-entity `PermittedDataset` from `PermittedTransitionBatch` JSONL."""
    path = Path(export_jsonl_path)
    if validation_cut_next is not None and validation_cut_next >= selection_cut_next:
        raise ValueError(
            f"validation_cut_next ({validation_cut_next}) must strictly precede selection_cut_next ({selection_cut_next})"
        )
    if window_end_cut_next is not None and window_end_cut_next <= selection_cut_next:
        raise ValueError(
            f"window_end_cut_next ({window_end_cut_next}) must strictly follow selection_cut_next ({selection_cut_next})"
        )

    verified_blobs: dict[str, str] = {}
    active_bindings: dict[tuple[str, str, str], str] = {}
    subject_bindings: dict[tuple[str, str], list[tuple[str, str, str]]] = {}

    subj_obs: dict[tuple[str, str], list[np.ndarray]] = {}
    subj_tau: dict[tuple[str, str], list[float]] = {}
    subj_sig: dict[tuple[str, str], list[float]] = {}
    subj_last_inst: dict[tuple[str, str], dict[str, Any] | None] = {}
    last_global_inst: dict[str, Any] | None = None
    subj_last_price: dict[tuple[str, str], float | None] = {}
    subj_last_bid: dict[tuple[str, str], float | None] = {}
    subj_last_ask: dict[tuple[str, str], float | None] = {}
    subj_last_kind: dict[tuple[str, str], str | None] = {}
    subj_s1_count: dict[tuple[str, str], int] = {}
    subj_fills: dict[tuple[str, str], list[RecordedFillRecord]] = {}
    subj_orders: dict[tuple[str, str], list[tuple[int, Fraction, Fraction]]] = {}

    posed_snapshots: dict[int, dict[str, Any]] = {}
    assessments_by_posing: dict[int, list[tuple[dict[str, Any], int]]] = {}
    raw_timeline: list[dict[str, Any]] = []

    running_bridges: list[dict[str, Any]] = []
    info_term: dict[str, Any] = {"kind": "unrestricted"}
    last_cut_next = 0
    last_cut_digest = "0" * 64
    last_permitted_step = 0
    permitted_training_digest = "0" * 64
    total_batches = 0
    total_assertions = 0

    with path.open("r", encoding="utf-8") as fh:
        for line_no, raw_line in enumerate(fh, start=1):
            s = raw_line.strip()
            if not s:
                continue
            batch = json.loads(s)
            total_batches += 1

            tape_cut = batch["tape_cut"]
            cut_next = int(tape_cut["next"])
            cut_digest = str(tape_cut["digest"])
            rec_wall_ns = int(batch.get("record_wall_ns", 0))
            if cut_next < last_cut_next:
                raise ValueError(
                    f"Non-monotonic tape_cut at line {line_no}: {cut_next} < {last_cut_next}"
                )
            perm_step = int(batch["permitted_step"])
            if perm_step < last_permitted_step:
                raise ValueError(
                    f"Non-monotonic permitted_step at line {line_no}: {perm_step} < {last_permitted_step}"
                )
            last_cut_next = cut_next
            last_cut_digest = cut_digest
            last_permitted_step = perm_step
            if "information_term" in batch:
                info_term = batch["information_term"]
            if cut_next <= selection_cut_next:
                permitted_training_digest = str(batch["projection_digest"])

            for blob in batch.get("source_blobs") or []:
                expected_dig = str(blob["payload_digest"])
                utf8_text = str(blob["utf8_text"])
                actual_dig = hashlib.sha256(utf8_text.encode("utf-8")).hexdigest()
                if actual_dig != expected_dig:
                    raise ValueError(
                        f"Source blob SHA-256 mismatch at line {line_no}: expected {expected_dig}, got {actual_dig}"
                    )
                verified_blobs[expected_dig] = utf8_text

            if "clock_bridges" in batch and batch["clock_bridges"] is not None:
                running_bridges = list(batch["clock_bridges"])

            coverage = batch.get("coverage") or {"streams": []}

            batch_start_step = len(raw_timeline)
            for assertion in batch.get("newly_visible") or []:
                total_assertions += 1
                subj = assertion["subject"]
                skey = (str(subj["namespace"]), str(subj["key"]))
                content = assertion["content"]
                ckind = str(content["kind"])

                if ckind == "SourceBindingAdmission":
                    bkey = (
                        str(content["authority"]),
                        str(content["source_key"]),
                        str(content["version_id"]),
                    )
                    pdig = str(content["payload_digest"])
                    active_bindings[bkey] = pdig
                    blist = subject_bindings.setdefault(skey, [])
                    if bkey not in blist:
                        blist.append(bkey)
                elif ckind == "SourceWithdrawal":
                    bkey = (
                        str(content["authority"]),
                        str(content["source_key"]),
                        str(content["version_id"]),
                    )
                    active_bindings.pop(bkey, None)
                    if skey in subject_bindings:
                        subject_bindings[skey] = [b for b in subject_bindings[skey] if b != bkey]
                elif ckind == "ClockBridgeUpdate":
                    running_bridges.append(
                        {
                            "from_domain": content["from_domain"],
                            "to_domain": content["to_domain"],
                            "min_offset_ns": int(content["min_offset_ns"]),
                            "max_offset_ns": int(content["max_offset_ns"]),
                        }
                    )
                elif ckind == "SystemOneReply":
                    subj_s1_count[skey] = subj_s1_count.get(skey, 0) + 1
                elif ckind == "OrderEvent":
                    req_q = parse_exact_rat(content["requested_qty"])
                    rem_q = parse_exact_rat(content["remaining_qty"])
                    subj_orders.setdefault(skey, []).append((cut_next, req_q, rem_q))
                elif ckind == "FillPosting":
                    subj_fills.setdefault(skey, []).append(
                        RecordedFillRecord(
                            account_key=str(content["account_key"]),
                            client_order_id=str(content["client_order_id"]),
                            fill_id=str(content["fill_id"]),
                            instrument_id=str(content["instrument_id"]),
                            side=str(content["side"]),
                            fill_price=parse_exact_rat(content["fill_price"]),
                            fill_qty=parse_exact_rat(content["fill_qty"]),
                            fee_charged=parse_exact_rat(content["fee_charged"]),
                            balance_delta=parse_exact_rat(content["balance_delta"]),
                            currency=str(content["currency"]),
                            tape_cut_next=cut_next,
                        )
                    )

                obs_vec, price_hint = encode_permitted_assertion(assertion, coverage, d_obs=d_obs)
                curr_inst = assertion.get("permitted_source_instant")
                prev_inst = subj_last_inst.get(skey)
                tau, sigma_dt = elapsed_tau_and_sigma(prev_inst, curr_inst, running_bridges)
                tau_g, _ = elapsed_tau_and_sigma(last_global_inst, curr_inst, running_bridges)
                subj_obs.setdefault(skey, []).append(obs_vec)
                subj_tau.setdefault(skey, []).append(tau)
                subj_sig.setdefault(skey, []).append(sigma_dt)
                if curr_inst is not None:
                    subj_last_inst[skey] = curr_inst
                    last_global_inst = curr_inst
                if price_hint is not None:
                    subj_last_price[skey] = price_hint
                subj_last_kind[skey] = ckind
                if ckind == "OrderBookSnapshot":
                    bids = content.get("bids") or []
                    asks = content.get("asks") or []
                    subj_last_bid[skey] = float(parse_exact_rat(bids[0][0])) if bids else None
                    subj_last_ask[skey] = float(parse_exact_rat(asks[0][0])) if asks else None
                elif ckind == "TradePrint":
                    subj_last_bid[skey] = None
                    subj_last_ask[skey] = None

                active_pdigs = tuple(
                    active_bindings[bk]
                    for bk in subject_bindings.get(skey, ())
                    if bk in active_bindings
                )
                raw_timeline.append(
                    {
                        "tape_cut_next": cut_next,
                        "subject_key": skey,
                        "obs_vec": obs_vec,
                        "tau": tau,
                        "sigma_dt": sigma_dt,
                        "tau_g": tau_g,
                        "price_hint": price_hint,
                        "admitted_payload_digests": active_pdigs,
                        "issued_posing_ids": [],
                    }
                )

            posings_in_batch = {int(p["posing_id"]): p for p in (batch.get("new_posings") or [])}
            batch_iss_pids: list[int] = []
            for iss in batch.get("new_issuances") or []:
                pid = int(iss["posing_id"])
                if pid in posed_snapshots:
                    raise ValueError(f"Duplicate PosingIssuance for posing_id {pid}")
                posing = posings_in_batch.get(pid)
                if posing is None:
                    raise ValueError(
                        f"PosingIssuance {pid} at line {line_no} missing matching Posing in batch"
                    )
                iss_cut = iss["issued_cut"]
                p_cut = posing["input_cut"]
                if int(iss_cut["next"]) != int(p_cut["next"]) or str(iss_cut["digest"]) != str(
                    p_cut["digest"]
                ):
                    raise ValueError(
                        f"PosingIssuance {pid} cut {iss_cut} != posing.input_cut {p_cut} (backdating forbidden!)"
                    )
                if int(iss_cut["next"]) != cut_next:
                    raise ValueError(
                        f"PosingIssuance {pid} cut {iss_cut['next']} != batch tape_cut {cut_next}"
                    )
                iss_wall = int(iss["issued_wall_ns"])
                last_obs_wall = (
                    int(iss["last_observation_wall_ns"])
                    if iss.get("last_observation_wall_ns") is not None
                    else None
                )
                if last_obs_wall is not None and last_obs_wall > iss_wall:
                    raise ValueError(
                        f"PosingIssuance {pid} last_observation_wall_ns ({last_obs_wall}) > issued_wall_ns ({iss_wall})"
                    )
                obs_age = (iss_wall - last_obs_wall) if last_obs_wall is not None else None

                subjs = posing.get("subjects") or []
                if not subjs:
                    raise ValueError(f"Posing {pid} has empty subjects list")
                primary = subjs[0]
                skey = (str(primary["namespace"]), str(primary["key"]))

                obs_list = list(subj_obs.get(skey) or [])
                tau_list = list(subj_tau.get(skey) or [])
                sig_list = list(subj_sig.get(skey) or [])
                active_pdigs = tuple(
                    active_bindings[bk]
                    for bk in subject_bindings.get(skey, ())
                    if bk in active_bindings
                )
                posed_snapshots[pid] = {
                    "posing": posing,
                    "skey": skey,
                    "issued_cut_next": int(iss_cut["next"]),
                    "issued_cut_digest": str(iss_cut["digest"]),
                    "issued_permitted_step": int(iss["issued_permitted_step"]),
                    "issued_wall_ns": iss_wall,
                    "last_observation_wall_ns": last_obs_wall,
                    "observation_age_ns": obs_age,
                    "obs_list": obs_list,
                    "tau_list": tau_list,
                    "sig_list": sig_list,
                    "last_price_hint": subj_last_price.get(skey),
                    "last_bid": subj_last_bid.get(skey),
                    "last_ask": subj_last_ask.get(skey),
                    "last_content_kind": subj_last_kind.get(skey),
                    "source_payload_digests": active_pdigs,
                    "system_one_reply_count": subj_s1_count.get(skey, 0),
                    "acquisition_cost_usd": float(posing.get("acquisition_cost_usd", 0.0)),
                }
                batch_iss_pids.append(pid)

            if batch_iss_pids:
                if len(raw_timeline) > batch_start_step:
                    raw_timeline[-1]["issued_posing_ids"].extend(batch_iss_pids)
                else:
                    # Minute-one posing issued on a cut with zero assertions in that batch!
                    first_skey = posed_snapshots[batch_iss_pids[0]]["skey"]
                    raw_timeline.append(
                        {
                            "tape_cut_next": cut_next,
                            "subject_key": first_skey,
                            "obs_vec": np.zeros((d_obs,), dtype=np.float32),
                            "tau": 0.0,
                            "sigma_dt": 0.0,
                            "tau_g": 0.0,
                            "price_hint": None,
                            "admitted_payload_digests": posed_snapshots[batch_iss_pids[0]][
                                "source_payload_digests"
                            ],
                            "issued_posing_ids": list(batch_iss_pids),
                        }
                    )

            for assmt in batch.get("assessments") or []:
                pid = int(assmt["posing_id"])
                eval_next = int(assmt["evaluation_cut"]["next"])
                if eval_next > cut_next:
                    raise ValueError(
                        f"Assessment for posing {pid} has evaluation_cut {eval_next} > batch tape_cut {cut_next}"
                    )
                assessments_by_posing.setdefault(pid, []).append((assmt, rec_wall_ns))

    all_texts = list(verified_blobs.values())
    encoded_by_digest = encoder.encode_many_texts(all_texts) if all_texts else {}

    universe_timeline = [
        UniverseTimelineStep(
            tape_cut_next=int(step["tape_cut_next"]),
            subject_key=step["subject_key"],
            obs_vec=step["obs_vec"],
            tau=float(step["tau"]),
            sigma_dt=float(step["sigma_dt"]),
            tau_g=float(step["tau_g"]),
            price_hint=step["price_hint"],
            admitted_payload_digests=tuple(step["admitted_payload_digests"]),
            issued_posing_ids=tuple(step["issued_posing_ids"]),
        )
        for step in raw_timeline
    ]

    prior_train: list[PermittedTrajectory] = []
    prior_val: list[PermittedTrajectory] = []
    oos_all: list[PermittedTrajectory] = []

    for pid in sorted(posed_snapshots.keys()):
        snap = posed_snapshots[pid]
        iss_next = int(snap["issued_cut_next"])
        if window_end_cut_next is not None and iss_next >= window_end_cut_next:
            continue

        if iss_next < selection_cut_next:
            role = "PriorToSelectionCut"
            visible_assmts = [
                (a, w_ns)
                for (a, w_ns) in assessments_by_posing.get(pid, [])
                if int(a["evaluation_cut"]["next"]) <= selection_cut_next
            ]
        else:
            role = "OutOfSampleFromSelectionCut"
            visible_assmts = list(assessments_by_posing.get(pid, []))

        visible_assmts.sort(key=lambda pair: int(pair[0]["evaluation_cut"]["next"]))
        if visible_assmts:
            latest, latest_wall_ns = visible_assmts[-1]
            eval_cut_next: int | None = int(latest["evaluation_cut"]["next"])
            assmt_wall_ns: int | None = int(latest_wall_ns) if latest_wall_ns > 0 else None
            (
                censoring_status,
                outcome_kind,
                outcome_y,
                outcome_cash,
                outcome_cash_vec,
                outcome_val,
            ) = _extract_outcome_from_assessment(latest)
        else:
            eval_cut_next = None
            assmt_wall_ns = None
            censoring_status = "right_censored"
            outcome_kind = "censored"
            outcome_y = None
            outcome_cash = None
            outcome_cash_vec = None
            outcome_val = None

        block_parts: list[np.ndarray] = []
        t_digests: list[str] = []
        for pdig in snap["source_payload_digests"]:
            blk = encoded_by_digest.get(pdig)
            if blk is not None:
                block_parts.append(blk)
                out_dig = compute_blocks_digest(blk)
                t_digests.append(compute_transform_digest(encoder.encoder_digest, pdig, out_dig))

        if block_parts:
            sem_blocks = np.concatenate(block_parts, axis=0).astype(np.float32)
            has_text = True
        else:
            sem_blocks = np.zeros((1, d_sem), dtype=np.float32)
            has_text = False

        obs_list = snap["obs_list"]
        if obs_list:
            obs_arr = np.stack(obs_list, axis=0).astype(np.float32)
            tau_arr = np.array(snap["tau_list"], dtype=np.float32).reshape(-1, 1)
            sig_arr = np.array(snap["sig_list"], dtype=np.float32).reshape(-1, 1)
        else:
            obs_arr = np.zeros((0, d_obs), dtype=np.float32)
            tau_arr = np.zeros((0, 1), dtype=np.float32)
            sig_arr = np.zeros((0, 1), dtype=np.float32)

        posing = snap["posing"]
        skey = snap["skey"]
        # Respect selection_cut on fills/orders for PriorToSelectionCut posings too!
        fill_upper_cut = selection_cut_next if role == "PriorToSelectionCut" else (10**18)
        fills_for_posing = tuple(
            f
            for f in subj_fills.get(skey, [])
            if iss_next <= f.tape_cut_next <= fill_upper_cut
        )
        orders_for_posing = [
            (req_q, rem_q)
            for (c_n, req_q, rem_q) in subj_orders.get(skey, [])
            if iss_next <= c_n <= fill_upper_cut and req_q > 0
        ]

        funded_net_cash: float | None = (
            float(sum((f.balance_delta for f in fills_for_posing), Fraction(0, 1)))
            if fills_for_posing
            else None
        )
        occ_secs: float | None = (
            float(assmt_wall_ns - int(snap["issued_wall_ns"])) / 1e9
            if (assmt_wall_ns is not None and assmt_wall_ns > int(snap["issued_wall_ns"]))
            else None
        )
        funded_vel: float | None = (
            (funded_net_cash / (occ_secs / 3600.0))
            if (funded_net_cash is not None and occ_secs is not None and occ_secs > 0.0)
            else None
        )
        incomp_ratio: float | None = (
            float(sum((rem_q / req_q for req_q, rem_q in orders_for_posing), Fraction(0, 1)))
            / len(orders_for_posing)
            if orders_for_posing
            else None
        )

        traj = PermittedTrajectory(
            posing_id=pid,
            query_id=str(posing["query_id"]),
            subject_namespace=skey[0],
            subject_key=skey[1],
            event_cluster=str(posing.get("event_cluster") or f"{skey[0]}:{skey[1]}"),
            causal_role=role,
            issued_cut_next=iss_next,
            issued_cut_digest=str(snap["issued_cut_digest"]),
            issued_permitted_step=int(snap["issued_permitted_step"]),
            issued_wall_ns=int(snap["issued_wall_ns"]),
            last_observation_wall_ns=snap["last_observation_wall_ns"],
            observation_age_ns=snap["observation_age_ns"],
            assessment_evaluation_cut_next=eval_cut_next,
            assessment_wall_ns=assmt_wall_ns,
            censoring_status=censoring_status,
            outcome_kind=outcome_kind,
            outcome_y=outcome_y,
            outcome_cash=outcome_cash,
            outcome_cash_vec=outcome_cash_vec,
            outcome_value=outcome_val,
            semantic_blocks=sem_blocks,
            has_admitted_source_text=has_text,
            source_payload_digests=tuple(snap["source_payload_digests"]),
            transform_digests=tuple(t_digests),
            obs_seq=obs_arr,
            tau_seq=tau_arr,
            sigma_dt_seq=sig_arr,
            last_price_hint=snap["last_price_hint"],
            last_bid=snap["last_bid"],
            last_ask=snap["last_ask"],
            last_content_kind=snap["last_content_kind"],
            recorded_fills=fills_for_posing,
            funded_net_cash=funded_net_cash,
            capital_occupancy_secs=occ_secs,
            funded_capital_velocity=funded_vel,
            incomplete_fill_ratio=incomp_ratio,
            acquisition_cost_usd=float(snap["acquisition_cost_usd"]),
            system_one_reply_count=int(snap["system_one_reply_count"]),
        )

        if role == "OutOfSampleFromSelectionCut":
            oos_all.append(traj)
        else:
            if traj.outcome_kind != "censored":
                if validation_cut_next is not None and iss_next >= validation_cut_next:
                    prior_val.append(traj)
                else:
                    prior_train.append(traj)

    return PermittedDataset(
        export_path=str(path),
        information_term=info_term,
        permitted_training_digest=permitted_training_digest,
        final_tape_cut_next=last_cut_next,
        final_tape_cut_digest=last_cut_digest,
        final_permitted_step=last_permitted_step,
        selection_cut_next=selection_cut_next,
        validation_cut_next=validation_cut_next,
        window_end_cut_next=window_end_cut_next,
        prior_train=prior_train,
        prior_val=prior_val,
        oos_all=oos_all,
        universe_timeline=universe_timeline,
        encoded_sources_by_digest=encoded_by_digest,
        total_batches=total_batches,
        total_permitted_assertions=total_assertions,
        unique_admitted_sources=len(verified_blobs),
    )
