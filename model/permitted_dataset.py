"""Single-source offline loader consuming strictly `PermittedTransitionBatch` JSONL exported by
`rust/dataset/src/export.rs` (`PermittedTransitionBatch::to_jsonl_line`).

Canonical `semarb-zstar-v3` invariants (`docs/CENTRE_CANONICAL_ARCHITECTURE.md`):
1. **ZERO `d_obs = 32` overloaded feature tables:** Every assertion is decoded losslessly into a
   [`TypedIngressItem`] matching `rust/latent/src/engine.rs::encode_assertion_embedding` bit-for-bit:
   - `"book"` (`[L, 5]`): unbounded-depth L2 `OrderBookSnapshot`, `OrderBookLevel`, `TradePrint`;
   - `"s1"` (`[K, 4]`): SHA-256-verified, canonical `S1RPLY01`-decoded `SystemOneReply` probability
     grid + `abstention_mass` (or `Scalar(Distribution)`);
   - `"cash"` (`[N, 3]`): arbitrary-arity graded `CashCompletion` / `CashCompletionVector`;
   - `"exec"` (`[8]`): `AccountStatement`, `OrderEvent`, `FillPosting`;
   - `"ref"` (`[10]`): `ReferenceQuote`, `Scalar`, trivalent `Settlement`, `CoverageUpdate`,
     `ClockBridgeUpdate`, governance/lifecycle events;
   - `prov_vec` (`[8]`): orthogonal `AssertionForce`, `ProvenanceStratum`, and active coverage.
2. **General continuous `last_quoted_mid: float | None` in `R`** (never restricted to `[0, 1]`).
3. **Full Cross-Entity Universe Timeline (`UniverseTimelineStep`):** Carries chronological
   source admissions, chronological source withdrawals (`active_source_digests` updated in-step!),
   subject transitions, and posing issuances across ALL co-active venues & sources.
4. **Cut-authenticated causal roles (`DecisionPopulation`):** Zero arbitrary split thresholds;
   retains ALL right-censored OOS rows (`outcome_y=None`, `censoring_status="right_censored"`).
"""
from __future__ import annotations

import hashlib
import heapq
import json
import math
import struct
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Protocol

import numpy as np

from model.semantic_blocks import compute_blocks_digest, compute_transform_digest

CANONICAL_S1_MAGIC = b"S1RPLY01"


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


def decode_s1rply01_payload(payload_bytes: bytes) -> tuple[list[Fraction], Fraction]:
    """Exact mirror of `rust/reading/src/client.rs::RecordedModelReply::decode_canonical_payload`!"""
    if len(payload_bytes) < 16 or payload_bytes[:8] != CANONICAL_S1_MAGIC:
        raise ValueError("SystemOneReply payload missing canonical S1RPLY01 header")
    (count,) = struct.unpack_from("<Q", payload_bytes, 8)
    expected_len = 16 + (count + 1) * 32
    if len(payload_bytes) != expected_len:
        raise ValueError(
            f"SystemOneReply payload length {len(payload_bytes)} != expected {expected_len}"
        )

    def _read_rat(offset: int) -> Fraction:
        num = int.from_bytes(payload_bytes[offset : offset + 16], byteorder="little", signed=True)
        den = int.from_bytes(
            payload_bytes[offset + 16 : offset + 32], byteorder="little", signed=False
        )
        if den <= 0:
            raise ValueError(f"Invalid S1RPLY01 rational denominator: {den}")
        return Fraction(num, den)

    grid = [_read_rat(16 + i * 32) for i in range(count)]
    abstention = _read_rat(16 + count * 32)
    return grid, abstention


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
    """Exact mirror of `rust/latent/src/engine.rs::elapsed_tau_and_sigma`!"""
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


@dataclass(frozen=True)
class TypedIngressItem:
    """Lossless orthogonal typed ingress matching `rust/latent/src/engine.rs::encode_assertion_embedding`!"""

    family: str  # "book" | "s1" | "cash" | "exec" | "ref"
    tokens: np.ndarray  # float32: [L, 6] | [K, 4] | [N, 3] | [8] | [10]
    prov_vec: np.ndarray  # float32: [8]
    quoted_mid: float | None


def extract_typed_ingress(
    assertion: dict[str, Any],
    coverage: dict[str, Any],
    *,
    prev_quoted_mid: float | None = None,
) -> TypedIngressItem:
    """Exact mirror of `rust/latent/src/engine.rs::encode_assertion_embedding` (ZERO `d_obs=32` packing!)."""
    content = assertion["content"]
    kind = str(content["kind"])
    quoted_mid: float | None = None

    if kind == "OrderBookSnapshot":
        bids = content.get("bids") or []
        asks = content.get("asks") or []
        best_bid = float(parse_exact_rat(bids[0][0])) if bids else None
        best_ask = float(parse_exact_rat(asks[0][0])) if asks else None
        if best_bid is not None and best_ask is not None:
            quoted_mid = 0.5 * (best_bid + best_ask)
        elif best_bid is not None:
            quoted_mid = best_bid
        elif best_ask is not None:
            quoted_mid = best_ask
        if prev_quoted_mid is not None and math.isfinite(prev_quoted_mid):
            anchor = float(prev_quoted_mid)
        elif quoted_mid is not None and math.isfinite(quoted_mid):
            anchor = float(quoted_mid)
        else:
            anchor = 0.0
        rows: list[list[float]] = []
        for rank, lvl in enumerate(bids):
            pf = float(parse_exact_rat(lvl[0]))
            sf = max(0.0, float(parse_exact_rat(lvl[1])))
            rows.append([1.0, math.asinh(pf), math.asinh(pf - anchor), math.log1p(sf), math.log1p(rank), 0.0])
        for rank, lvl in enumerate(asks):
            pf = float(parse_exact_rat(lvl[0]))
            sf = max(0.0, float(parse_exact_rat(lvl[1])))
            rows.append([-1.0, math.asinh(pf), math.asinh(pf - anchor), math.log1p(sf), math.log1p(rank), 0.0])
        if not rows:
            rows.append([0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
        family = "book"
        tokens = np.array(rows, dtype=np.float32)
    elif kind == "OrderBookLevel":
        side = str(content["side"])
        if side == "Bid":
            side_sign = 1.0
        elif side == "Ask":
            side_sign = -1.0
        else:
            raise ValueError(f"OrderBookLevel expects typed BookSide 'Bid' | 'Ask', got {side!r}")
        pf = float(parse_exact_rat(content["price"]))
        sf = max(0.0, float(parse_exact_rat(content["size"])))
        anchor = float(prev_quoted_mid) if (prev_quoted_mid is not None and math.isfinite(prev_quoted_mid)) else pf
        quoted_mid = pf
        family = "book"
        tokens = np.array(
            [[side_sign, math.asinh(pf), math.asinh(pf - anchor), math.log1p(sf), 0.0, 0.0]],
            dtype=np.float32,
        )
    elif kind == "TradePrint":
        pf = float(parse_exact_rat(content["price"]))
        sf = max(0.0, float(parse_exact_rat(content["size"])))
        agg = content.get("aggressor_side")
        if agg == "Buy":
            side_sign = 1.0
        elif agg == "Sell":
            side_sign = -1.0
        elif agg is None:
            side_sign = 0.0
        else:
            raise ValueError(
                f"TradePrint expects typed TradeSide 'Buy' | 'Sell' | None, got {agg!r}"
            )
        anchor = float(prev_quoted_mid) if (prev_quoted_mid is not None and math.isfinite(prev_quoted_mid)) else pf
        quoted_mid = pf
        family = "book"
        tokens = np.array(
            [[side_sign, math.asinh(pf), math.asinh(pf - anchor), math.log1p(sf), 0.0, 1.0]],
            dtype=np.float32,
        )
    elif kind == "SystemOneReply":
        if "payload_bytes_hex" not in content:
            raise ValueError("SystemOneReply requires lossless payload_bytes_hex for S1RPLY01 decoding")
        raw_bytes = bytes.fromhex(str(content["payload_bytes_hex"]))
        expected_dig = str(content["reply_digest"])
        actual_dig = hashlib.sha256(raw_bytes).hexdigest()
        if actual_dig != expected_dig:
            raise ValueError(
                f"SystemOneReply payload SHA-256 mismatch: expected {expected_dig}, got {actual_dig}"
            )
        grid, abst_rat = decode_s1rply01_payload(raw_bytes)
        abst = max(0.0, float(abst_rat))
        k_log = math.log1p(len(grid))
        s1_rows: list[list[float]] = []
        for p_rat in grid:
            pf = max(0.0, float(p_rat))
            ent = (-pf * math.log(pf)) if pf > 0.0 else 0.0
            s1_rows.append([pf, ent, abst, k_log])
        if not s1_rows:
            s1_rows.append([0.0, 0.0, abst, 0.0])
        family = "s1"
        tokens = np.array(s1_rows, dtype=np.float32)
    elif kind == "Scalar" and str(content["value"]["kind"]) == "Distribution":
        entries = content["value"]["entries"]
        k_log = math.log1p(len(entries))
        s1_rows = []
        for idx, ent_obj in enumerate(entries):
            pf = max(0.0, float(parse_exact_rat(ent_obj["prob"])))
            if idx == 0:
                quoted_mid = pf
            ent = (-pf * math.log(pf)) if pf > 0.0 else 0.0
            s1_rows.append([pf, ent, 0.0, k_log])
        if not s1_rows:
            s1_rows.append([0.0, 0.0, 0.0, 0.0])
        family = "s1"
        tokens = np.array(s1_rows, dtype=np.float32)
    elif kind == "CashCompletion" or (
        kind == "Scalar" and str(content["value"]["kind"]) == "CashCompletionVector"
    ):
        raw_vals = (
            content["payout_vector"]
            if kind == "CashCompletion"
            else content["value"]["values"]
        )
        floats = [float(parse_exact_rat(r)) for r in raw_vals]
        if floats:
            mean_v = sum(floats) / len(floats)
            n_log = math.log1p(len(floats))
            c_rows = [[math.asinh(vf), math.asinh(vf - mean_v), n_log] for vf in floats]
        else:
            c_rows = [[0.0, 0.0, 0.0]]
        family = "cash"
        tokens = np.array(c_rows, dtype=np.float32)
    elif kind == "AccountStatement":
        fc = float(parse_exact_rat(content["free_cash"]))
        rc = float(parse_exact_rat(content["reserved_cash"]))
        tot = max(0.0, fc) + max(0.0, rc)
        free_ratio = (max(0.0, fc) / tot) if tot > 0.0 else 0.0
        family = "exec"
        tokens = np.array(
            [1.0, 0.0, 0.0, math.asinh(fc), math.asinh(rc), free_ratio, 0.0, 0.0],
            dtype=np.float32,
        )
    elif kind == "OrderEvent":
        lp = float(parse_exact_rat(content["limit_price"]))
        rq = max(0.0, float(parse_exact_rat(content["requested_qty"])))
        fq = max(0.0, float(parse_exact_rat(content["filled_qty"])))
        rem = max(0.0, float(parse_exact_rat(content["remaining_qty"])))
        fill_ratio = (fq / rq) if rq > 0.0 else 0.0
        rem_ratio = (rem / rq) if rq > 0.0 else 0.0
        family = "exec"
        tokens = np.array(
            [0.0, 1.0, 0.0, math.asinh(lp), math.log1p(rq), fill_ratio, rem_ratio, math.log1p(fq)],
            dtype=np.float32,
        )
    elif kind == "FillPosting":
        fp = float(parse_exact_rat(content["fill_price"]))
        fq = max(0.0, float(parse_exact_rat(content["fill_qty"])))
        fee = float(parse_exact_rat(content["fee_charged"]))
        bd = float(parse_exact_rat(content["balance_delta"]))
        notional = abs(fp) * fq
        fee_rate = (fee / notional) if notional > 0.0 else 0.0
        family = "exec"
        tokens = np.array(
            [
                0.0,
                0.0,
                1.0,
                math.asinh(fp),
                math.log1p(fq),
                math.asinh(fee),
                math.asinh(fee_rate),
                math.asinh(bd),
            ],
            dtype=np.float32,
        )
    elif kind == "Scalar":
        val = content["value"]
        vkind = str(val["kind"])
        if vkind == "Boolean":
            v = 1.0 if bool(val["value"]) else 0.0
            quoted_mid = v
            vec = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, v, 1.0, 0.0, 0.0]
        elif vkind == "GradedRational":
            vf = float(parse_exact_rat(val["value"]))
            quoted_mid = vf
            vec = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, math.asinh(vf), 0.0, 0.0, 0.0]
        elif vkind == "Instant":
            vec = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0]
        elif vkind == "Symbol":
            vec = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, math.log1p(len(str(val["token"])))]
        else:
            raise ValueError(f"Unknown Scalar AnswerValue kind: {vkind!r}")
        family = "ref"
        tokens = np.array(vec, dtype=np.float32)
    elif kind == "Settlement":
        pf = float(parse_exact_rat(content["payout"]))
        prelim = content.get("is_preliminary")
        prelim_v = 1.0 if prelim is False else (-1.0 if prelim is True else 0.0)
        quoted_mid = pf
        family = "ref"
        tokens = np.array(
            [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, math.asinh(pf), 0.0, prelim_v, 0.0], dtype=np.float32
        )
    elif kind == "ReferenceQuote":
        vf = float(parse_exact_rat(content["value"]))
        if prev_quoted_mid is not None and math.isfinite(prev_quoted_mid):
            dv = vf - float(prev_quoted_mid)
            rel = (dv / abs(float(prev_quoted_mid))) if abs(float(prev_quoted_mid)) > 0.0 else 0.0
            innov_asinh = math.asinh(dv)
            rel_asinh = math.asinh(rel)
            has_prev = 1.0
        else:
            innov_asinh = 0.0
            rel_asinh = 0.0
            has_prev = 0.0
        quoted_mid = vf
        family = "ref"
        tokens = np.array(
            [0.0, 0.0, 1.0, 0.0, 0.0, 0.0, math.asinh(vf), innov_asinh, rel_asinh, has_prev],
            dtype=np.float32,
        )
    elif kind == "CoverageUpdate":
        ckpt = content["checkpoint"]
        whole = 1.0 if bool(ckpt["licenses_whole"]) else -1.0
        breaks = math.log1p(int(ckpt["breaks"]))
        family = "ref"
        tokens = np.array(
            [0.0, 0.0, 0.0, 1.0, 0.0, 0.0, whole, breaks, 0.0, 0.0], dtype=np.float32
        )
    elif kind == "ClockBridgeUpdate":
        width_s = max(
            0.0, float(int(content["max_offset_ns"]) - int(content["min_offset_ns"])) / 1e9
        )
        family = "ref"
        tokens = np.array(
            [0.0, 0.0, 0.0, 0.0, 1.0, 0.0, math.log1p(width_s), 0.0, 0.0, 0.0], dtype=np.float32
        )
    elif kind == "Trigger":
        family = "ref"
        tokens = np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.25, 0.0, 0.0, 0.0], dtype=np.float32)
    elif kind == "StructuredSchema":
        raw_len = int(content.get("canonical_bytes_len", 0))
        family = "ref"
        tokens = np.array(
            [0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.5, math.log1p(raw_len), 0.0, 0.0], dtype=np.float32
        )
    elif kind == "SourceBindingAdmission":
        family = "ref"
        tokens = np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 0.0], dtype=np.float32)
    elif kind == "SourceWithdrawal":
        family = "ref"
        tokens = np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0, -1.0, 0.0, 0.0, 0.0], dtype=np.float32)
    elif kind == "LawFamilyAtomBound":
        p = float(parse_exact_rat(content["max_prob_in_admitted_family"]))
        family = "ref"
        tokens = np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0, p, 1.0, 0.0, 0.0], dtype=np.float32)
    elif kind == "ExactCoreVerdict":
        w_vec = content.get("witness_payout_vector") or []
        if w_vec:
            floats = [float(parse_exact_rat(r)) for r in w_vec]
        else:
            floats = []
            if content.get("verified_lower_bound") is not None:
                floats.append(float(parse_exact_rat(content["verified_lower_bound"])))
            if content.get("verified_upper_bound") is not None:
                floats.append(float(parse_exact_rat(content["verified_upper_bound"])))
        if floats:
            mean_v = sum(floats) / len(floats)
            n_log = math.log1p(len(floats))
            c_rows = [[math.asinh(vf), math.asinh(vf - mean_v), n_log] for vf in floats]
        else:
            c_rows = [[0.0, 0.0, 0.0]]
        family = "cash"
        tokens = np.array(c_rows, dtype=np.float32)
    elif kind in ("WeightActivationAuthorization", "TransformAttestation", "ForecastIssuance"):
        family = "ref"
        tokens = np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0], dtype=np.float32)
    else:
        raise ValueError(f"Unknown AssertionContent kind: {kind!r}")

    # Orthogonal Provenance, Force, Stratum & Coverage FiLM vector `[8]`:
    prov = np.zeros((8,), dtype=np.float32)
    force = str(assertion["force"])
    if force == "Constitutive":
        prov[0] = 1.0
    elif force == "Reportive":
        prov[0] = -1.0
    else:
        raise ValueError(f"Unknown AssertionForce: {force!r}")

    stratum = str(assertion["stratum"])
    if stratum == "RecordObs":
        prov[1] = 1.0
    elif stratum == "CorpusDecl":
        prov[2] = 1.0
    elif stratum == "DefEq":
        prov[3] = 1.0
    elif stratum == "NormConseq":
        prov[4] = 1.0
    elif stratum == "QueryHyp":
        raise ValueError("QueryHyp assertion is forbidden in permitted dataset stream")
    else:
        raise ValueError(f"Unknown ProvenanceStratum: {stratum!r}")

    streams = coverage.get("streams") or []
    n_streams = len(streams)
    if n_streams > 0:
        attested = sum(1 for s in streams if bool(s.get("has_attested_basis")))
        whole_ckpts = sum(
            1
            for s in streams
            if any(bool(c.get("licenses_whole")) for c in (s.get("licensed_checkpoints") or []))
        )
        prov[5] = np.float32(attested / n_streams)
        prov[6] = np.float32(whole_ckpts / n_streams)
        prov[7] = np.float32(math.log1p(n_streams))

    return TypedIngressItem(family=family, tokens=tokens, prov_vec=prov, quoted_mid=quoted_mid)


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
class RecordedExactVerdict:
    """Actual taped constitutive `AssertionContent::ExactCoreVerdict` (Established bracket OR
    Refuted counterexample witness world) feeding CEGIS supervision directly!"""

    proposal_digest: str
    scope_id: str
    established: bool
    verified_lower_bound: float | None
    verified_upper_bound: float | None
    witness_world_id: str | None
    witness_payout_vector: tuple[float, ...]
    tape_cut_next: int


@dataclass(frozen=True)
class UniverseTimelineStep:
    """One chronological cross-entity permitted transition step across the WHOLE active universe!"""

    tape_cut_next: int
    subject_key: tuple[str, str]
    ingress: TypedIngressItem | None
    tau: float
    sigma_dt: float
    tau_g: float
    subject_source_digests: tuple[str, ...]
    universe_active_source_digests: tuple[str, ...]
    issued_posing_ids: tuple[int, ...]


@dataclass(frozen=True)
class PermittedTrajectory:
    """One cut-authenticated causal trajectory reconstructed strictly from `PermittedTransitionBatch`es."""

    posing_id: int
    query_id: str
    subject_namespace: str
    subject_key: str
    all_subject_keys: tuple[tuple[str, str], ...]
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
    outcome_kind: str  # "boolean" | "graded_rational" | "cash_vector" | "distribution" | "instant" | "censored"
    outcome_y: float | None
    outcome_cash: float | None
    outcome_cash_vec: tuple[float, ...] | None
    outcome_dist_labels: tuple[str, ...] | None
    outcome_dist_probs: tuple[float, ...] | None
    outcome_value: Any
    semantic_blocks: np.ndarray  # `[K_i, d_sem]` variable-length float32 (zero `max_blocks` cap!)
    has_admitted_source_text: bool
    source_payload_digests: tuple[str, ...]
    transform_digests: tuple[str, ...]
    last_quoted_mid: float | None  # General continuous quoted price in `R`!
    all_subject_quoted_mids: tuple[float | None, ...]
    last_bid: float | None
    last_ask: float | None
    last_content_kind: str | None
    recorded_fills: tuple[RecordedFillRecord, ...]
    recorded_verdicts: tuple[RecordedExactVerdict, ...]
    funded_net_cash: float | None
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
    oos_all: list[PermittedTrajectory]
    universe_timeline: list[UniverseTimelineStep]
    encoded_sources_by_digest: dict[str, np.ndarray]
    encoded_labels_by_text: dict[str, np.ndarray]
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
) -> tuple[
    str,
    str,
    float | None,
    float | None,
    tuple[float, ...] | None,
    tuple[str, ...] | None,
    tuple[float, ...] | None,
    Any,
]:
    support = assessment["support"]
    censoring = assessment.get("censoring", {"kind": "Uncensored"})
    ckind = str(censoring.get("kind", "Uncensored"))
    skind = str(support["kind"])

    if skind == "Conflict":
        return "conflict", "censored", None, None, None, None, None, None
    if skind == "Established":
        val = support["value"]
        vkind = str(val["kind"])
        if vkind == "Boolean":
            yv = 1.0 if bool(val["value"]) else 0.0
            return (
                "uncensored",
                "boolean",
                yv,
                yv,
                None,
                ("Event resolves true / positive payout", "Event resolves false / zero payout"),
                (yv, 1.0 - yv),
                val,
            )
        if vkind == "GradedRational":
            cv = float(parse_exact_rat(val["value"]))
            yv = cv if (0.0 <= cv <= 1.0) else None
            return "uncensored", "graded_rational", yv, cv, None, None, None, val
        if vkind == "CashCompletionVector":
            vec = tuple(float(parse_exact_rat(r)) for r in val["values"])
            mean_c = (sum(vec) / len(vec)) if vec else None
            return "uncensored", "cash_vector", None, mean_c, vec, None, None, val
        if vkind == "Distribution":
            entries = val["entries"]
            labels = tuple(str(e["label"]) for e in entries)
            probs = tuple(float(parse_exact_rat(e["prob"])) for e in entries)
            p0 = probs[0] if probs else None
            return "uncensored", "distribution", p0, p0, None, labels, probs, val
        if vkind == "Instant":
            return "uncensored", "instant", None, None, None, None, None, val
        return "uncensored", "graded_rational", None, None, None, None, None, val
    if ckind == "IntervalCensored":
        return "interval_censored", "censored", None, None, None, None, None, None
    return "right_censored", "censored", None, None, None, None, None, None


def load_permitted_dataset(
    export_jsonl_path: Path | str,
    encoder: SemanticEncoderLike,
    *,
    selection_cut_next: int,
    validation_cut_next: int | None = None,
    window_end_cut_next: int | None = None,
    d_sem: int = 384,
) -> PermittedDataset:
    """Reconstruct a strictly causal multi-entity `PermittedDataset` from Rust `export.rs` JSONL."""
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

    subj_last_inst: dict[tuple[str, str], dict[str, Any] | None] = {}
    last_global_inst: dict[str, Any] | None = None
    subj_last_mid: dict[tuple[str, str], float | None] = {}
    subj_last_bid: dict[tuple[str, str], float | None] = {}
    subj_last_ask: dict[tuple[str, str], float | None] = {}
    subj_last_kind: dict[tuple[str, str], str | None] = {}
    subj_s1_count: dict[tuple[str, str], int] = {}
    subj_fills: dict[tuple[str, str], list[RecordedFillRecord]] = {}
    subj_verdicts: dict[tuple[str, str], list[RecordedExactVerdict]] = {}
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
                elif ckind == "ExactCoreVerdict":
                    lo_v = (
                        float(parse_exact_rat(content["verified_lower_bound"]))
                        if content.get("verified_lower_bound") is not None
                        else None
                    )
                    hi_v = (
                        float(parse_exact_rat(content["verified_upper_bound"]))
                        if content.get("verified_upper_bound") is not None
                        else None
                    )
                    w_vec = tuple(
                        float(parse_exact_rat(r))
                        for r in (content.get("witness_payout_vector") or [])
                    )
                    subj_verdicts.setdefault(skey, []).append(
                        RecordedExactVerdict(
                            proposal_digest=str(content["proposal_digest"]),
                            scope_id=str(content["scope_id"]),
                            established=bool(content["established"]),
                            verified_lower_bound=lo_v,
                            verified_upper_bound=hi_v,
                            witness_world_id=(
                                str(content["witness_world_id"])
                                if content.get("witness_world_id") is not None
                                else None
                            ),
                            witness_payout_vector=w_vec,
                            tape_cut_next=cut_next,
                        )
                    )

                ingress = extract_typed_ingress(
                    assertion, coverage, prev_quoted_mid=subj_last_mid.get(skey)
                )
                curr_inst = assertion.get("permitted_source_instant")
                prev_inst = subj_last_inst.get(skey)
                tau, sigma_dt = elapsed_tau_and_sigma(prev_inst, curr_inst, running_bridges)
                tau_g, _ = elapsed_tau_and_sigma(last_global_inst, curr_inst, running_bridges)
                if curr_inst is not None:
                    subj_last_inst[skey] = curr_inst
                    last_global_inst = curr_inst
                if ingress.quoted_mid is not None:
                    subj_last_mid[skey] = ingress.quoted_mid
                subj_last_kind[skey] = ckind
                if ckind == "OrderBookSnapshot":
                    bids = content.get("bids") or []
                    asks = content.get("asks") or []
                    subj_last_bid[skey] = float(parse_exact_rat(bids[0][0])) if bids else None
                    subj_last_ask[skey] = float(parse_exact_rat(asks[0][0])) if asks else None
                elif ckind == "TradePrint":
                    subj_last_bid[skey] = None
                    subj_last_ask[skey] = None

                subj_pdigs = tuple(
                    active_bindings[bk]
                    for bk in subject_bindings.get(skey, ())
                    if bk in active_bindings
                )
                univ_pdigs = tuple(sorted(set(active_bindings.values())))
                raw_timeline.append(
                    {
                        "tape_cut_next": cut_next,
                        "subject_key": skey,
                        "ingress": ingress,
                        "tau": tau,
                        "sigma_dt": sigma_dt,
                        "tau_g": tau_g,
                        "subject_source_digests": subj_pdigs,
                        "universe_active_source_digests": univ_pdigs,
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
                all_skeys = tuple((str(sb["namespace"]), str(sb["key"])) for sb in subjs)
                skey = all_skeys[0]

                subj_pdigs = tuple(
                    active_bindings[bk]
                    for bk in subject_bindings.get(skey, ())
                    if bk in active_bindings
                )
                posed_snapshots[pid] = {
                    "posing": posing,
                    "skey": skey,
                    "all_skeys": all_skeys,
                    "issued_cut_next": int(iss_cut["next"]),
                    "issued_cut_digest": str(iss_cut["digest"]),
                    "issued_permitted_step": int(iss["issued_permitted_step"]),
                    "issued_wall_ns": iss_wall,
                    "last_observation_wall_ns": last_obs_wall,
                    "observation_age_ns": obs_age,
                    "last_quoted_mid": subj_last_mid.get(skey),
                    "all_subject_quoted_mids": tuple(subj_last_mid.get(sk) for sk in all_skeys),
                    "last_bid": subj_last_bid.get(skey),
                    "last_ask": subj_last_ask.get(skey),
                    "last_content_kind": subj_last_kind.get(skey),
                    "source_payload_digests": subj_pdigs,
                    "system_one_reply_count": subj_s1_count.get(skey, 0),
                    "acquisition_cost_usd": float(posing.get("acquisition_cost_usd", 0.0)),
                }
                batch_iss_pids.append(pid)

            if batch_iss_pids:
                if len(raw_timeline) > batch_start_step:
                    raw_timeline[-1]["issued_posing_ids"].extend(batch_iss_pids)
                else:
                    first_skey = posed_snapshots[batch_iss_pids[0]]["skey"]
                    univ_pdigs = tuple(sorted(set(active_bindings.values())))
                    raw_timeline.append(
                        {
                            "tape_cut_next": cut_next,
                            "subject_key": first_skey,
                            "ingress": None,
                            "tau": 0.0,
                            "sigma_dt": 0.0,
                            "tau_g": 0.0,
                            "subject_source_digests": posed_snapshots[batch_iss_pids[0]][
                                "source_payload_digests"
                            ],
                            "universe_active_source_digests": univ_pdigs,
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

    # Encode all admitted governing source texts + all distinct semantic label texts via the SAME encoder!
    label_texts_set: set[str] = set()
    for assmt_list in assessments_by_posing.values():
        for assmt, _ in assmt_list:
            _, _, _, _, _, dist_labels, _, _ = _extract_outcome_from_assessment(assmt)
            if dist_labels:
                label_texts_set.update(dist_labels)
    for snap in posed_snapshots.values():
        aty = snap["posing"].get("answer_type") or {}
        if aty.get("kind") == "Distribution":
            for lbl in aty.get("labels") or []:
                label_texts_set.add(str(lbl))

    all_texts = list(verified_blobs.values()) + sorted(label_texts_set)
    encoded_by_digest = encoder.encode_many_texts(all_texts) if all_texts else {}
    encoded_labels_by_text: dict[str, np.ndarray] = {}
    for lbl in label_texts_set:
        ldig = hashlib.sha256(lbl.encode("utf-8")).hexdigest()
        if ldig in encoded_by_digest:
            encoded_labels_by_text[lbl] = encoded_by_digest[ldig]

    universe_timeline = [
        UniverseTimelineStep(
            tape_cut_next=int(step["tape_cut_next"]),
            subject_key=step["subject_key"],
            ingress=step["ingress"],
            tau=float(step["tau"]),
            sigma_dt=float(step["sigma_dt"]),
            tau_g=float(step["tau_g"]),
            subject_source_digests=tuple(step["subject_source_digests"]),
            universe_active_source_digests=tuple(step["universe_active_source_digests"]),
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
                outcome_dist_labels,
                outcome_dist_probs,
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
            outcome_dist_labels = None
            outcome_dist_probs = None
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

        posing = snap["posing"]
        skey = snap["skey"]
        fill_upper_cut = selection_cut_next if role == "PriorToSelectionCut" else (10**18)
        fills_for_posing = tuple(
            f
            for f in subj_fills.get(skey, [])
            if iss_next <= f.tape_cut_next <= fill_upper_cut
        )
        verdict_upper_cut = eval_cut_next if eval_cut_next is not None else fill_upper_cut
        verdicts_for_posing = tuple(
            v
            for v in subj_verdicts.get(skey, [])
            if v.tape_cut_next <= verdict_upper_cut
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
            all_subject_keys=snap["all_skeys"],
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
            outcome_dist_labels=outcome_dist_labels,
            outcome_dist_probs=outcome_dist_probs,
            outcome_value=outcome_val,
            semantic_blocks=sem_blocks,
            has_admitted_source_text=has_text,
            source_payload_digests=tuple(snap["source_payload_digests"]),
            transform_digests=tuple(t_digests),
            last_quoted_mid=snap["last_quoted_mid"],
            all_subject_quoted_mids=snap["all_subject_quoted_mids"],
            last_bid=snap["last_bid"],
            last_ask=snap["last_ask"],
            last_content_kind=snap["last_content_kind"],
            recorded_fills=fills_for_posing,
            recorded_verdicts=verdicts_for_posing,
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
        encoded_labels_by_text=encoded_labels_by_text,
        total_batches=total_batches,
        total_permitted_assertions=total_assertions,
        unique_admitted_sources=len(verified_blobs),
    )
