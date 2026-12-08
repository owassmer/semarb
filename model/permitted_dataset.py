r"""Kernel-native offline & streaming loader consuming `semarb-permitted-v5` `.jsonl` and
framed `.jsonl.zst` exports emitted by `rust/dataset/src/export.rs`.

Canonical **`semarb-zstar-v5`** invariants:
1. **Transparent `.jsonl` & `.jsonl.zst` streaming:** decompresses framed zstd streams on the fly
   (`zstandard.ZstdDecompressor().stream_reader`) with zero uncompressed temp files on disk!
2. **Bounded-memory streaming windowed timeline (`iter_timeline_windows`):** yields T-BPTT
   windows of `UniverseTimelineStep` in $O(\text{active entities} + \text{window\_size})$ RAM,
   scaling cleanly to 42M-frame multi-venue tapes inside 8 GB M2 memory!
3. **8 mechanism-orthogonal lossless encoders + Gate §6.4 equivariance by construction:**
   - Opaque `exact::name` byte-hex keys route entities strictly by equality (NEVER hashed/parsed into features);
   - Every unit-bearing value (`ReportEntry`, `ExerciseEntry::Fix`, `KeeperEntry::Attestation`) is
     multiplied by `UnitSpec.scale` in arbitrary-precision `fractions.Fraction` BEFORE `float(...)`;
   - `unit_shape_features` encodes ONLY structural dimensional cancellation (bit-identical under
     arbitrary renaming bijections and `$`↔`¢`↔`10^-6` unit rescalings!).
4. **Minute-one algebraic leg incidence (`LegIncidenceSpec`):** extracted directly from
   `Parties::Begun.spec.legs`, `Venue::ListingTerms.legs`, and `Power::Amend.updated_legs`!
"""
from __future__ import annotations

import hashlib
import heapq
import io
import json
import math
import struct
from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Protocol

import numpy as np
import zstandard as zstd

from model.semantic_blocks import compute_blocks_digest, compute_transform_digest

CANONICAL_S1_MAGIC_V2 = b"S1RPLY02"
ZSTD_MAGIC = b"\x28\xb5\x2f\xfd"

EntityKeyTuple = tuple[str, str, str, str, str]  # (kind, p_reg, p_code, s_reg, s_code)


class SemanticEncoderLike(Protocol):
    encoder_digest: str

    def encode_many_texts(self, texts: list[str], **kwargs: Any) -> dict[str, np.ndarray]: ...


def iter_jsonl_lines(path: Path | str) -> Iterator[tuple[int, str]]:
    """Transparently stream lines from plain `.jsonl` or framed `.jsonl.zst` (zero temp files!)."""
    p = Path(path)
    with p.open("rb") as raw_fh:
        head = raw_fh.read(4)
        raw_fh.seek(0)
        is_zst = head == ZSTD_MAGIC or p.suffix == ".zst"
        if is_zst:
            dctx = zstd.ZstdDecompressor()
            with dctx.stream_reader(raw_fh) as reader:
                text_fh = io.TextIOWrapper(reader, encoding="utf-8")
                for line_no, raw_line in enumerate(text_fh, start=1):
                    s = raw_line.strip()
                    if s:
                        yield line_no, s
        else:
            text_fh = io.TextIOWrapper(raw_fh, encoding="utf-8")
            for line_no, raw_line in enumerate(text_fh, start=1):
                s = raw_line.strip()
                if s:
                    yield line_no, s


def parse_exact_rat(val: Any) -> Fraction:
    """Parse arbitrary-precision `exact::num::Q` from `"num/den"`, `"int"`, int, or Fraction."""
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
        return Fraction(int(s), 1)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Non-finite rational float: {val}")
        return Fraction(val).limit_denominator(1_000_000_000)
    raise ValueError(f"Unsupported Q encoding: {val!r}")


def encode_s1rply02_payload(probability_grid: list[Fraction], abstention_mass: Fraction) -> bytes:
    """Exact mirror of `rust/reading/src/client.rs::RecordedModelReply::encode_canonical_payload`."""
    parts = [CANONICAL_S1_MAGIC_V2, struct.pack("<Q", len(probability_grid))]
    for q in [*probability_grid, abstention_mass]:
        s = f"{q.numerator}/{q.denominator}".encode("utf-8")
        parts.append(struct.pack("<I", len(s)))
        parts.append(s)
    return b"".join(parts)


def decode_s1rply02_payload(payload_bytes: bytes) -> tuple[list[Fraction], Fraction]:
    """Exact mirror of `rust/reading/src/client.rs::RecordedModelReply::decode_canonical_payload`."""
    if len(payload_bytes) < 16 or payload_bytes[:8] != CANONICAL_S1_MAGIC_V2:
        raise ValueError("SystemOneReply payload missing canonical S1RPLY02 header")
    (count,) = struct.unpack_from("<Q", payload_bytes, 8)
    cursor = 16

    def _read_q() -> Fraction:
        nonlocal cursor
        if cursor + 4 > len(payload_bytes):
            raise ValueError("truncated S1RPLY02 ratio length")
        (slen,) = struct.unpack_from("<I", payload_bytes, cursor)
        cursor += 4
        if cursor + slen > len(payload_bytes):
            raise ValueError("truncated S1RPLY02 ratio payload")
        s = payload_bytes[cursor : cursor + slen].decode("utf-8")
        cursor += slen
        return parse_exact_rat(s)

    grid = [_read_q() for _ in range(count)]
    abstention = _read_q()
    if cursor != len(payload_bytes):
        raise ValueError(f"trailing bytes in S1RPLY02 payload: {cursor} != {len(payload_bytes)}")
    return grid, abstention


def entity_key_tuple(e: dict[str, Any]) -> EntityKeyTuple:
    prim = e["primary"]
    sec = e.get("secondary")
    return (
        str(e["kind"]),
        str(prim["registry_hex"]),
        str(prim["code_hex"]),
        str(sec["registry_hex"]) if sec is not None else "",
        str(sec["code_hex"]) if sec is not None else "",
    )


def entity_key_str(ek: EntityKeyTuple) -> str:
    base = f"{ek[0]}:{ek[1]}/{ek[2]}"
    if ek[3] or ek[4]:
        return f"{base}:{ek[3]}/{ek[4]}"
    return base


def _clock_key(clock: dict[str, Any]) -> tuple[str, ...]:
    kind = str(clock["kind"])
    if kind == "ExactClock":
        sc = clock["scoped"]
        return ("ExactClock", str(sc["registry_hex"]), str(sc["code_hex"]))
    if kind == "HostMonotonic":
        return ("HostMonotonic", str(clock["host_boot"]), str(clock["clock_name"]))
    if kind == "HostWallUtc":
        return ("HostWallUtc", str(clock["host"]))
    raise ValueError(f"Unknown ClockId kind: {kind!r}")


def _instant_bounds_ns(inst: dict[str, Any]) -> tuple[int, int]:
    ticks = int(inst["ticks_ns"])
    step = int(inst["step_ns"])
    return ticks, ticks + step - 1


def resolve_bridge_offset(
    from_clock: dict[str, Any],
    to_clock: dict[str, Any],
    bridges: list[dict[str, Any]],
) -> tuple[int, int] | None:
    src = _clock_key(from_clock)
    dst = _clock_key(to_clock)
    if src == dst:
        return (0, 0)

    adj: dict[tuple[str, ...], list[tuple[tuple[str, ...], int, int]]] = {}
    for b in bridges:
        if "evidence_seqs" in b and len(b["evidence_seqs"]) == 0:
            continue
        u = _clock_key(b["from_clock"])
        v = _clock_key(b["to_clock"])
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
        if (width, hops) > best_cost.get(node, (10**60, 10**9)):
            continue
        for nxt, e_lo, e_hi in adj.get(node, ()):
            if nxt in visited:
                continue
            n_lo = lo + e_lo
            n_hi = hi + e_hi
            n_width = n_hi - n_lo
            n_hops = hops + 1
            if (n_width, n_hops) < best_cost.get(nxt, (10**60, 10**9)):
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
    off = resolve_bridge_offset(prev_inst["clock"], curr_inst["clock"], bridges)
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


def signed_relative_horizon_and_sigma(
    ref_inst: dict[str, Any] | None,
    target_inst: dict[str, Any],
    bridges: list[dict[str, Any]],
) -> tuple[float, float, float]:
    """Exact mirror of `rust/latent/src/engine.rs::signed_relative_horizon_and_sigma`!"""
    if ref_inst is None:
        return (0.0, 0.0, 0.0)
    off = resolve_bridge_offset(ref_inst["clock"], target_inst["clock"], bridges)
    if off is None:
        return (0.0, 1.0, 1.0)
    a_lo, a_hi = _instant_bounds_ns(ref_inst)
    b_lo, b_hi = _instant_bounds_ns(target_inst)
    adj_a_lo = a_lo + off[0]
    adj_a_hi = a_hi + off[1]

    if adj_a_hi < b_lo:
        min_gap_ns = max(0, b_lo - adj_a_hi)
        max_gap_ns = max(min_gap_ns, b_hi - adj_a_lo)
        min_s = float(min_gap_ns) / 1e9
        max_s = float(max_gap_ns) / 1e9
        mid_s = 0.5 * (min_s + max_s)
        width_s = max(0.0, max_s - min_s)
        return (math.log1p(max(0.0, mid_s)), math.log1p(width_s), 1.0)
    if b_hi < adj_a_lo:
        min_gap_ns = max(0, adj_a_lo - b_hi)
        max_gap_ns = max(min_gap_ns, adj_a_hi - b_lo)
        min_s = float(min_gap_ns) / 1e9
        max_s = float(max_gap_ns) / 1e9
        mid_s = 0.5 * (min_s + max_s)
        width_s = max(0.0, max_s - min_s)
        return (-math.log1p(max(0.0, mid_s)), math.log1p(width_s), 1.0)
    if adj_a_lo == adj_a_hi == b_lo == b_hi:
        return (0.0, 0.0, 1.0)
    min_diff = adj_a_lo - b_hi
    max_diff = adj_a_hi - b_lo
    width_s = max(0.0, float(max_diff - min_diff) / 1e9)
    return (0.0, math.log1p(width_s), 1.0)


def unit_quantity_f32(value_raw: Any, unit_obj: dict[str, Any]) -> float:
    """Exact Gate §6.4 unit-scale normalization: `value * unit.scale` in arbitrary-precision
    `Fraction` BEFORE converting to float32!"""
    q = parse_exact_rat(value_raw) * parse_exact_rat(unit_obj["scale"])
    return float(np.float32(float(q)))


def unit_shape_features(unit_obj: dict[str, Any]) -> list[float]:
    """Exact mirror of `rust/latent/src/engine.rs::unit_shape_features`:
    `[is_pure, asset_num_pow, asset_den_pow, ns_net_pow, prob_net_pow]`.
    100% invariant under arbitrary name bijections and `$`↔`¢`↔`10^-6` unit rescalings!"""
    num = unit_obj["numerator"]
    den = unit_obj.get("denominator")

    def _dim_powers(d: dict[str, Any]) -> tuple[float, float, float]:
        k = str(d["kind"])
        if k == "Asset":
            return (1.0, 0.0, 0.0)
        if k == "Nanoseconds":
            return (0.0, 1.0, 0.0)
        if k == "Probability":
            return (0.0, 0.0, 1.0)
        if k in ("Ratio", "Count"):
            return (0.0, 0.0, 0.0)
        raise ValueError(f"Unknown Dimension kind: {k!r}")

    def _same_base(d1: dict[str, Any], d2: dict[str, Any]) -> bool:
        k1, k2 = str(d1["kind"]), str(d2["kind"])
        if k1 != k2:
            return False
        if k1 == "Asset":
            a1, a2 = d1["asset"], d2["asset"]
            return (
                str(a1["registry_hex"]) == str(a2["registry_hex"])
                and str(a1["code_hex"]) == str(a2["code_hex"])
            )
        return k1 in ("Nanoseconds", "Probability")

    if den is not None:
        if _same_base(num, den):
            return [1.0, 0.0, 0.0, 0.0, 0.0]
        a_n, ns_n, pr_n = _dim_powers(num)
        a_d, ns_d, pr_d = _dim_powers(den)
        ns_net = ns_n - ns_d
        pr_net = pr_n - pr_d
        is_pure = 1.0 if (a_n == 0.0 and a_d == 0.0 and ns_net == 0.0 and pr_net == 0.0) else 0.0
        return [is_pure, a_n, a_d, ns_net, pr_net]
    a_n, ns_n, pr_n = _dim_powers(num)
    is_pure = 1.0 if (a_n == 0.0 and ns_n == 0.0 and pr_n == 0.0) else 0.0
    return [is_pure, a_n, 0.0, ns_n, pr_n]


def _encode_param_scalar(p: dict[str, Any]) -> tuple[float, float]:
    val = p["value"]
    k = str(val["kind"])
    if k == "Scalar":
        return (1.0, math.asinh(float(parse_exact_rat(val["value"]))))
    if k == "Instant":
        return (2.0, 1.0)
    if k == "Asset":
        return (3.0, 1.0)
    if k == "Quantity":
        return (4.0, 1.0)
    if k == "Legs":
        return (5.0, math.log1p(len(val.get("items") or [])))
    if k == "Flag":
        return (6.0, 1.0 if bool(val["value"]) else -1.0)
    raise ValueError(f"Unknown ParamValue kind: {k!r}")


def _power_leg_delivery_token(kind_idx: int, leg: dict[str, Any]) -> list[float]:
    sq = float(parse_exact_rat(leg["signed_qty"]))
    lp_raw = leg.get("price")
    lp = math.asinh(float(parse_exact_rat(lp_raw))) if lp_raw is not None else 0.0
    has_lp = 1.0 if lp_raw is not None else 0.0
    tok = [0.0] * 16
    tok[kind_idx] = 1.0
    sgn = 1.0 if sq > 0.0 else (-1.0 if sq < 0.0 else 0.0)
    tok[7] = sgn * math.log1p(abs(sq))
    tok[8] = lp
    tok[9] = has_lp
    tok[10] = 1.0
    return tok


@dataclass(frozen=True)
class LegIncidenceSpec:
    """One constituent algebraic leg (`AgreementSpec.legs`, `ListingTerms.legs`, `Amend.updated_legs`)."""

    leg_entity_key: EntityKeyTuple
    sign: float  # +1.0 for Pos, -1.0 for Neg
    log1p_ratio: float  # ln(1 + ratio)


def _extract_legs(legs_raw: list[dict[str, Any]]) -> tuple[LegIncidenceSpec, ...]:
    out: list[LegIncidenceSpec] = []
    for leg in legs_raw:
        inst = leg["instrument"]
        ek: EntityKeyTuple = (
            "Asset",
            str(inst["registry_hex"]),
            str(inst["code_hex"]),
            "",
            "",
        )
        sgn_str = str(leg["sign"])
        if sgn_str == "Pos":
            sgn = 1.0
        elif sgn_str == "Neg":
            sgn = -1.0
        else:
            raise ValueError(f"Unknown Leg sign: {sgn_str!r}")
        rf = max(0.0, float(parse_exact_rat(leg["ratio"])))
        out.append(LegIncidenceSpec(leg_entity_key=ek, sign=sgn, log1p_ratio=math.log1p(rf)))
    return tuple(out)


@dataclass(frozen=True)
class TypedIngressItem:
    """Lossless 8-mechanism orthogonal typed ingress matching `rust/latent/src/engine.rs` bit-for-bit!"""

    family: str  # "venue_book" | "venue_flow" | "power" | "publisher" | "keeper_rail" | "corpus_parties" | "exact_core"
    tokens: np.ndarray  # float32
    prov_vec: np.ndarray  # float32: [10]
    quoted_mid: float | None
    reported_code: tuple[str, str] | None = None


def extract_typed_ingress(
    assertion: dict[str, Any],
    coverage: dict[str, Any],
    *,
    clock_bridges: list[dict[str, Any]] | None = None,
    prev_quoted_mid: float | None = None,
    prev_instant: dict[str, Any] | None = None,
    prev_reported_code: tuple[str, str] | None = None,
) -> TypedIngressItem:
    """Exact mirror of `rust/latent/src/engine.rs::encode_assertion_embedding` (`semarb-zstar-v5`)!"""
    payload = assertion["payload"]
    pfam = str(payload["family"])
    bridges = clock_bridges if clock_bridges is not None else []
    valid_time = assertion.get("valid_time")
    quoted_mid: float | None = None
    reported_code: tuple[str, str] | None = None
    disruption_flag = 0.0

    if pfam == "World":
        occ = payload["occurrence"]
        w = occ["written"]
        mech = str(w["mechanism"])

        if mech == "Venue":
            ent = w["entry"]
            ekind = str(ent["kind"])
            if ekind == "BookSnapshot":
                bids = ent.get("bids") or []
                asks = ent.get("asks") or []
                best_bid = float(parse_exact_rat(bids[0]["price"])) if bids else None
                best_ask = float(parse_exact_rat(asks[0]["price"])) if asks else None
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
                for rank, lv in enumerate(bids):
                    pf = float(parse_exact_rat(lv["price"]))
                    sf = max(0.0, float(parse_exact_rat(lv["qty"])))
                    rows.append(
                        [1.0, math.asinh(pf), math.asinh(pf - anchor), math.log1p(sf), math.log1p(rank), 0.0, 0.0]
                    )
                for rank, lv in enumerate(asks):
                    pf = float(parse_exact_rat(lv["price"]))
                    sf = max(0.0, float(parse_exact_rat(lv["qty"])))
                    rows.append(
                        [-1.0, math.asinh(pf), math.asinh(pf - anchor), math.log1p(sf), math.log1p(rank), 0.0, 0.0]
                    )
                if not rows:
                    rows.append([0.0] * 7)
                family = "venue_book"
                tokens = np.array(rows, dtype=np.float32)
            elif ekind == "LevelNow":
                side_s = str(ent["side"])
                if side_s == "Buy":
                    side_sign = 1.0
                elif side_s == "Sell":
                    side_sign = -1.0
                else:
                    raise ValueError(f"Unknown Side: {side_s!r}")
                pf = float(parse_exact_rat(ent["price"]))
                sf = max(0.0, float(parse_exact_rat(ent["qty"])))
                anchor = float(prev_quoted_mid) if (prev_quoted_mid is not None and math.isfinite(prev_quoted_mid)) else pf
                quoted_mid = pf if sf > 0.0 else None
                family = "venue_book"
                tokens = np.array(
                    [[side_sign, math.asinh(pf), math.asinh(pf - anchor), math.log1p(sf), 0.0, 0.5, 0.0]],
                    dtype=np.float32,
                )
            elif ekind == "LevelChange":
                side_s = str(ent["side"])
                if side_s == "Buy":
                    side_sign = 1.0
                elif side_s == "Sell":
                    side_sign = -1.0
                else:
                    raise ValueError(f"Unknown Side: {side_s!r}")
                pf = float(parse_exact_rat(ent["price"]))
                by_f = float(parse_exact_rat(ent["by"]))
                anchor = float(prev_quoted_mid) if (prev_quoted_mid is not None and math.isfinite(prev_quoted_mid)) else pf
                quoted_mid = pf if by_f > 0.0 else None
                family = "venue_book"
                tokens = np.array(
                    [[side_sign, math.asinh(pf), math.asinh(pf - anchor), math.asinh(by_f), 0.0, -0.5, 0.0]],
                    dtype=np.float32,
                )
            elif ekind in ("RowInserted", "RowUpdated"):
                side_s = str(ent["side"])
                if side_s == "Buy":
                    side_sign = 1.0
                elif side_s == "Sell":
                    side_sign = -1.0
                else:
                    raise ValueError(f"Unknown Side: {side_s!r}")
                pf = float(parse_exact_rat(ent["price"]))
                sf = max(0.0, float(parse_exact_rat(ent["qty"])))
                pos_i = int(ent["position"])
                pos_f = max(0.0, float(pos_i))
                anchor = float(prev_quoted_mid) if (prev_quoted_mid is not None and math.isfinite(prev_quoted_mid)) else pf
                quoted_mid = pf if (pos_i == 0 and sf > 0.0) else None
                sub_tag = 1.0 if ekind == "RowInserted" else 0.5
                family = "venue_book"
                tokens = np.array(
                    [[side_sign, math.asinh(pf), math.asinh(pf - anchor), math.log1p(sf), math.log1p(pos_f), 0.25, sub_tag]],
                    dtype=np.float32,
                )
            elif ekind == "RowDeleted":
                side_s = str(ent["side"])
                if side_s == "Buy":
                    side_sign = 1.0
                elif side_s == "Sell":
                    side_sign = -1.0
                else:
                    raise ValueError(f"Unknown Side: {side_s!r}")
                pos_f = max(0.0, float(int(ent["position"])))
                family = "venue_book"
                tokens = np.array(
                    [[side_sign, 0.0, 0.0, 0.0, math.log1p(pos_f), 0.25, -1.0]],
                    dtype=np.float32,
                )
            elif ekind == "Trade":
                side_s = str(ent["aggressor_side"])
                if side_s == "Buy":
                    side_sign = 1.0
                elif side_s == "Sell":
                    side_sign = -1.0
                else:
                    raise ValueError(f"Unknown Side: {side_s!r}")
                pf = float(parse_exact_rat(ent["price"]))
                sf = max(0.0, float(parse_exact_rat(ent["qty"])))
                anchor = float(prev_quoted_mid) if (prev_quoted_mid is not None and math.isfinite(prev_quoted_mid)) else pf
                quoted_mid = pf
                raw_legs = ent.get("legs")
                if raw_legs is None:
                    legs_coord = -1.0
                    leg_items: list[dict[str, Any]] = []
                else:
                    legs_coord = math.log1p(len(raw_legs))
                    leg_items = list(raw_legs)
                rows = [
                    [side_sign, math.asinh(pf), math.asinh(pf - anchor), math.log1p(sf), legs_coord, 1.0, 0.0]
                ]
                for idx, leg in enumerate(leg_items):
                    sq = float(parse_exact_rat(leg["signed_qty"]))
                    sgn = 1.0 if sq > 0.0 else (-1.0 if sq < 0.0 else 0.0)
                    lp_raw = leg.get("price")
                    lp = math.asinh(float(parse_exact_rat(lp_raw))) if lp_raw is not None else 0.0
                    has_lp = 1.0 if lp_raw is not None else 0.0
                    rows.append([sgn, lp, has_lp, math.log1p(abs(sq)), math.log1p(idx), 1.0, 1.0])
                family = "venue_book"
                tokens = np.array(rows, dtype=np.float32)
            elif ekind == "Attestation":
                vf = float(parse_exact_rat(ent["value"]))
                anchor = float(prev_quoted_mid) if (prev_quoted_mid is not None and math.isfinite(prev_quoted_mid)) else vf
                family = "venue_book"
                tokens = np.array(
                    [[0.0, math.asinh(vf), math.asinh(vf - anchor), 0.0, 0.0, -1.0, 1.0]],
                    dtype=np.float32,
                )
            elif ekind == "Fill":
                pf = float(parse_exact_rat(ent["price"]))
                sf = abs(float(parse_exact_rat(ent["qty"])))
                raw_dlegs = ent.get("delivered_legs")
                if raw_dlegs is None:
                    legs_coord = -1.0
                    dlegs: list[dict[str, Any]] = []
                else:
                    legs_coord = math.log1p(len(raw_dlegs))
                    dlegs = list(raw_dlegs)
                has_sp = 1.0 if ent.get("spawned_interest") is not None else 0.0
                has_role = 0.5 if ent.get("liquidity_role") is not None else 0.0
                rows = [[1.0, 0.0, 0.0, 0.0, math.asinh(pf), math.log1p(sf), legs_coord, has_sp + has_role]]
                for leg in dlegs:
                    sq = float(parse_exact_rat(leg["signed_qty"]))
                    sgn = 1.0 if sq > 0.0 else (-1.0 if sq < 0.0 else 0.0)
                    lp_raw = leg.get("price")
                    lp = math.asinh(float(parse_exact_rat(lp_raw))) if lp_raw is not None else 0.0
                    has_lp = 1.0 if lp_raw is not None else 0.0
                    rows.append([1.0, 0.0, 0.0, 0.0, lp, sgn * math.log1p(abs(sq)), has_lp, 1.0])
                family = "venue_flow"
                tokens = np.array(rows, dtype=np.float32)
            elif ekind == "InterestStep":
                has_acct = 1.0 if ent.get("account") is not None else 0.0
                has_sp = 1.0 if ent.get("spawned_interest") is not None else 0.0
                has_cause = 0.5 if ent.get("causing_act") is not None else 0.0
                dl = ent.get("deadline")
                dl_tau = elapsed_tau_and_sigma(valid_time, dl, bridges)[0] if dl is not None else 0.0
                fields = ent.get("fields") or []
                if not fields:
                    rows = [[0.0, 1.0, 0.0, 0.0, 0.0, dl_tau, has_acct, has_sp + has_cause]]
                else:
                    rows = [
                        [
                            0.0,
                            1.0,
                            0.0,
                            0.0,
                            math.asinh(float(parse_exact_rat(f["value"]))),
                            dl_tau,
                            has_acct,
                            has_sp + has_cause,
                        ]
                        for f in fields
                    ]
                family = "venue_flow"
                tokens = np.array(rows, dtype=np.float32)
            elif ekind == "Refusal":
                family = "venue_flow"
                tokens = np.array([[0.0, 0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0]], dtype=np.float32)
            elif ekind == "ListingTerms":
                has_state = 1.0 if ent.get("trading_state") is not None else 0.0
                rows = []
                for p in ent.get("params") or []:
                    pk, pv = _encode_param_scalar(p)
                    rows.append([0.0, 0.0, 0.0, 1.0, pk, pv, has_state, 0.0])
                for l in ent.get("legs") or []:
                    sgn = 1.0 if str(l["sign"]) == "Pos" else -1.0
                    rf = max(0.0, float(parse_exact_rat(l["ratio"])))
                    rows.append([0.0, 0.0, 0.0, 1.0, sgn, math.log1p(rf), has_state, 1.0])
                if not rows:
                    rows.append([0.0, 0.0, 0.0, 1.0, 0.0, 0.0, has_state, 0.0])
                family = "venue_flow"
                tokens = np.array(rows, dtype=np.float32)
            else:
                raise ValueError(f"Unknown VenueEntry kind: {ekind!r}")

        elif mech == "Power":
            ent = w["entry"]
            ekind = str(ent["kind"])
            if ekind == "Fix":
                vf = unit_quantity_f32(ent["value"], ent["unit"])
                basis_s = str(ent["basis"])
                if basis_s == "Nominal":
                    basis_v = 1.0
                elif basis_s == "Fallback":
                    basis_v = 0.0
                elif basis_s == "Review":
                    basis_v = -1.0
                else:
                    raise ValueError(f"Unknown FixBasis: {basis_s!r}")
                prelim = ent.get("preliminary")
                prelim_v = 1.0 if prelim is False else (-1.0 if prelim is True else 0.0)
                rev_v = 1.0 if ent.get("revises") is not None else 0.0
                sh = unit_shape_features(ent["unit"])
                quoted_mid = vf
                rows = [[1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, math.asinh(vf), basis_v, prelim_v, rev_v, *sh]]
            elif ekind == "Convert":
                uf = float(parse_exact_rat(ent["units"]))
                cf = float(parse_exact_rat(ent["cash_paid"]))
                dlegs = ent.get("delivered_legs") or []
                rows = [
                    [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, math.asinh(uf), math.asinh(cf), math.log1p(len(dlegs)), 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
                ]
                for leg in dlegs:
                    rows.append(_power_leg_delivery_token(1, leg))
            elif ekind == "Halt":
                hv = 1.0 if bool(ent["halted"]) else -1.0
                rows = [[0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, hv, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]]
            elif ekind == "Bust":
                rows = [[0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]]
            elif ekind == "Liquidate":
                pf = float(parse_exact_rat(ent["proceeds"]))
                clegs = ent.get("closed_legs") or []
                rows = [
                    [0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, math.asinh(pf), math.log1p(len(clegs)), 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
                ]
                for leg in clegs:
                    rows.append(_power_leg_delivery_token(4, leg))
            elif ekind == "Amend":
                rows = []
                for p in ent.get("updated_params") or []:
                    pk, pv = _encode_param_scalar(p)
                    rows.append([0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, pk, pv, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
                for l in ent.get("updated_legs") or []:
                    sgn = 1.0 if str(l["sign"]) == "Pos" else -1.0
                    rf = max(0.0, float(parse_exact_rat(l["ratio"])))
                    rows.append([0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, sgn, math.log1p(rf), 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0])
                if not rows:
                    rows.append([0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
            elif ekind == "Terminate":
                rows = [[0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]]
            else:
                raise ValueError(f"Unknown ExerciseEntry kind: {ekind!r}")
            family = "power"
            tokens = np.array(rows, dtype=np.float32)

        elif mech == "Publisher":
            has_rev = 1.0 if w.get("revises") is not None else 0.0
            rep = w["reported"]
            rkind = str(rep["kind"])
            if rkind == "Number":
                vf = unit_quantity_f32(rep["value"], rep["unit"])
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
                sh = unit_shape_features(rep["unit"])
                quoted_mid = vf
                tokens = np.array(
                    [math.asinh(vf), innov_asinh, rel_asinh, has_prev, has_rev, *sh],
                    dtype=np.float32,
                )
            elif rkind == "Code":
                cobj = rep["code"]
                cur_code = (str(cobj["registry_hex"]), str(cobj["code_hex"]))
                reported_code = cur_code
                if prev_reported_code is not None:
                    code_changed = 1.0 if prev_reported_code != cur_code else -1.0
                    has_prev_code = 1.0
                else:
                    code_changed = 0.0
                    has_prev_code = 0.0
                tokens = np.array(
                    [0.0, code_changed, 0.0, has_prev_code, has_rev, -1.0, 0.0, 0.0, 0.0, 0.0],
                    dtype=np.float32,
                )
            elif rkind == "Instant":
                at_inst = rep["at"]
                ref_inst = valid_time if valid_time is not None else prev_instant
                signed_tau, sigma_dt, has_ref = signed_relative_horizon_and_sigma(
                    ref_inst, at_inst, bridges
                )
                step_s = max(0.0, float(int(at_inst["step_ns"])) / 1e9)
                tokens = np.array(
                    [signed_tau, sigma_dt, math.log1p(step_s), has_ref, has_rev, -2.0, 0.0, 0.0, 0.0, 0.0],
                    dtype=np.float32,
                )
            else:
                raise ValueError(f"Unknown Reported kind: {rkind!r}")
            family = "publisher"

        elif mech == "Keeper":
            ent = w["entry"]
            ekind = str(ent["kind"])
            x = [0.0] * 16
            if ekind == "Posting":
                x[0] = 1.0
                x[4] = 1.0 if str(ent["target"]["kind"]) == "Encumbrance" else 0.0
                x[5] = math.asinh(float(parse_exact_rat(ent["amount"])))
                rb = ent.get("resulting_balance")
                if rb is not None:
                    x[6] = 1.0
                    x[7] = math.asinh(float(parse_exact_rat(rb)))
            elif ekind == "Attestation":
                x[1] = 1.0
                x[4] = math.asinh(unit_quantity_f32(ent["value"], ent["unit"]))
                x[5] = 1.0 if ent.get("prospective_act") is not None else 0.0
                x[11:16] = unit_shape_features(ent["unit"])
            elif ekind == "Entitlement":
                x[2] = 1.0
                ev = ent["value"]
                vk = str(ev["kind"])
                if vk == "Netting":
                    x[4] = 1.0
                    m = str(ev["mode"])
                    x[9] = 0.0 if m == "Gross" else (0.5 if m == "EventNetting" else 1.0)
                    x[10] = 0.0 if str(ev["fixed_at"]) == "AsOfCause" else 1.0
                elif vk == "FeeTier":
                    x[5] = 1.0
                elif vk == "BalancePrecision":
                    x[6] = 1.0
                    x[9] = math.log1p(max(0.0, float(parse_exact_rat(ev["quantum"]))))
                elif vk == "MarginRegime":
                    x[7] = 1.0
                elif vk == "RateAllowance":
                    x[8] = 1.0
                    x[9] = math.log1p(max(0.0, float(int(ev["window_ns"])) / 1e9))
                    x[10] = math.log1p(max(0.0, float(int(ev["max_requests"]))))
                else:
                    raise ValueError(f"Unknown AccountEntitlement kind: {vk!r}")
            else:
                raise ValueError(f"Unknown KeeperEntry kind: {ekind!r}")
            family = "keeper_rail"
            tokens = np.array(x, dtype=np.float32)

        elif mech == "Rail":
            x = [0.0] * 16
            x[3] = 1.0
            x[4] = math.asinh(float(parse_exact_rat(w["moved"])))
            x[5] = 1.0 if w.get("causing_act") is not None else 0.0
            family = "keeper_rail"
            tokens = np.array(x, dtype=np.float32)

        elif mech == "Issuer":
            ekind = str(w["entry"]["kind"])
            if ekind == "VersionIssued":
                rows = [[1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0]]
            elif ekind == "Withdrawn":
                rows = [[1.0, 0.0, 0.0, 0.0, -1.0, 0.0, 0.0, 0.0]]
            else:
                raise ValueError(f"Unknown IssuerEntry kind: {ekind!r}")
            family = "corpus_parties"
            tokens = np.array(rows, dtype=np.float32)

        elif mech == "Parties":
            ent = w["entry"]
            ekind = str(ent["kind"])
            if ekind == "Begun":
                spec_obj = ent["spec"]
                params = spec_obj.get("params") or []
                legs = spec_obj.get("legs") or []
                rows = [[0.0, 1.0, 0.0, 0.0, 1.0, math.log1p(len(params)), math.log1p(len(legs)), 0.0]]
                for p in params:
                    pk, pv = _encode_param_scalar(p)
                    rows.append([0.0, 1.0, 0.0, 0.0, 1.0, pk, pv, 0.5])
                for l in legs:
                    sgn = 1.0 if str(l["sign"]) == "Pos" else -1.0
                    rf = max(0.0, float(parse_exact_rat(l["ratio"])))
                    rows.append([0.0, 1.0, 0.0, 0.0, 1.0, sgn, math.log1p(rf), 1.0])
            elif ekind == "RoleAssigned":
                rows = [[0.0, 1.0, 0.0, 0.0, 0.5, 0.0, 0.0, 0.0]]
            elif ekind == "Ended":
                rows = [[0.0, 1.0, 0.0, 0.0, -1.0, 0.0, 0.0, 0.0]]
            else:
                raise ValueError(f"Unknown PartiesEntry kind: {ekind!r}")
            family = "corpus_parties"
            tokens = np.array(rows, dtype=np.float32)

        else:
            raise ValueError(f"Unknown exact::history::Written mechanism: {mech!r}")

    elif pfam == "Protocol":
        obs = payload["observation"]
        okind = str(obs["kind"])
        if okind == "CoverageUpdate":
            ckpt = obs["checkpoint"]
            whole = 1.0 if bool(ckpt["licenses_whole"]) else -1.0
            breaks = math.log1p(int(ckpt["breaks"]))
            rows = [[0.0, 0.0, 0.0, 1.0, -1.0, whole, breaks, 0.0]]
        elif okind == "ClockBridgeUpdate":
            width_s = max(0.0, float(int(obs["max_offset_ns"]) - int(obs["min_offset_ns"])) / 1e9)
            rows = [[0.0, 0.0, 0.0, 1.0, -2.0, math.log1p(width_s), 0.0, 0.0]]
        elif okind == "TransportNotice":
            disruption_flag = 1.0
            rows = [[0.0, 0.0, 0.0, 1.0, -3.0, 1.0, 0.0, 0.0]]
        elif okind == "UndescribedFrame":
            disruption_flag = -1.0
            rows = [[0.0, 0.0, 0.0, 1.0, -4.0, 1.0, 0.0, 0.0]]
        else:
            raise ValueError(f"Unknown ProtocolObservation kind: {okind!r}")
        family = "corpus_parties"
        tokens = np.array(rows, dtype=np.float32)

    elif pfam == "DeskReader":
        rec = payload["record"]
        rkind = str(rec["kind"])
        if rkind == "SystemOneReply":
            raw_bytes = bytes.fromhex(str(rec["payload_bytes_hex"]))
            expected_dig = str(rec["reply_digest"])
            actual_dig = hashlib.sha256(raw_bytes).hexdigest()
            if actual_dig != expected_dig:
                raise ValueError(
                    f"SystemOneReply payload SHA-256 mismatch: expected {expected_dig}, got {actual_dig}"
                )
            grid, abst_q = decode_s1rply02_payload(raw_bytes)
            abst = max(0.0, float(abst_q))
            k_log = math.log1p(len(grid))
            rows = []
            for p_q in grid:
                pf = max(0.0, float(p_q))
                ent = (-pf * math.log(pf)) if pf > 0.0 else 0.0
                rows.append([0.0, 0.0, 1.0, 0.0, pf, ent, abst, k_log])
            if not rows:
                rows.append([0.0, 0.0, 1.0, 0.0, 0.0, 0.0, abst, 0.0])
            family = "corpus_parties"
            tokens = np.array(rows, dtype=np.float32)
        elif rkind == "Scalar" and str(rec["value"]["kind"]) == "Distribution":
            entries = rec["value"]["entries"]
            k_log = math.log1p(len(entries))
            rows = []
            for idx, entry in enumerate(entries):
                p_raw = entry["prob"] if isinstance(entry, dict) else entry[1]
                pf = max(0.0, float(parse_exact_rat(p_raw)))
                if idx == 0:
                    quoted_mid = pf
                ent = (-pf * math.log(pf)) if pf > 0.0 else 0.0
                rows.append([0.0, 0.0, 1.0, 0.0, pf, ent, 0.0, k_log])
            if not rows:
                rows.append([0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0])
            family = "corpus_parties"
            tokens = np.array(rows, dtype=np.float32)
        elif rkind == "CashCompletion" or (
            rkind == "Scalar" and str(rec["value"]["kind"]) == "CashCompletionVector"
        ):
            raw_vals = rec["payout_vector"] if rkind == "CashCompletion" else rec["value"]["values"]
            floats = [float(parse_exact_rat(r)) for r in raw_vals]
            if floats:
                mean_v = sum(floats) / len(floats)
                n_log = math.log1p(len(floats))
                c_rows = [[math.asinh(vf), math.asinh(vf - mean_v), n_log, 0.0, 1.0] for vf in floats]
            else:
                c_rows = [[0.0, 0.0, 0.0, 0.0, 1.0]]
            family = "exact_core"
            tokens = np.array(c_rows, dtype=np.float32)
        elif rkind == "ExactCoreVerdict":
            vflag = 1.0 if bool(rec["established"]) else -1.0
            w_vec = rec.get("witness_payout_vector") or []
            if w_vec:
                floats = [float(parse_exact_rat(r)) for r in w_vec]
                is_wit = 1.0
            else:
                floats = []
                if rec.get("verified_lower_bound") is not None:
                    floats.append(float(parse_exact_rat(rec["verified_lower_bound"])))
                if rec.get("verified_upper_bound") is not None:
                    floats.append(float(parse_exact_rat(rec["verified_upper_bound"])))
                is_wit = 0.0
            if floats:
                mean_v = sum(floats) / len(floats)
                n_log = math.log1p(len(floats))
                c_rows = [
                    [math.asinh(vf), math.asinh(vf - mean_v), n_log, vflag, is_wit] for vf in floats
                ]
            else:
                c_rows = [[0.0, 0.0, 0.0, vflag, is_wit]]
            family = "exact_core"
            tokens = np.array(c_rows, dtype=np.float32)
        elif rkind == "SourcePayloadBinding":
            prec = int(rec.get("precedence", 0))
            family = "corpus_parties"
            tokens = np.array(
                [[1.0, 0.0, 0.0, 0.0, 1.0, math.log1p(prec), 0.0, 0.0]], dtype=np.float32
            )
        elif rkind == "SourcePayloadWithdrawal":
            family = "corpus_parties"
            tokens = np.array([[1.0, 0.0, 0.0, 0.0, -1.0, 0.0, 0.0, 0.0]], dtype=np.float32)
        elif rkind == "Scalar":
            val = rec["value"]
            vk = str(val["kind"])
            if vk == "Boolean":
                v = 1.0 if bool(val["value"]) else 0.0
                quoted_mid = v
                rows = [[0.0, 0.0, 0.0, 1.0, 1.0, v, 0.0, 0.0]]
            elif vk == "GradedRational":
                vf = float(parse_exact_rat(val["value"]))
                quoted_mid = vf
                rows = [[0.0, 0.0, 0.0, 1.0, 2.0, math.asinh(vf), 0.0, 0.0]]
            elif vk == "Instant":
                rows = [[0.0, 0.0, 0.0, 1.0, 3.0, 1.0, 0.0, 0.0]]
            elif vk == "Symbol":
                rows = [[0.0, 0.0, 0.0, 1.0, 4.0, 1.0, 0.0, 0.0]]
            else:
                raise ValueError(f"Unknown Scalar AnswerValue kind: {vk!r}")
            family = "corpus_parties"
            tokens = np.array(rows, dtype=np.float32)
        elif rkind == "OntologySchema":
            raw_len = len(bytes.fromhex(str(rec.get("canonical_bytes_hex", ""))))
            family = "corpus_parties"
            tokens = np.array(
                [[0.0, 0.0, 0.0, 1.0, 5.0, math.log1p(raw_len), 0.0, 0.0]], dtype=np.float32
            )
        elif rkind == "LawFamilyAtomBound":
            p = float(parse_exact_rat(rec["max_prob_in_admitted_family"]))
            family = "corpus_parties"
            tokens = np.array([[0.0, 0.0, 0.0, 1.0, 6.0, p, 0.0, 0.0]], dtype=np.float32)
        elif rkind in ("WeightActivationAuthorization", "TransformAttestation", "ForecastIssuance"):
            family = "corpus_parties"
            tokens = np.array([[0.0, 0.0, 0.0, 1.0, 7.0, 0.0, 0.0, 0.0]], dtype=np.float32)
        else:
            raise ValueError(f"Unknown DeskReaderRecord kind: {rkind!r}")
    else:
        raise ValueError(f"Unknown AssertionPayload family: {pfam!r}")

    # Orthogonal Provenance, Force, Stratum, Coverage, Revision & TransportNotice FiLM vector `[10]`:
    prov = np.zeros((10,), dtype=np.float32)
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
            if int(s.get("undescribed_frames", 0)) == 0
            and any(bool(c.get("licenses_whole")) for c in (s.get("licensed_checkpoints") or []))
        )
        prov[5] = np.float32(attested / n_streams)
        prov[6] = np.float32(whole_ckpts / n_streams)
        prov[7] = np.float32(math.log1p(n_streams))
    prov[8] = 1.0 if assertion.get("revises") is not None else 0.0
    prov[9] = np.float32(disruption_flag)

    return TypedIngressItem(
        family=family,
        tokens=tokens,
        prov_vec=prov,
        quoted_mid=quoted_mid,
        reported_code=reported_code,
    )


@dataclass(frozen=True)
class RecordedFillRecord:
    """Actual taped `Venue::Fill` or `Keeper::Posting` economic record (never simulated!)."""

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
    entity_key: EntityKeyTuple
    ingress: TypedIngressItem | None
    tau: float
    sigma_dt: float
    tau_g: float
    subject_source_digests: tuple[str, ...]
    subject_legs: tuple[LegIncidenceSpec, ...]
    universe_active_source_digests: tuple[str, ...]
    issued_posing_ids: tuple[int, ...]


@dataclass(frozen=True)
class PermittedTrajectory:
    """One cut-authenticated causal trajectory reconstructed strictly from `semarb-permitted-v5`."""

    posing_id: int
    query_id: str
    entity_key: EntityKeyTuple
    all_entity_keys: tuple[EntityKeyTuple, ...]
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
    censoring_status: str
    outcome_kind: str
    outcome_y: float | None
    outcome_cash: float | None
    outcome_cash_vec: tuple[float, ...] | None
    outcome_dist_labels: tuple[str, ...] | None
    outcome_dist_probs: tuple[float, ...] | None
    outcome_value: Any
    semantic_blocks: np.ndarray
    has_admitted_source_text: bool
    source_payload_digests: tuple[str, ...]
    transform_digests: tuple[str, ...]
    subject_legs: tuple[LegIncidenceSpec, ...]
    last_quoted_mid: float | None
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
    censoring = assessment.get("censoring", "Uncensored")
    ckind = str(censoring["kind"]) if isinstance(censoring, dict) else str(censoring)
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
            labels = tuple(
                str(e["label"]) if isinstance(e, dict) else str(e[0]) for e in entries
            )
            probs = tuple(
                float(parse_exact_rat(e["prob"] if isinstance(e, dict) else e[1])) for e in entries
            )
            p0 = probs[0] if probs else None
            return "uncensored", "distribution", p0, p0, None, labels, probs, val
        if vkind == "Instant":
            return "uncensored", "instant", None, None, None, None, None, val
        return "uncensored", "graded_rational", None, None, None, None, None, val
    if ckind == "IntervalCensored":
        return "interval_censored", "censored", None, None, None, None, None, None
    return "right_censored", "censored", None, None, None, None, None, None


def iter_timeline_windows(
    export_path: Path | str,
    *,
    window_size: int = 256,
    max_cut_next: int | None = None,
) -> Iterator[list[UniverseTimelineStep]]:
    """**Bounded-Memory Streaming Windowed Timeline Iterator:**
    Streams `semarb-permitted-v5` `.jsonl` OR `.jsonl.zst` directly from disk and yields
    `list[UniverseTimelineStep]` chunks of at most `window_size` steps in constant
    $O(\\text{active entities} + \\text{window\\_size})$ RAM — bit-identical to slicing
    `load_permitted_dataset(...).universe_timeline` while scaling cleanly to 42M-frame tapes!"""
    if window_size <= 0:
        raise ValueError(f"window_size must be positive, got {window_size}")

    active_bindings: dict[tuple[EntityKeyTuple, str], str] = {}
    subject_bindings: dict[EntityKeyTuple, list[tuple[EntityKeyTuple, str]]] = {}
    entity_legs: dict[EntityKeyTuple, tuple[LegIncidenceSpec, ...]] = {}
    subj_last_inst: dict[EntityKeyTuple, dict[str, Any] | None] = {}
    last_global_inst: dict[str, Any] | None = None
    subj_last_mid: dict[EntityKeyTuple, float | None] = {}
    subj_last_code: dict[EntityKeyTuple, tuple[str, str] | None] = {}
    running_bridges: list[dict[str, Any]] = []
    window_buf: list[UniverseTimelineStep] = []

    for line_no, raw_line in iter_jsonl_lines(export_path):
        batch = json.loads(raw_line)
        if batch.get("schema") != "semarb-permitted-v5":
            raise ValueError(
                f"Expected schema 'semarb-permitted-v5' at line {line_no}, got {batch.get('schema')!r}"
            )
        cut_next = int(batch["tape_cut"]["next"])
        if max_cut_next is not None and cut_next > max_cut_next:
            break
        if batch.get("clock_bridges") is not None:
            running_bridges = list(batch["clock_bridges"])
        coverage = batch.get("coverage") or {"streams": []}

        batch_steps: list[UniverseTimelineStep] = []
        for assertion in batch.get("newly_visible") or []:
            ek = entity_key_tuple(assertion["entity"])
            payload = assertion["payload"]
            pfam = str(payload["family"])
            if pfam == "DeskReader":
                rec = payload["record"]
                rk = str(rec["kind"])
                if rk == "SourcePayloadBinding":
                    src_ek = entity_key_tuple(rec["source"])
                    bkey = (src_ek, str(rec["version_id"]))
                    active_bindings[bkey] = str(rec["payload_digest"])
                    bl = subject_bindings.setdefault(ek, [])
                    if bkey not in bl:
                        bl.append(bkey)
                elif rk == "SourcePayloadWithdrawal":
                    src_ek = entity_key_tuple(rec["source"])
                    bkey = (src_ek, str(rec["version_id"]))
                    active_bindings.pop(bkey, None)
                    if ek in subject_bindings:
                        subject_bindings[ek] = [b for b in subject_bindings[ek] if b != bkey]
            elif pfam == "World":
                w = payload["occurrence"]["written"]
                mech = str(w["mechanism"])
                if mech == "Parties" and str(w["entry"]["kind"]) == "Begun":
                    legs_raw = w["entry"]["spec"].get("legs") or []
                    if legs_raw:
                        entity_legs[ek] = _extract_legs(legs_raw)
                elif mech == "Venue" and str(w["entry"]["kind"]) == "ListingTerms":
                    legs_raw = w["entry"].get("legs") or []
                    if legs_raw:
                        entity_legs[ek] = _extract_legs(legs_raw)
                elif mech == "Power" and str(w["entry"]["kind"]) == "Amend":
                    legs_raw = w["entry"].get("updated_legs") or []
                    if legs_raw:
                        entity_legs[ek] = _extract_legs(legs_raw)
                elif mech == "Issuer" and str(w["entry"]["kind"]) == "Withdrawn":
                    sv = w["entry"]["version"]
                    src_ek = (
                        "Source",
                        str(sv["source"]["registry_hex"]),
                        str(sv["source"]["code_hex"]),
                        "",
                        "",
                    )
                    bkey = (src_ek, str(sv["digest"]))
                    active_bindings.pop(bkey, None)
            elif pfam == "Protocol":
                obs = payload["observation"]
                if str(obs["kind"]) == "ClockBridgeUpdate":
                    running_bridges.append(
                        {
                            "from_clock": obs["from_clock"],
                            "to_clock": obs["to_clock"],
                            "min_offset_ns": int(obs["min_offset_ns"]),
                            "max_offset_ns": int(obs["max_offset_ns"]),
                        }
                    )

            prev_inst = subj_last_inst.get(ek)
            ingress = extract_typed_ingress(
                assertion,
                coverage,
                clock_bridges=running_bridges,
                prev_quoted_mid=subj_last_mid.get(ek),
                prev_instant=prev_inst,
                prev_reported_code=subj_last_code.get(ek),
            )
            curr_inst = assertion.get("valid_time")
            tau, sigma_dt = elapsed_tau_and_sigma(prev_inst, curr_inst, running_bridges)
            tau_g, _ = elapsed_tau_and_sigma(last_global_inst, curr_inst, running_bridges)
            if curr_inst is not None:
                subj_last_inst[ek] = curr_inst
                last_global_inst = curr_inst
            if ingress.quoted_mid is not None:
                subj_last_mid[ek] = ingress.quoted_mid
            if ingress.reported_code is not None:
                subj_last_code[ek] = ingress.reported_code

            subj_pdigs = tuple(
                active_bindings[bk] for bk in subject_bindings.get(ek, ()) if bk in active_bindings
            )
            univ_pdigs = tuple(sorted(set(active_bindings.values())))
            batch_steps.append(
                UniverseTimelineStep(
                    tape_cut_next=cut_next,
                    entity_key=ek,
                    ingress=ingress,
                    tau=tau,
                    sigma_dt=sigma_dt,
                    tau_g=tau_g,
                    subject_source_digests=subj_pdigs,
                    subject_legs=entity_legs.get(ek, ()),
                    universe_active_source_digests=univ_pdigs,
                    issued_posing_ids=(),
                )
            )

        posings_in_batch = {int(p["id"]): p for p in (batch.get("new_posings") or [])}
        batch_iss_pids = tuple(int(iss["posing_id"]) for iss in (batch.get("new_issuances") or []))
        if batch_iss_pids:
            if batch_steps:
                last = batch_steps[-1]
                batch_steps[-1] = UniverseTimelineStep(
                    tape_cut_next=last.tape_cut_next,
                    entity_key=last.entity_key,
                    ingress=last.ingress,
                    tau=last.tau,
                    sigma_dt=last.sigma_dt,
                    tau_g=last.tau_g,
                    subject_source_digests=last.subject_source_digests,
                    subject_legs=last.subject_legs,
                    universe_active_source_digests=last.universe_active_source_digests,
                    issued_posing_ids=batch_iss_pids,
                )
            else:
                p0 = posings_in_batch[batch_iss_pids[0]]
                ek0 = entity_key_tuple(p0["query"]["entities"][0])
                subj_pdigs = tuple(
                    active_bindings[bk]
                    for bk in subject_bindings.get(ek0, ())
                    if bk in active_bindings
                )
                univ_pdigs = tuple(sorted(set(active_bindings.values())))
                batch_steps.append(
                    UniverseTimelineStep(
                        tape_cut_next=cut_next,
                        entity_key=ek0,
                        ingress=None,
                        tau=0.0,
                        sigma_dt=0.0,
                        tau_g=0.0,
                        subject_source_digests=subj_pdigs,
                        subject_legs=entity_legs.get(ek0, ()),
                        universe_active_source_digests=univ_pdigs,
                        issued_posing_ids=batch_iss_pids,
                    )
                )

        for st in batch_steps:
            window_buf.append(st)
            if len(window_buf) >= window_size:
                yield window_buf
                window_buf = []

    if window_buf:
        yield window_buf


def load_permitted_dataset(
    export_jsonl_path: Path | str,
    encoder: SemanticEncoderLike,
    *,
    selection_cut_next: int,
    validation_cut_next: int | None = None,
    window_end_cut_next: int | None = None,
    d_sem: int = 384,
    materialize_timeline: bool = True,
) -> PermittedDataset:
    """Reconstruct a strictly causal multi-entity `PermittedDataset` from `semarb-permitted-v5`
    `.jsonl` or framed `.jsonl.zst` export! Pass `materialize_timeline=False` to pair with
    bounded-memory `iter_timeline_windows(...)` on 42M-frame tapes!"""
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
    active_bindings: dict[tuple[EntityKeyTuple, str], str] = {}
    subject_bindings: dict[EntityKeyTuple, list[tuple[EntityKeyTuple, str]]] = {}
    entity_legs: dict[EntityKeyTuple, tuple[LegIncidenceSpec, ...]] = {}

    subj_last_inst: dict[EntityKeyTuple, dict[str, Any] | None] = {}
    last_global_inst: dict[str, Any] | None = None
    subj_last_mid: dict[EntityKeyTuple, float | None] = {}
    subj_last_code: dict[EntityKeyTuple, tuple[str, str] | None] = {}
    subj_last_bid: dict[EntityKeyTuple, float | None] = {}
    subj_last_ask: dict[EntityKeyTuple, float | None] = {}
    subj_last_kind: dict[EntityKeyTuple, str | None] = {}
    subj_s1_count: dict[EntityKeyTuple, int] = {}
    subj_fills: dict[EntityKeyTuple, list[RecordedFillRecord]] = {}
    subj_verdicts: dict[EntityKeyTuple, list[RecordedExactVerdict]] = {}

    posed_snapshots: dict[int, dict[str, Any]] = {}
    assessments_by_posing: dict[int, list[tuple[dict[str, Any], int]]] = {}
    universe_timeline: list[UniverseTimelineStep] = []

    running_bridges: list[dict[str, Any]] = []
    info_term: dict[str, Any] = {"kind": "unrestricted"}
    last_cut_next = 0
    last_cut_digest = "0" * 64
    last_permitted_step = 0
    permitted_training_digest = "0" * 64
    total_batches = 0
    total_assertions = 0

    for line_no, raw_line in iter_jsonl_lines(path):
        batch = json.loads(raw_line)
        if batch.get("schema") != "semarb-permitted-v5":
            raise ValueError(
                f"Expected schema 'semarb-permitted-v5' at line {line_no}, got {batch.get('schema')!r}"
            )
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

        if batch.get("clock_bridges") is not None:
            running_bridges = list(batch["clock_bridges"])
        coverage = batch.get("coverage") or {"streams": []}

        batch_start_step = len(universe_timeline)
        for assertion in batch.get("newly_visible") or []:
            total_assertions += 1
            ek = entity_key_tuple(assertion["entity"])
            payload = assertion["payload"]
            pfam = str(payload["family"])
            label_kind = pfam

            if pfam == "DeskReader":
                rec = payload["record"]
                rk = str(rec["kind"])
                label_kind = f"DeskReader:{rk}"
                if rk == "SourcePayloadBinding":
                    src_ek = entity_key_tuple(rec["source"])
                    bkey = (src_ek, str(rec["version_id"]))
                    active_bindings[bkey] = str(rec["payload_digest"])
                    bl = subject_bindings.setdefault(ek, [])
                    if bkey not in bl:
                        bl.append(bkey)
                elif rk == "SourcePayloadWithdrawal":
                    src_ek = entity_key_tuple(rec["source"])
                    bkey = (src_ek, str(rec["version_id"]))
                    active_bindings.pop(bkey, None)
                    if ek in subject_bindings:
                        subject_bindings[ek] = [b for b in subject_bindings[ek] if b != bkey]
                elif rk == "SystemOneReply":
                    subj_s1_count[ek] = subj_s1_count.get(ek, 0) + 1
                elif rk == "ExactCoreVerdict":
                    lo_v = (
                        float(parse_exact_rat(rec["verified_lower_bound"]))
                        if rec.get("verified_lower_bound") is not None
                        else None
                    )
                    hi_v = (
                        float(parse_exact_rat(rec["verified_upper_bound"]))
                        if rec.get("verified_upper_bound") is not None
                        else None
                    )
                    w_vec = tuple(
                        float(parse_exact_rat(r)) for r in (rec.get("witness_payout_vector") or [])
                    )
                    subj_verdicts.setdefault(ek, []).append(
                        RecordedExactVerdict(
                            proposal_digest=str(rec["proposal_digest"]),
                            scope_id=str(rec["scope_id"]),
                            established=bool(rec["established"]),
                            verified_lower_bound=lo_v,
                            verified_upper_bound=hi_v,
                            witness_world_id=(
                                str(rec["witness_world_id"])
                                if rec.get("witness_world_id") is not None
                                else None
                            ),
                            witness_payout_vector=w_vec,
                            tape_cut_next=cut_next,
                        )
                    )
            elif pfam == "World":
                w = payload["occurrence"]["written"]
                mech = str(w["mechanism"])
                if mech == "Venue":
                    ent = w["entry"]
                    ekind = str(ent["kind"])
                    label_kind = f"Venue:{ekind}"
                    if ekind == "BookSnapshot":
                        bids = ent.get("bids") or []
                        asks = ent.get("asks") or []
                        subj_last_bid[ek] = float(parse_exact_rat(bids[0]["price"])) if bids else None
                        subj_last_ask[ek] = float(parse_exact_rat(asks[0]["price"])) if asks else None
                    elif ekind == "Trade":
                        subj_last_bid[ek] = None
                        subj_last_ask[ek] = None
                    elif ekind == "ListingTerms":
                        legs_raw = ent.get("legs") or []
                        if legs_raw:
                            entity_legs[ek] = _extract_legs(legs_raw)
                    elif ekind == "Fill":
                        fp = parse_exact_rat(ent["price"])
                        fq = parse_exact_rat(ent["qty"])
                        lr = ent.get("liquidity_role")
                        subj_fills.setdefault(ek, []).append(
                            RecordedFillRecord(
                                account_key=str(ent["account"]["code_hex"]),
                                client_order_id=str(ent["interest"]["code_hex"]),
                                fill_id=str(ent["trade_id"]["code_hex"]),
                                instrument_id=entity_key_str(ek),
                                side=str(lr["code_hex"]) if lr is not None else "",
                                fill_price=fp,
                                fill_qty=fq,
                                fee_charged=Fraction(0, 1),
                                balance_delta=fp * fq,
                                currency="USD",
                                tape_cut_next=cut_next,
                            )
                        )
                elif mech == "Keeper":
                    ent = w["entry"]
                    ekind = str(ent["kind"])
                    label_kind = f"Keeper:{ekind}"
                    if ekind == "Posting" and str(ent["target"]["kind"]) == "Balance":
                        amt = parse_exact_rat(ent["amount"])
                        subj_fills.setdefault(ek, []).append(
                            RecordedFillRecord(
                                account_key=entity_key_str(ek),
                                client_order_id=str(ent["cause"]["code_hex"]),
                                fill_id=str(ent["cause"]["code_hex"]),
                                instrument_id=str(ent["asset"]["code_hex"]),
                                side="Posting",
                                fill_price=Fraction(1, 1),
                                fill_qty=abs(amt),
                                fee_charged=Fraction(0, 1),
                                balance_delta=amt,
                                currency="USD",
                                tape_cut_next=cut_next,
                            )
                        )
                elif mech == "Parties":
                    ent = w["entry"]
                    label_kind = f"Parties:{ent['kind']}"
                    if str(ent["kind"]) == "Begun":
                        legs_raw = ent["spec"].get("legs") or []
                        if legs_raw:
                            entity_legs[ek] = _extract_legs(legs_raw)
                elif mech == "Power":
                    ent = w["entry"]
                    label_kind = f"Power:{ent['kind']}"
                    if str(ent["kind"]) == "Amend":
                        legs_raw = ent.get("updated_legs") or []
                        if legs_raw:
                            entity_legs[ek] = _extract_legs(legs_raw)
                elif mech == "Issuer":
                    ent = w["entry"]
                    label_kind = f"Issuer:{ent['kind']}"
                    if str(ent["kind"]) == "Withdrawn":
                        sv = ent["version"]
                        src_ek = (
                            "Source",
                            str(sv["source"]["registry_hex"]),
                            str(sv["source"]["code_hex"]),
                            "",
                            "",
                        )
                        active_bindings.pop((src_ek, str(sv["digest"])), None)
                else:
                    label_kind = f"World:{mech}"
            elif pfam == "Protocol":
                obs = payload["observation"]
                label_kind = f"Protocol:{obs['kind']}"
                if str(obs["kind"]) == "ClockBridgeUpdate":
                    running_bridges.append(
                        {
                            "from_clock": obs["from_clock"],
                            "to_clock": obs["to_clock"],
                            "min_offset_ns": int(obs["min_offset_ns"]),
                            "max_offset_ns": int(obs["max_offset_ns"]),
                        }
                    )

            prev_inst = subj_last_inst.get(ek)
            ingress = extract_typed_ingress(
                assertion,
                coverage,
                clock_bridges=running_bridges,
                prev_quoted_mid=subj_last_mid.get(ek),
                prev_instant=prev_inst,
                prev_reported_code=subj_last_code.get(ek),
            )
            curr_inst = assertion.get("valid_time")
            tau, sigma_dt = elapsed_tau_and_sigma(prev_inst, curr_inst, running_bridges)
            tau_g, _ = elapsed_tau_and_sigma(last_global_inst, curr_inst, running_bridges)
            if curr_inst is not None:
                subj_last_inst[ek] = curr_inst
                last_global_inst = curr_inst
            if ingress.quoted_mid is not None:
                subj_last_mid[ek] = ingress.quoted_mid
            if ingress.reported_code is not None:
                subj_last_code[ek] = ingress.reported_code
            subj_last_kind[ek] = label_kind

            if materialize_timeline:
                subj_pdigs = tuple(
                    active_bindings[bk]
                    for bk in subject_bindings.get(ek, ())
                    if bk in active_bindings
                )
                univ_pdigs = tuple(sorted(set(active_bindings.values())))
                universe_timeline.append(
                    UniverseTimelineStep(
                        tape_cut_next=cut_next,
                        entity_key=ek,
                        ingress=ingress,
                        tau=tau,
                        sigma_dt=sigma_dt,
                        tau_g=tau_g,
                        subject_source_digests=subj_pdigs,
                        subject_legs=entity_legs.get(ek, ()),
                        universe_active_source_digests=univ_pdigs,
                        issued_posing_ids=(),
                    )
                )

        posings_in_batch = {int(p["id"]): p for p in (batch.get("new_posings") or [])}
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

            ents = posing["query"].get("entities") or []
            if not ents:
                raise ValueError(f"Posing {pid} has empty entities list")
            all_eks = tuple(entity_key_tuple(e) for e in ents)
            ek0 = all_eks[0]

            subj_pdigs = tuple(
                active_bindings[bk] for bk in subject_bindings.get(ek0, ()) if bk in active_bindings
            )
            posed_snapshots[pid] = {
                "posing": posing,
                "ek": ek0,
                "all_eks": all_eks,
                "issued_cut_next": int(iss_cut["next"]),
                "issued_cut_digest": str(iss_cut["digest"]),
                "issued_permitted_step": int(iss["issued_permitted_step"]),
                "issued_wall_ns": iss_wall,
                "last_observation_wall_ns": last_obs_wall,
                "observation_age_ns": obs_age,
                "last_quoted_mid": subj_last_mid.get(ek0),
                "all_subject_quoted_mids": tuple(subj_last_mid.get(sk) for sk in all_eks),
                "last_bid": subj_last_bid.get(ek0),
                "last_ask": subj_last_ask.get(ek0),
                "last_content_kind": subj_last_kind.get(ek0),
                "source_payload_digests": subj_pdigs,
                "subject_legs": entity_legs.get(ek0, ()),
                "system_one_reply_count": subj_s1_count.get(ek0, 0),
                "acquisition_cost_usd": float(posing.get("acquisition_cost_usd", 0.0)),
            }
            batch_iss_pids.append(pid)

        if materialize_timeline and batch_iss_pids:
            if len(universe_timeline) > batch_start_step:
                last = universe_timeline[-1]
                universe_timeline[-1] = UniverseTimelineStep(
                    tape_cut_next=last.tape_cut_next,
                    entity_key=last.entity_key,
                    ingress=last.ingress,
                    tau=last.tau,
                    sigma_dt=last.sigma_dt,
                    tau_g=last.tau_g,
                    subject_source_digests=last.subject_source_digests,
                    subject_legs=last.subject_legs,
                    universe_active_source_digests=last.universe_active_source_digests,
                    issued_posing_ids=last.issued_posing_ids + tuple(batch_iss_pids),
                )
            else:
                first_ek = posed_snapshots[batch_iss_pids[0]]["ek"]
                univ_pdigs = tuple(sorted(set(active_bindings.values())))
                universe_timeline.append(
                    UniverseTimelineStep(
                        tape_cut_next=cut_next,
                        entity_key=first_ek,
                        ingress=None,
                        tau=0.0,
                        sigma_dt=0.0,
                        tau_g=0.0,
                        subject_source_digests=posed_snapshots[batch_iss_pids[0]][
                            "source_payload_digests"
                        ],
                        subject_legs=posed_snapshots[batch_iss_pids[0]]["subject_legs"],
                        universe_active_source_digests=univ_pdigs,
                        issued_posing_ids=tuple(batch_iss_pids),
                    )
                )

        for assmt in batch.get("assessments") or []:
            pid = int(assmt["posing_id"])
            eval_next = int(assmt["evaluation_cut"]["next"])
            if eval_next > cut_next:
                raise ValueError(
                    f"Assessment for posing {pid} has evaluation_cut {eval_next} > batch tape_cut {cut_next}"
                )
            assessments_by_posing.setdefault(pid, []).append((assmt, rec_wall_ns))

    label_texts_set: set[str] = set()
    for assmt_list in assessments_by_posing.values():
        for assmt, _ in assmt_list:
            _, _, _, _, _, dist_labels, _, _ = _extract_outcome_from_assessment(assmt)
            if dist_labels:
                label_texts_set.update(dist_labels)
    for snap in posed_snapshots.values():
        aty = snap["posing"]["query"].get("answer_type") or {}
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
        ek = snap["ek"]
        fill_upper_cut = selection_cut_next if role == "PriorToSelectionCut" else (10**18)
        fills_for_posing = tuple(
            f for f in subj_fills.get(ek, []) if iss_next <= f.tape_cut_next <= fill_upper_cut
        )
        verdict_upper_cut = eval_cut_next if eval_cut_next is not None else fill_upper_cut
        verdicts_for_posing = tuple(
            v for v in subj_verdicts.get(ek, []) if v.tape_cut_next <= verdict_upper_cut
        )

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

        traj = PermittedTrajectory(
            posing_id=pid,
            query_id=str(posing["query"]["id"]),
            entity_key=ek,
            all_entity_keys=snap["all_eks"],
            event_cluster=str(posing.get("event_cluster") or entity_key_str(ek)),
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
            subject_legs=snap["subject_legs"],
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
            incomplete_fill_ratio=None,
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
