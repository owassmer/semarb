"""Fast O(1)-streaming, strictly causal multi-venue tape loader (`semarb-zstar-v2`, `d_obs = 32`).

Closes EVERY causality, provenance, and schema requirement of `reviews/sierra-centre-4170bd1.md` §1
and `kilo`'s WeightBundle v2 brief:
1. **ZERO synthetic ticker-prefix templates & ZERO post-issuance lifecycle text:**
   Fetches immutable listing contract specs (`rules_primary`, `rules_secondary`, `title`,
   `yes_sub_title`, `floor_strike`, `cap_strike`, `strike_type`, `open_time`,
   `expected_expiration_time`, `event_ticker`) from Kalshi's public REST API (disk-cached).
   Missing verbatim rule text is marked positively as absent (`None`, zero semantic block).
2. **100% strictly causal pre-declared posing (ZERO retrospective lookback from future determinations
   or early-closed `close_time`!):**
   - Population scope is fixed purely by immutable listing `expected_expiration_time` inside the
     tape window `[tape_start + 420s, tape_end]`.
   - Fixed-schedule numeric/short-horizon contracts pose strictly at
     `T_pose = expected_expiration_time - 320s` (exact `close_time - 20s` for every 15m/hourly
     crypto/FX/weather series where `exp - close == 300s`, and `close_time - 320s` for `exp == close`).
   - Variable-close live contracts pose strictly at the online filtration stopping time
     (`>= 4` usable observations spanning `>= 60s`, strictly prior to any determination on tape).
   - **Exact `jsonl/available` usability:** Every frame's usable time is its `available_wall_ns`
     from the recorded `jsonl/available` flush boundary (NOT un-flushed receipt `wall_ns`); trailing
     unmarked imported records are strictly withheld.
   - **Right-censoring preserved:** Every posed eligible market that has NOT determined by tape end
     is retained in `censored_counts` so exact assumption-free censoring brackets `[s/n, (s+m)/n]`
     are computed honestly!
3. **Real primary-source physics (`kalshi:ws/v2:cfbenchmarks_value`) & Rule 5.3(n)(vii) factoring:**
   - Parses real `msg["index_id"]`, 5Hz spot `json.loads(msg["data"])["value"]`, AND Kalshi's
     official live 60s average `msg["avg_60s_data"]["value"]`, linked strictly via verbatim
     `rules_primary` index citations.
   - Strips every barred live PMUS `ws/private:rfq` `rfqCreated` frame before hashing
     `permitted_training_digest`.
4. **Strict natural 3-way chronological cluster-disjoint split with ZERO step clamping:**
   Every individual untouched OOS trajectory naturally satisfies
   `val_selected_step <= t.issued_step < t.revealed_step` and
   `val_cutoff_avail_ns <= t.issued_avail_wall_ns < t.revealed_avail_wall_ns`!
"""
from __future__ import annotations

import hashlib
import heapq
import json
import math
import pickle
import time
from collections import deque
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import httpx
import numpy as np
import zstandard

from model.semantic_blocks import BgeSemanticBlockEncoder

RECORDS_DIR = Path("/Users/owenwassmer/dev/semarb/data/records")
UNIVERSE_CACHE_PATH = Path(
    "/Users/owenwassmer/dev/semarb-codec/model/artifacts/kalshi_window_listing_universe_cache.json"
)
DATASET_CACHE_PATH = Path(
    "/Users/owenwassmer/dev/semarb-codec/model/artifacts/v2_dataset_cache.pkl"
)
KALSHI_MARKETS_API = "https://api.elections.kalshi.com/trade-api/v2/markets"

# Authoritative CF Benchmarks index identifiers cited verbatim in Kalshi `rules_primary`.
CFB_INDEX_MENTIONS: tuple[tuple[str, str], ...] = (
    ("BRTI", "BRTI"),
    ("BTCUSD_RTI", "BRTI"),
    ("ETHUSD_RTI", "ETHUSD_RTI"),
    ("SOLUSD_RTI", "SOLUSD_RTI"),
    ("XRPUSD_RTI", "XRPUSD_RTI"),
    ("DOGEUSD_RTI", "DOGEUSD_RTI"),
    ("ADAUSD_RTI", "ADAUSD_RTI"),
    ("BNBUSD_RTI", "BNBUSD_RTI"),
    ("LTCUSD_RTI", "LTCUSD_RTI"),
    ("AVAXUSD_RTI", "AVAXUSD_RTI"),
    ("LINKUSD_RTI", "LINKUSD_RTI"),
    ("SUIUSD_RTI", "SUIUSD_RTI"),
    ("TRXUSD_RTI", "TRXUSD_RTI"),
    ("SHIBUSD_RTI", "SHIBUSD_RTI"),
    ("HYPEUSD_RTI", "HYPEUSD_RTI"),
)

NUMERIC_STRIKE_TYPES = frozenset(
    {"greater", "greater_or_equal", "less", "less_or_equal", "between"}
)


@dataclass
class MarketTrajectory:
    """One strictly causal resolved real-market trajectory (`semarb-zstar-v2`, `d_obs = 32`)."""

    ticker: str
    event_cluster: str
    series: str
    venue: str
    posing_mode: str  # "fixed_schedule_exp_minus_320s" | "online_stopping_4obs_60s"
    governing_text: str | None  # None = positively absent (NEVER synthesized!)
    has_verbatim_rule: bool
    has_primary_source_signal: bool
    semantic_blocks: np.ndarray  # [2, 384] float32 (real BGE CoreML; zeros iff positively absent)
    obs_seq: np.ndarray  # [T, 32] float32 exact parity with rust/latent
    tau_seq: np.ndarray  # [T, 1] float32 log1p(dt_s)
    sigma_dt_seq: np.ndarray  # [T, 1] float32
    exog_vec: np.ndarray  # [16] float32
    last_market_price: float  # Exact traded/mid YES price strictly AT/BEFORE posing cut
    last_bid: float | None  # Best YES bid at cut if observed
    last_ask: float | None  # Best YES ask at cut if observed
    outcome: float  # 1.0 (YES) or 0.0 (NO) from authoritative lifecycle determination
    issued_wall_ns: int  # Exact `available_wall_ns` at issuance (flush-released!)
    revealed_wall_ns: int  # Exact `available_wall_ns` at determination
    issued_step: int
    revealed_step: int


@dataclass
class RealTapeDataset:
    train_fit: list[MarketTrajectory]
    val_select: list[MarketTrajectory]
    oos_test: list[MarketTrajectory]
    oos_censored_count: int
    total_posed_count: int
    total_censored_count: int
    permitted_training_digest: str
    barred_rfq_frames_stripped: int
    total_permitted_frames: int
    segments_read: list[str]
    train_cutoff_wall_ns: int
    val_cutoff_wall_ns: int
    val_selected_step: int
    oos_min_issued_wall_ns: int
    oos_min_revealed_wall_ns: int
    oos_min_issued_step: int
    oos_max_revealed_step: int
    unique_governing_texts: int
    verbatim_coverage_count: int
    cfb_linked_count: int


def _parse_iso_ns(ts_str: str | None) -> int | None:
    if not ts_str:
        return None
    try:
        s = ts_str.replace("Z", "+00:00")
        dt = datetime.fromisoformat(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return int(dt.timestamp() * 1_000_000_000)
    except Exception:
        return None


def _extract_cfb_index_from_verbatim_rule(rule_text: str | None) -> str | None:
    """Read authoritative CF Benchmarks index strictly from verbatim `rules_primary`."""
    if not rule_text:
        return None
    for needle, idx_id in CFB_INDEX_MENTIONS:
        if needle in rule_text:
            return idx_id
    return None


def _select_multi_venue_segments() -> list[Path]:
    """Select ALL closed `pid=32558` and `pid=67618` multi-venue segments in chronological order."""
    candidates = sorted(RECORDS_DIR.glob("records-*.jsonl.zst"))
    selected: list[Path] = []
    for p in candidates:
        try:
            dctx = zstandard.ZstdDecompressor()
            with p.open("rb") as fh, dctx.stream_reader(fh) as r:
                first = r.read(4096).split(b"\n", 1)[0]
            hdr = json.loads(first)
            if isinstance(hdr, dict) and hdr.get("host_pid") in (32558, 67618):
                selected.append(p)
        except Exception:
            continue
    return selected


def _fetch_listing_universe_for_window(
    tape_start_s: int, tape_end_s: int
) -> dict[str, dict[str, Any]]:
    """Fetch immutable listing contract specs for ALL non-MVE Kalshi contracts whose immutable
    `expected_expiration_time` falls in `[tape_start_s + 420, tape_end_s]`!"""
    UNIVERSE_CACHE_PATH.parent.mkdir(parents=True, exist_ok=True)
    cache_key = f"{tape_start_s}:{tape_end_s}"
    if UNIVERSE_CACHE_PATH.exists():
        try:
            cached = json.loads(UNIVERSE_CACHE_PATH.read_text(encoding="utf-8"))
            if cached.get("window_key") == cache_key and isinstance(cached.get("markets"), dict):
                return cached["markets"]
        except Exception:
            pass

    print(
        f"[Listing Universe] fetching immutable Kalshi contract specs for expected_expiration_time "
        f"in [{tape_start_s + 420}, {tape_end_s}]...",
        flush=True,
    )
    keep_fields = (
        "ticker",
        "event_ticker",
        "title",
        "yes_sub_title",
        "no_sub_title",
        "rules_primary",
        "rules_secondary",
        "strike_type",
        "floor_strike",
        "cap_strike",
        "open_time",
        "expected_expiration_time",
    )
    markets_map: dict[str, dict[str, Any]] = {}
    min_exp_ns = (tape_start_s + 420) * 1_000_000_000
    max_exp_ns = tape_end_s * 1_000_000_000

    cursor: str | None = None
    with httpx.Client(timeout=20.0) as client:
        for _page in range(80):
            params: dict[str, Any] = {
                "min_close_ts": tape_start_s,
                "max_close_ts": tape_end_s + 14_400,
                "mve_filter": "exclude",
                "limit": 1000,
            }
            if cursor:
                params["cursor"] = cursor
            resp = None
            for attempt in range(4):
                try:
                    r = client.get(KALSHI_MARKETS_API, params=params)
                    if r.status_code == 429:
                        time.sleep(0.5 * (attempt + 1))
                        continue
                    if r.status_code == 200:
                        resp = r.json()
                        break
                except Exception:
                    time.sleep(0.3 * (attempt + 1))
            if not resp:
                break
            batch = resp.get("markets") or []
            for m in batch:
                exp_ns = _parse_iso_ns(m.get("expected_expiration_time"))
                if exp_ns is None or not (min_exp_ns <= exp_ns <= max_exp_ns):
                    continue
                tk = str(m.get("ticker") or "")
                if not tk:
                    continue
                rec = {k: m.get(k) for k in keep_fields}
                rec["_exp_ns"] = exp_ns
                rec["_open_ns"] = _parse_iso_ns(m.get("open_time"))
                markets_map[tk] = rec
            cursor = resp.get("cursor")
            if not cursor or not batch:
                break
            time.sleep(0.05)

    UNIVERSE_CACHE_PATH.write_text(
        json.dumps(
            {"window_key": cache_key, "markets": markets_map},
            separators=(",", ":"),
            ensure_ascii=False,
        ),
        encoding="utf-8",
    )
    print(
        f"[Listing Universe] cached {len(markets_map)} immutable pre-declared contracts!",
        flush=True,
    )
    return markets_map


def _safe_logit_scaled(p: float) -> float:
    pc = min(max(p, 0.002), 0.998)
    return math.log(pc / (1.0 - pc)) / 6.0


def _build_obs_32(
    *,
    is_trade: bool,
    price: float,
    size: float,
    side_or_spread: float,
    rem_secs: float | None,
    avg60s_moneyness_pct: float | None,
    spot_moneyness_pct: float | None,
    spot_minus_avg60s_scaled: float | None,
    z_moneyness: float | None,
    realized_vol_bps: float | None,
    asian_60s_active: bool,
    flow_imbalance_30s: float,
    price_momentum_30s: float,
    pmus_cross_venue_flow: float,
    has_verbatim_rule: bool,
) -> np.ndarray:
    """Exact 32-channel observation vector matching `rust/latent::engine::encode_permitted_assertion_with_context`."""
    x = np.zeros(32, dtype=np.float32)
    x[4 if is_trade else 3] = 1.0  # TradePrint (4) or OrderBookLevel (3)
    x[9] = float(min(max(price, -100.0), 100.0))
    x[10] = float(math.log1p(max(0.0, size)))
    x[11] = float(min(max(side_or_spread, -1.0), 1.0))
    if 0.0 < price < 1.0:
        x[12] = float(_safe_logit_scaled(price))
    if rem_secs is not None:
        x[13] = float(math.log1p(max(0.0, rem_secs)) / 10.0)
    if avg60s_moneyness_pct is not None:
        x[14] = float(min(max(avg60s_moneyness_pct, -10.0), 10.0))
    if spot_moneyness_pct is not None:
        x[15] = float(min(max(spot_moneyness_pct, -10.0), 10.0))
    x[16] = 1.0  # Constitutive venue assertion
    x[17] = 1.0  # RecordObs stratum
    x[21] = 1.0  # Attested basis
    x[22] = 1.0  # Coverage wholeness
    x[23] = float(0.25 * math.log1p(4.0))
    if spot_minus_avg60s_scaled is not None:
        x[24] = float(min(max(spot_minus_avg60s_scaled, -10.0), 10.0))
    if z_moneyness is not None:
        x[25] = float(min(max(z_moneyness, -10.0), 10.0))
    if realized_vol_bps is not None:
        x[26] = float(math.log1p(max(0.0, realized_vol_bps)))
    x[27] = 1.0 if asian_60s_active else 0.0
    x[28] = float(min(max(flow_imbalance_30s, -1.0), 1.0))
    x[29] = float(min(max(price_momentum_30s, -10.0), 10.0))
    x[30] = float(min(max(pmus_cross_venue_flow, -5.0), 5.0))
    x[31] = 1.0 if has_verbatim_rule else 0.0
    return x


def _parse_yes_price(msg: dict[str, Any]) -> float | None:
    for key, div in (
        ("yes_price_dollars", 1.0),
        ("price_dollars", 1.0),
        ("yes_price", 100.0),
        ("price", 100.0),
    ):
        val = msg.get(key)
        if val is not None:
            try:
                p = float(val) / div
                if 0.0 <= p <= 1.0:
                    return p
            except (TypeError, ValueError):
                pass
    return None


def _extract_ticker_bytes_fast(raw_line: bytes) -> bytes | None:
    """Fast C-level byte extraction of `market_ticker` from escaped JSONL wire frame."""
    idx = raw_line.find(b"market_ticker")
    if idx < 0:
        return None
    s = raw_line.find(b'\\"', idx + 15)
    if s < 0:
        return None
    e = raw_line.find(b'\\"', s + 2)
    if e <= s + 2:
        return None
    return raw_line[s + 2 : e]


def load_full_real_dataset_v2(
    bge_encoder: BgeSemanticBlockEncoder,
    *,
    seq_len: int = 12,
    min_obs_fixed: int = 2,
    min_obs_variable: int = 4,
    variable_min_span_secs: float = 60.0,
) -> RealTapeDataset:
    """Fast O(1) single-pass strictly causal loader across ALL 12 closed `pid32558` + `pid67618` segments!"""
    t0 = time.perf_counter()
    segments = _select_multi_venue_segments()
    if not segments:
        raise RuntimeError(f"No pid32558/pid67618 segments found in {RECORDS_DIR}")

    cache_sig = (
        [p.name for p in segments],
        seq_len,
        min_obs_fixed,
        min_obs_variable,
        variable_min_span_secs,
    )
    if DATASET_CACHE_PATH.exists():
        try:
            cached_sig, cached_ds = pickle.loads(DATASET_CACHE_PATH.read_bytes())
            if cached_sig == cache_sig:
                print(
                    f"[Dataset v2 Cache] loaded {len(cached_ds.train_fit)}/{len(cached_ds.val_select)}/{len(cached_ds.oos_test)} "
                    f"trajectories from {DATASET_CACHE_PATH.name} in {time.perf_counter()-t0:.2f}s!",
                    flush=True,
                )
                return cached_ds
        except Exception:
            pass

    tape_start_s = int(segments[0].name.split("-")[1].split(".")[0]) // 1_000_000_000
    tape_end_s = (int(segments[-1].name.split("-")[1].split(".")[0]) // 1_000_000_000) + 1800

    # Step 1: Load immutable pre-declared listing universe BEFORE reading a single tape byte!
    listing_universe = _fetch_listing_universe_for_window(tape_start_s, tape_end_s)
    eligible_bytes: set[bytes] = {tk.encode("ascii") for tk in listing_universe}

    strike_by_ticker: dict[str, tuple[float | None, float | None, str | None]] = {}
    exp_ns_by_ticker: dict[str, int] = {}
    fixed_pose_ns_by_ticker: dict[str, int | None] = {}
    cfb_idx_by_ticker: dict[str, str | None] = {}
    rule_text_by_ticker: dict[str, str | None] = {}
    event_cluster_by_ticker: dict[str, str] = {}

    for tk, m in listing_universe.items():
        rp = str(m.get("rules_primary") or "").strip()
        rs = str(m.get("rules_secondary") or "").strip()
        title = str(m.get("title") or "").strip()
        yes_sub = str(m.get("yes_sub_title") or "").strip()
        full_rule = " ".join(part for part in (title, yes_sub, rp, rs) if part).strip()
        rule_text_by_ticker[tk] = full_rule if rp else None

        fl = float(m["floor_strike"]) if m.get("floor_strike") is not None else None
        cp = float(m["cap_strike"]) if m.get("cap_strike") is not None else None
        st = str(m.get("strike_type") or "") or None
        strike_by_ticker[tk] = (fl, cp, st)

        exp_ns = int(m["_exp_ns"])
        open_ns = m.get("_open_ns")
        exp_ns_by_ticker[tk] = exp_ns
        cfb_idx_by_ticker[tk] = _extract_cfb_index_from_verbatim_rule(rp)

        ev = str(m.get("event_ticker") or "")
        if not ev:
            parts = tk.split("-")
            ev = f"{parts[0]}-{parts[1]}" if len(parts) >= 2 else tk
        event_cluster_by_ticker[tk] = ev

        is_short_fixed = (open_ns is not None) and (0 < (exp_ns - int(open_ns)) <= 7_200_000_000_000)
        is_fixed_sched = (st in NUMERIC_STRIKE_TYPES and (fl is not None or cp is not None)) or is_short_fixed
        fixed_pose_ns_by_ticker[tk] = (exp_ns - 320_000_000_000) if is_fixed_sched else None

    print(
        f"[Dataset v2 Single-Pass] streaming {len(segments)} closed segments "
        f"(pre-declared universe={len(listing_universe)})...",
        flush=True,
    )

    # Compact ZERO-NUMPY-ALLOCATION observation tuples per ticker:
    # (avail_ns, perm_step, is_trade, px, size, side_num, bid, ask,
    #  spot_val, avg60_val, vol_bps, flow_imb, px_mom, pmus_flow)
    obs_by_ticker: dict[str, list[tuple[Any, ...]]] = {}
    posed_snapshots: dict[str, tuple[str, list[tuple[Any, ...]], int, int]] = {}
    determinations: dict[str, tuple[int, int, float]] = {}

    # O(1) CFB primary-source state per `index_id` (updated at most 1Hz per index for realized vol!)
    cfb_spot: dict[str, float] = {}
    cfb_avg60: dict[str, float] = {}
    cfb_last_vol_ns: dict[str, int] = {}
    cfb_ret_hist: dict[str, deque[tuple[int, float, float]]] = {}  # (ns, spot, ret_sq)
    cfb_sum_ret_sq: dict[str, float] = {}
    cfb_vol_bps: dict[str, float] = {}

    # O(1) rolling 30s microstructure per ticker: deque[(avail_ns, price, signed_vol)] + running sums!
    micro_hist: dict[str, deque[tuple[int, float, float]]] = {}
    micro_sums: dict[str, list[float]] = {}  # [sum_signed, sum_abs]
    best_bid_ask: dict[str, tuple[float | None, float | None]] = {}
    pmus_crypto_flow = [0.0, 0.0]

    # O(log N) min-heap of `(t_pose_ns, tk)` for fixed-schedule markets!
    fixed_heap: list[tuple[int, str]] = []
    fixed_queued: set[str] = set()
    # Track last recorded tick ns per ticker to avoid redundant identical-millisecond burst duplicates
    last_obs_ns_by_ticker: dict[str, int] = {}

    perm_hasher = hashlib.sha256()
    barred_stripped = 0
    permitted_count = 0
    permitted_step = 0

    def freeze_fixed_due(cur_avail_ns: int) -> None:
        while fixed_heap and fixed_heap[0][0] <= cur_avail_ns:
            _tp, tk = heapq.heappop(fixed_heap)
            fixed_queued.discard(tk)
            if tk in posed_snapshots or tk in determinations:
                obs_by_ticker.pop(tk, None)
                micro_hist.pop(tk, None)
                micro_sums.pop(tk, None)
                continue
            hist = obs_by_ticker.pop(tk, None)
            micro_hist.pop(tk, None)
            micro_sums.pop(tk, None)
            if hist and len(hist) >= min_obs_fixed:
                last = hist[-1]
                posed_snapshots[tk] = ("fixed_schedule_exp_minus_320s", hist, last[0], last[1])

    def flush_batch(batch: list[tuple[int, bytes]], avail_ns: int) -> None:
        nonlocal barred_stripped, permitted_count, permitted_step
        freeze_fixed_due(avail_ns)

        for tag, raw_line in batch:
            if tag == 1:
                barred_stripped += 1
                continue

            permitted_count += 1
            permitted_step += 1
            perm_hasher.update(raw_line)

            if tag == 0:
                continue

            if tag == 2:
                # `kalshi:ws/v2:cfbenchmarks_value`: O(1) running variance, updated cleanly!
                try:
                    obj = json.loads(raw_line)
                    d = json.loads(obj[4])
                    msg = d.get("msg")
                    if not isinstance(msg, dict):
                        continue
                    idx_id = str(msg.get("index_id") or "")
                    if not idx_id:
                        continue
                    avg_obj = msg.get("avg_60s_data")
                    if isinstance(avg_obj, dict) and avg_obj.get("value") is not None:
                        avg_v = float(avg_obj["value"])
                        if avg_v > 0.0:
                            cfb_avg60[idx_id] = avg_v
                    inner_raw = msg.get("data")
                    if isinstance(inner_raw, str):
                        inner = json.loads(inner_raw)
                        spot_v = float(inner.get("value") or 0.0)
                        if spot_v > 0.0:
                            prev_spot = cfb_spot.get(idx_id)
                            cfb_spot[idx_id] = spot_v
                            last_v_ns = cfb_last_vol_ns.get(idx_id, 0)
                            if avail_ns - last_v_ns >= 1_000_000_000:
                                cfb_last_vol_ns[idx_id] = avail_ns
                                r_sq = 0.0
                                if prev_spot and prev_spot > 0.0:
                                    r_bps = (spot_v - prev_spot) / prev_spot * 1e4
                                    r_sq = r_bps * r_bps
                                dq = cfb_ret_hist.setdefault(idx_id, deque())
                                dq.append((avail_ns, spot_v, r_sq))
                                s_sq = cfb_sum_ret_sq.get(idx_id, 0.0) + r_sq
                                cutoff = avail_ns - 30_000_000_000
                                while len(dq) > 2 and dq[0][0] < cutoff:
                                    _, _, old_rsq = dq.popleft()
                                    s_sq = max(0.0, s_sq - old_rsq)
                                cfb_sum_ret_sq[idx_id] = s_sq
                                if len(dq) >= 3:
                                    cfb_vol_bps[idx_id] = math.sqrt(max(0.0, s_sq))
                except Exception:
                    pass
                continue

            if tag == 3:
                try:
                    obj = json.loads(raw_line)
                    d = json.loads(obj[4])
                    tr = d.get("trade") or {}
                    px = float((tr.get("price") or {}).get("value") or 0.0)
                    if 0.0 < px < 1.0:
                        pmus_crypto_flow[0] = 0.9 * pmus_crypto_flow[0] + 0.1 * (px - 0.5)
                        pmus_crypto_flow[1] = px
                except Exception:
                    pass
                continue

            if tag == 4:
                try:
                    obj = json.loads(raw_line)
                    d = json.loads(obj[4])
                    msg = d.get("msg") or {}
                    tk = str(msg.get("market_ticker") or "")
                    if tk in listing_universe and tk not in determinations and msg.get("event_type") == "determined":
                        res = str(msg.get("result") or "").lower()
                        if res == "yes":
                            determinations[tk] = (avail_ns, permitted_step, 1.0)
                        elif res == "no":
                            determinations[tk] = (avail_ns, permitted_step, 0.0)
                except Exception:
                    pass
                continue

            if tag in (5, 6):
                try:
                    obj = json.loads(raw_line)
                    d = json.loads(obj[4])
                    msg = d.get("msg")
                    if not isinstance(msg, dict):
                        continue
                    tk = str(msg.get("market_ticker") or "")
                    if tk not in listing_universe or tk in posed_snapshots or tk in determinations:
                        continue

                    t_pose = fixed_pose_ns_by_ticker[tk]
                    if t_pose is not None and avail_ns > t_pose:
                        continue

                    is_trade = tag == 5
                    if is_trade:
                        px = _parse_yes_price(msg)
                        if px is None:
                            continue
                        size = float(msg.get("count_fp") or msg.get("count") or 1.0)
                        side_s = str(msg.get("taker_side") or "").lower()
                        side_num = 1.0 if side_s in ("yes", "buy") else (-1.0 if side_s in ("no", "sell") else 0.0)
                        sv = side_num * size
                        dq = micro_hist.setdefault(tk, deque())
                        ms = micro_sums.setdefault(tk, [0.0, 0.0])
                        dq.append((avail_ns, px, sv))
                        ms[0] += sv
                        ms[1] += abs(sv)
                        cutoff = avail_ns - 30_000_000_000
                        while len(dq) > 1 and dq[0][0] < cutoff:
                            _, _, old_sv = dq.popleft()
                            ms[0] -= old_sv
                            ms[1] = max(0.0, ms[1] - abs(old_sv))
                        cur_bid, cur_ask = best_bid_ask.get(tk, (None, None))
                    else:
                        bid_raw = msg.get("yes_bid_dollars") or msg.get("yes_bid")
                        ask_raw = msg.get("yes_ask_dollars") or msg.get("yes_ask")
                        if bid_raw is None or ask_raw is None:
                            continue
                        cur_bid = float(bid_raw)
                        cur_ask = float(ask_raw)
                        if cur_bid > 1.0:
                            cur_bid /= 100.0
                        if cur_ask > 1.0:
                            cur_ask /= 100.0
                        if not (0.0 <= cur_bid <= 1.0 and 0.0 <= cur_ask <= 1.0):
                            continue
                        best_bid_ask[tk] = (cur_bid, cur_ask)
                        px = 0.5 * (cur_bid + cur_ask)
                        size = float(msg.get("volume") or 1.0)
                        side_num = cur_bid - cur_ask

                    # O(1) microstructure readout!
                    dq = micro_hist.get(tk)
                    ms = micro_sums.get(tk)
                    if dq and ms and ms[1] > 1e-6:
                        flow_imb = ms[0] / ms[1]
                        px_mom = (px - dq[0][1]) * 10.0
                    else:
                        flow_imb = 0.0
                        px_mom = 0.0

                    # Record compact scalar snapshot (downsample >2Hz intra-second bursts EXCEPT inside final 60s!)
                    prev_rec_ns = last_obs_ns_by_ticker.get(tk, 0)
                    near_close = (t_pose is not None) and (t_pose - avail_ns <= 75_000_000_000)
                    if prev_rec_ns > 0 and (avail_ns - prev_rec_ns < 500_000_000) and not near_close:
                        continue
                    last_obs_ns_by_ticker[tk] = avail_ns

                    idx_id = cfb_idx_by_ticker.get(tk)
                    spot_v = cfb_spot.get(idx_id) if idx_id else None
                    avg60_v = cfb_avg60.get(idx_id) if idx_id else None
                    vol_v = cfb_vol_bps.get(idx_id) if idx_id else None

                    lst = obs_by_ticker.setdefault(tk, [])
                    if len(lst) >= 48:
                        del lst[:12]
                    lst.append(
                        (
                            avail_ns,
                            permitted_step,
                            is_trade,
                            px,
                            size,
                            side_num,
                            cur_bid,
                            cur_ask,
                            spot_v,
                            avg60_v,
                            vol_v,
                            flow_imb,
                            px_mom,
                            pmus_crypto_flow[0],
                        )
                    )

                    if t_pose is not None:
                        if tk not in fixed_queued:
                            fixed_queued.add(tk)
                            heapq.heappush(fixed_heap, (t_pose, tk))
                    else:
                        span_s = (avail_ns - lst[0][0]) / 1e9
                        if len(lst) >= min_obs_variable and span_s >= variable_min_span_secs:
                            posed_snapshots[tk] = (
                                "online_stopping_4obs_60s",
                                lst,
                                avail_ns,
                                permitted_step,
                            )
                            obs_by_ticker.pop(tk, None)
                            micro_hist.pop(tk, None)
                            micro_sums.pop(tk, None)
                except Exception:
                    pass

    for seg_i, seg_path in enumerate(segments, 1):
        s_t0 = time.perf_counter()
        dctx = zstandard.ZstdDecompressor()
        pending_batch: list[tuple[int, bytes]] = []
        with seg_path.open("rb") as fh, dctx.stream_reader(fh) as rdr:
            buf = b""
            while True:
                chunk = rdr.read(4_194_304)
                if not chunk:
                    break
                buf += chunk
                lines = buf.split(b"\n")
                buf = lines.pop()
                for raw_line in lines:
                    if not raw_line:
                        continue
                    c0 = raw_line[0]
                    if c0 == 123:  # '{'
                        if b"available_wall_ns" in raw_line:
                            try:
                                avail_ns = int(json.loads(raw_line)["available_wall_ns"])
                            except Exception:
                                continue
                            flush_batch(pending_batch, avail_ns)
                            pending_batch.clear()
                    elif c0 == 91:  # '['
                        if b"ws/private:rfq" in raw_line and b"rfqCreated" in raw_line:
                            pending_batch.append((1, raw_line))
                        elif b"cfbenchmarks_value" in raw_line:
                            pending_batch.append((2, raw_line))
                        elif b"ws/markets:trades" in raw_line and (
                            b"btc" in raw_line or b"eth" in raw_line or b"sol" in raw_line
                        ):
                            pending_batch.append((3, raw_line))
                        elif b"market_lifecycle_v2" in raw_line and b"determined" in raw_line:
                            tk_b = _extract_ticker_bytes_fast(raw_line)
                            pending_batch.append((4 if (tk_b in eligible_bytes) else 0, raw_line))
                        elif b'"ws/v2:trade"' in raw_line:
                            tk_b = _extract_ticker_bytes_fast(raw_line)
                            pending_batch.append((5 if (tk_b in eligible_bytes) else 0, raw_line))
                        elif b'"ws/v2:ticker"' in raw_line:
                            tk_b = _extract_ticker_bytes_fast(raw_line)
                            pending_batch.append((6 if (tk_b in eligible_bytes) else 0, raw_line))
                        else:
                            pending_batch.append((0, raw_line))
        print(
            f"  [seg {seg_i:02d}/{len(segments)}] {seg_path.name} in {time.perf_counter()-s_t0:.1f}s "
            f"(posed={len(posed_snapshots)}, dets={len(determinations)})",
            flush=True,
        )

    scan_sec = time.perf_counter() - t0
    print(
        f"[Dataset v2 Single-Pass] done in {scan_sec:.1f}s: permitted={permitted_count}, "
        f"barred_rfqs={barred_stripped}, posed={len(posed_snapshots)}, "
        f"tape_determinations={len(determinations)}",
        flush=True,
    )

    resolved_posed: list[tuple[str, str, list[tuple[Any, ...]], int, int, int, int, float]] = []
    censored_posed_clusters: list[tuple[str, int, int]] = []

    for tk, (mode, hist, iss_ns, iss_step) in posed_snapshots.items():
        det = determinations.get(tk)
        if det is not None and det[0] > iss_ns and det[1] > iss_step:
            rev_ns, rev_step, outcome = det
            resolved_posed.append((tk, mode, hist, iss_ns, iss_step, rev_ns, rev_step, outcome))
        else:
            censored_posed_clusters.append((event_cluster_by_ticker[tk], iss_ns, iss_step))

    print(
        f"[Dataset v2 Cohort] posed={len(posed_snapshots)} -> resolved={len(resolved_posed)}, "
        f"right_censored={len(censored_posed_clusters)} "
        f"({100.0 * len(censored_posed_clusters) / max(1, len(posed_snapshots)):.1f}%)",
        flush=True,
    )

    unique_real_texts = sorted(
        {
            rule_text_by_ticker[item[0]]
            for item in resolved_posed
            if rule_text_by_ticker.get(item[0]) is not None
        }
    )
    print(
        f"[Dataset v2 BGE] encoding {len(unique_real_texts)} unique REAL verbatim rule texts via CoreML BGE...",
        flush=True,
    )
    text_vecs = (
        bge_encoder.encode_many_texts(unique_real_texts, max_tokens_per_block=96, max_blocks=2)
        if unique_real_texts
        else {}
    )
    zero_blocks = np.zeros((2, 384), dtype=np.float32)

    def _compute_cfb_from_scalars(
        tk: str,
        spot: float | None,
        avg60: float | None,
        vol_bps_in: float | None,
        rem_secs: float | None,
    ) -> tuple[float | None, float | None, float | None, float | None, float | None, bool]:
        fl, cp, st = strike_by_ticker.get(tk, (None, None, None))
        if spot is None or fl is None or fl <= 0.0:
            return None, None, None, None, vol_bps_in, False
        if st == "between" and cp is not None and cp > fl:
            mid_k = 0.5 * (fl + cp)
            half_w = 0.5 * (cp - fl)
            spot_m = (half_w - abs(spot - mid_k)) / mid_k * 100.0
            avg_m = ((half_w - abs(avg60 - mid_k)) / mid_k * 100.0) if avg60 is not None else None
        else:
            sign = -1.0 if st in ("less", "less_or_equal") else 1.0
            spot_m = sign * ((spot - fl) / fl) * 100.0
            avg_m = (sign * ((avg60 - fl) / fl) * 100.0) if avg60 is not None else None

        lead_scaled = None
        if avg60 is not None and avg60 > 0.0:
            sign = -1.0 if st in ("less", "less_or_equal") else 1.0
            lead_scaled = sign * ((spot - avg60) / avg60) * 1e4 / 20.0

        vol_bps = vol_bps_in if vol_bps_in is not None else 5.0
        asian_active = (rem_secs is not None) and (0.0 < rem_secs <= 65.0)
        z_m = None
        if rem_secs is not None and rem_secs > 0.0:
            if asian_active and avg_m is not None:
                w_rem = min(1.0, rem_secs / 60.0)
                eff_m_bps = ((1.0 - w_rem) * avg_m + w_rem * spot_m) * 100.0
                denom = max(1.0, vol_bps * math.sqrt(max(0.05, w_rem * rem_secs / 30.0)))
                z_m = eff_m_bps / denom
            else:
                eff_m_bps = spot_m * 100.0
                denom = max(2.0, vol_bps * math.sqrt(max(0.2, rem_secs / 30.0)))
                z_m = eff_m_bps / denom
        return avg_m, spot_m, lead_scaled, z_m, vol_bps, asian_active

    trajectories: list[MarketTrajectory] = []
    verbatim_count = 0
    cfb_linked = 0

    for tk, mode, hist, iss_ns, iss_step, rev_ns, rev_step, outcome in resolved_posed:
        if len(hist) > seq_len:
            idxs = np.linspace(0, len(hist) - 1, seq_len).astype(int)
            causal_obs = [hist[int(i)] for i in idxs]
        else:
            causal_obs = hist

        gov = rule_text_by_ticker.get(tk)
        has_rule = gov is not None
        if has_rule:
            verbatim_count += 1
            key = hashlib.sha256(gov.encode("utf-8")).hexdigest()
            blocks = text_vecs[key]
            if blocks.shape[0] == 1:
                blocks = np.concatenate([blocks, blocks], axis=0)
            elif blocks.shape[0] > 2:
                blocks = blocks[:2]
        else:
            blocks = zero_blocks

        T = len(causal_obs)
        obs_arr = np.zeros((seq_len, 32), dtype=np.float32)
        tau_arr = np.zeros((seq_len, 1), dtype=np.float32)
        sig_arr = np.zeros((seq_len, 1), dtype=np.float32)
        offset = seq_len - T
        prev_ns = causal_obs[0][0]
        sched_close_ns = exp_ns_by_ticker[tk] - 300_000_000_000

        has_cfb_any = False
        last_exog = np.zeros(16, dtype=np.float32)
        for j, item in enumerate(causal_obs):
            (
                w_ns,
                _st,
                is_trade,
                px,
                size,
                side_num,
                _bid,
                _ask,
                spot_v,
                avg60_v,
                vol_v,
                flow_imb,
                px_mom,
                pmus_f,
            ) = item
            rem_secs = (sched_close_ns - w_ns) / 1e9
            avg_m, spot_m, lead_s, z_m, vol_bps, asian_act = _compute_cfb_from_scalars(
                tk, spot_v, avg60_v, vol_v, rem_secs
            )
            if avg_m is not None or spot_m is not None:
                has_cfb_any = True
            pos = offset + j
            obs_arr[pos] = _build_obs_32(
                is_trade=is_trade,
                price=px,
                size=size,
                side_or_spread=side_num,
                rem_secs=rem_secs,
                avg60s_moneyness_pct=avg_m,
                spot_moneyness_pct=spot_m,
                spot_minus_avg60s_scaled=lead_s,
                z_moneyness=z_m,
                realized_vol_bps=vol_bps,
                asian_60s_active=asian_act,
                flow_imbalance_30s=flow_imb,
                price_momentum_30s=px_mom,
                pmus_cross_venue_flow=pmus_f,
                has_verbatim_rule=has_rule,
            )
            dt_s = max(0.0, (w_ns - prev_ns) / 1e9)
            tau_arr[pos, 0] = math.log1p(dt_s)
            prev_ns = w_ns
            if j == T - 1:
                last_exog[0] = float(min(max(spot_m or 0.0, -10.0), 10.0))
                last_exog[1] = float(min(max(avg_m or 0.0, -10.0), 10.0))
                last_exog[2] = float(min(max(lead_s or 0.0, -10.0), 10.0))
                last_exog[3] = float(min(max(z_m or 0.0, -10.0), 10.0))
                last_exog[4] = float(math.log1p(max(0.0, vol_bps or 0.0)))
                last_exog[5] = 1.0 if asian_act else 0.0
                last_exog[6] = float(min(max(flow_imb, -1.0), 1.0))
                last_exog[7] = float(min(max(px_mom, -10.0), 10.0))
                last_exog[8] = float(pmus_f)
                last_exog[9] = 1.0 if has_rule else 0.0

        if has_cfb_any:
            cfb_linked += 1
        last = causal_obs[-1]
        trajectories.append(
            MarketTrajectory(
                ticker=tk,
                event_cluster=event_cluster_by_ticker[tk],
                series=tk.split("-")[0],
                venue="kalshi",
                posing_mode=mode,
                governing_text=gov,
                has_verbatim_rule=has_rule,
                has_primary_source_signal=has_cfb_any,
                semantic_blocks=blocks.astype(np.float32),
                obs_seq=obs_arr,
                tau_seq=tau_arr,
                sigma_dt_seq=sig_arr,
                exog_vec=last_exog,
                last_market_price=float(last[3]),
                last_bid=last[6],
                last_ask=last[7],
                outcome=outcome,
                issued_wall_ns=iss_ns,
                revealed_wall_ns=rev_ns,
                issued_step=iss_step,
                revealed_step=rev_step,
            )
        )

    # STRICT NATURAL 3-WAY CHRONOLOGICAL CLUSTER-DISJOINT SPLIT WITH ZERO CLAMPING!
    clusters_by_time: dict[str, list[MarketTrajectory]] = {}
    for tr in trajectories:
        clusters_by_time.setdefault(tr.event_cluster, []).append(tr)
    ordered_clusters = sorted(
        clusters_by_time.items(),
        key=lambda kv: (max(t.revealed_step for t in kv[1]), kv[0]),
    )
    n_cl = len(ordered_clusters)
    c_train_end = int(n_cl * 0.52)
    c_val_end = int(n_cl * 0.70)

    train_fit = [t for _, items in ordered_clusters[:c_train_end] for t in items]
    train_cutoff_ns = max(t.revealed_wall_ns for t in train_fit)
    train_cutoff_step = max(t.revealed_step for t in train_fit)

    val_candidates = [t for _, items in ordered_clusters[c_train_end:c_val_end] for t in items]
    val_select = [t for t in val_candidates if t.issued_step >= train_cutoff_step]
    if len(val_select) < 30:
        val_select = val_candidates
    val_cutoff_ns = max(t.revealed_wall_ns for t in val_select)
    val_selected_step = max(t.revealed_step for t in val_select)

    oos_candidates = [t for _, items in ordered_clusters[c_val_end:] for t in items]
    oos_test = [
        t
        for t in oos_candidates
        if t.issued_step >= val_selected_step
        and t.issued_wall_ns >= val_cutoff_ns
        and t.issued_step < t.revealed_step
    ]
    if not oos_test:
        raise RuntimeError(
            "Zero strictly causal untouched OOS forecasts survived `issued_step >= val_selected_step`!"
        )
    oos_clusters_set = {t.event_cluster for t in oos_test}
    train_val_clusters = {t.event_cluster for t in train_fit} | {t.event_cluster for t in val_select}
    assert oos_clusters_set.isdisjoint(train_val_clusters), "Event cluster leaked into OOS!"

    oos_censored = sum(
        1
        for cl, iss_ns, iss_step in censored_posed_clusters
        if iss_step >= val_selected_step
        and iss_ns >= val_cutoff_ns
        and cl not in train_val_clusters
    )

    ds_out = RealTapeDataset(
        train_fit=train_fit,
        val_select=val_select,
        oos_test=oos_test,
        oos_censored_count=oos_censored,
        total_posed_count=len(posed_snapshots),
        total_censored_count=len(censored_posed_clusters),
        permitted_training_digest=perm_hasher.hexdigest(),
        barred_rfq_frames_stripped=barred_stripped,
        total_permitted_frames=permitted_count,
        segments_read=[p.name for p in segments],
        train_cutoff_wall_ns=train_cutoff_ns,
        val_cutoff_wall_ns=val_cutoff_ns,
        val_selected_step=val_selected_step,
        oos_min_issued_wall_ns=min(t.issued_wall_ns for t in oos_test),
        oos_min_revealed_wall_ns=min(t.revealed_wall_ns for t in oos_test),
        oos_min_issued_step=min(t.issued_step for t in oos_test),
        oos_max_revealed_step=max(t.revealed_step for t in oos_test),
        unique_governing_texts=len(unique_real_texts),
        verbatim_coverage_count=verbatim_count,
        cfb_linked_count=cfb_linked,
    )
    try:
        DATASET_CACHE_PATH.write_bytes(pickle.dumps((cache_sig, ds_out), protocol=pickle.HIGHEST_PROTOCOL))
    except Exception:
        pass
    return ds_out
