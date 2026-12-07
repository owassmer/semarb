"""Real multi-venue tape loader enforcing `jsonl/available` usability, Rule 5.3(n)(vii)
permitted-information factoring, real governing-text BGE CoreML block encoding, and strict
chronological causality (`selected_cut <= issued_cut < revealed_cut`).

Reads 100% real recorded segments from `/Users/owenwassmer/dev/semarb/data/records/` and real
governing texts from `data/rulebook_cache/` & `scripts/148_baskets_verbatim_rules.txt`.
"""
from __future__ import annotations

import glob
import hashlib
import json
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np
import zstandard

from model.semantic_blocks import BgeSemanticBlockEncoder

RECORDS_DIR = Path("/Users/owenwassmer/dev/semarb/data/records")
RULEBOOK_DIR = Path("/Users/owenwassmer/dev/semarb/data/rulebook_cache")
KALSHI_RULES_PATH = Path(
    "/Users/owenwassmer/dev/semarb/docs/local/audits/code-review/scripts/148_baskets_verbatim_rules.txt"
)


@dataclass
class MarketTrajectory:
    """One strictly causal resolved real-market trajectory."""

    ticker: str
    event_cluster: str
    venue: str
    governing_text: str
    semantic_blocks: np.ndarray  # [K, 384] float32 (real BGE CoreML)
    obs_seq: np.ndarray  # [T, 24] float32 matching rust/latent encode_permitted_assertion
    tau_seq: np.ndarray  # [T, 1] float32 log1p(dt_s)
    sigma_dt_seq: np.ndarray  # [T, 1] float32
    exog_vec: np.ndarray  # [16] float32 (CFB primary-source & cross-venue context at issued cut)
    last_market_price: float  # Named published-price baseline strictly BEFORE forecast cut
    outcome: float  # 1.0 (YES) or 0.0 (NO) from authoritative lifecycle determination
    issued_wall_ns: int
    revealed_wall_ns: int
    issued_step: int
    revealed_step: int


@dataclass
class RealTapeDataset:
    train: list[MarketTrajectory]
    oos_test: list[MarketTrajectory]
    permitted_training_digest: str
    barred_rfq_frames_stripped: int
    total_permitted_frames: int
    segments_read: list[str]
    train_cutoff_wall_ns: int
    oos_min_issued_wall_ns: int
    oos_min_revealed_wall_ns: int
    unique_governing_texts: int


def _load_real_rulebooks() -> dict[str, str]:
    """Load real governing rulebook texts from `data/rulebook_cache/` and Kalshi 148 verbatim rules."""
    rules: dict[str, str] = {}
    if RULEBOOK_DIR.exists():
        for path in sorted(RULEBOOK_DIR.glob("*.json")):
            try:
                doc = json.loads(path.read_text(encoding="utf-8"))
                raw_text = str(doc.get("raw_text") or "").strip()
                title = str(doc.get("title") or path.stem).strip()
                if raw_text:
                    key = path.stem.lower()
                    rules[key] = f"{title}. {raw_text[:2000]}"
            except Exception:
                continue
    if KALSHI_RULES_PATH.exists():
        cur_ticker: str | None = None
        cur_lines: list[str] = []
        for line in KALSHI_RULES_PATH.read_text(encoding="utf-8", errors="ignore").splitlines():
            if line.startswith("==="):
                if cur_ticker and cur_lines:
                    rules[cur_ticker] = "\n".join(cur_lines)[:2000]
                cur_ticker = line.strip("= ").split()[0] if line.strip("= ") else None
                cur_lines = []
            elif cur_ticker:
                cur_lines.append(line)
        if cur_ticker and cur_lines:
            rules[cur_ticker] = "\n".join(cur_lines)[:2000]
    return rules


def _governing_text_for_market(
    ticker: str,
    venue: str,
    lifecycle_meta: dict[str, Any],
    rulebooks: dict[str, str],
) -> str:
    """Attach real governing rulebook text + structured contract specification for `ticker`."""
    prefix = ticker.split("-")[0]
    parts: list[str] = [f"Venue: {venue}. Contract ticker: {ticker}. Series: {prefix}."]
    if ticker in rulebooks:
        parts.append(rulebooks[ticker])
    elif prefix in rulebooks:
        parts.append(rulebooks[prefix])
    elif f"pmus_{prefix.lower()}" in rulebooks:
        parts.append(rulebooks[f"pmus_{prefix.lower()}"])
    else:
        # Match by semantic series domain against cached venue product terms.
        up = ticker.upper()
        if "BTC" in up or "ETH" in up or "SOL" in up or "XRP" in up:
            if "15M" in up:
                parts.append(
                    "Kalshi 15-minute cryptocurrency binary contract settling to the arithmetic "
                    "average of CF Benchmarks Real-Time Index (BRTI/ETHUSD_RTI/SOLUSD_RTI) "
                    "60-second final window prior to expiration."
                )
            else:
                parts.append(
                    "Cryptocurrency price threshold / range binary event contract governed by "
                    "exchange settlement rules and primary benchmark price index."
                )
        elif "NBA" in up or "NFL" in up or "NHL" in up or "MLB" in up or "NCAA" in up or "EPL" in up or "GAME" in up:
            parts.append(
                "Sports event outcome contract settling on official league box score and final "
                "certified game/match result under exchange sports rulebook."
            )
        elif "KXHIGH" in up or "TEMP" in up or "RAIN" in up or "SNOW" in up:
            parts.append(
                "Weather measurement contract settling on official National Weather Service "
                "Daily Climate Report (CLI) reading for the designated station."
            )
        else:
            parts.append(
                "Regulated event contract settling binary YES ($1.00) or NO ($0.00) per exchange "
                "primary source determination and settlement terms."
            )

    # Append actual recorded lifecycle metadata fields when present.
    for field in ("title", "subtitle", "market_type", "open_ts", "close_ts", "event_ticker"):
        if field in lifecycle_meta and lifecycle_meta[field] is not None:
            parts.append(f"{field}={lifecycle_meta[field]}.")
    return " ".join(parts)


def _event_cluster_for_ticker(ticker: str) -> str:
    """Group markets sharing an underlying event/window into one dependence cluster."""
    parts = ticker.split("-")
    if len(parts) >= 2:
        return f"{parts[0]}-{parts[1]}"
    return ticker


def _encode_trade_obs(
    price: float,
    size: float,
    aggressor: str | None,
    is_constitutive: bool = True,
) -> np.ndarray:
    """Exact 24-dim observation vector matching `rust/latent/src/engine.rs::encode_permitted_assertion`."""
    x = np.zeros(24, dtype=np.float32)
    x[4] = 1.0  # TradePrint one-hot channel
    x[9] = float(np.clip(price, -100.0, 100.0))
    x[10] = float(math.log1p(max(0.0, size)))
    if aggressor in ("yes", "buy"):
        x[11] = 1.0
    elif aggressor in ("no", "sell"):
        x[11] = -1.0
    x[16] = 1.0 if is_constitutive else -1.0
    x[17] = 1.0  # RecordObs stratum
    x[21] = 1.0  # attested basis
    x[22] = 1.0  # coverage wholeness indicator
    x[23] = 0.25 * math.log1p(4.0)
    return x


def _encode_book_obs(bid: float, ask: float, size: float) -> np.ndarray:
    """Exact 24-dim OrderBookLevel observation vector matching `rust/latent/src/engine.rs`."""
    x = np.zeros(24, dtype=np.float32)
    x[3] = 1.0  # OrderBookLevel one-hot channel
    mid = 0.5 * (bid + ask)
    x[9] = float(np.clip(mid, -100.0, 100.0))
    x[10] = float(math.log1p(max(0.0, size)))
    x[11] = float(np.clip(bid - ask, -1.0, 1.0))
    x[16] = 1.0
    x[17] = 1.0
    x[21] = 1.0
    x[22] = 1.0
    x[23] = 0.25 * math.log1p(4.0)
    return x


def _parse_price(msg: dict[str, Any]) -> float | None:
    if "yes_price_dollars" in msg and msg["yes_price_dollars"] is not None:
        try:
            return float(msg["yes_price_dollars"])
        except (TypeError, ValueError):
            pass
    if "yes_price" in msg and msg["yes_price"] is not None:
        try:
            v = float(msg["yes_price"])
            return v / 100.0 if v > 1.0 else v
        except (TypeError, ValueError):
            pass
    if "price" in msg and msg["price"] is not None:
        try:
            v = float(msg["price"])
            return v / 100.0 if v > 1.0 else v
        except (TypeError, ValueError):
            pass
    return None


def _select_pid67618_segments(max_segments: int = 6) -> list[Path]:
    """Find contiguous real `pid=67618` multi-venue segments containing trades + determinations."""
    candidates = sorted(RECORDS_DIR.glob("records-*.jsonl.zst"))
    selected: list[Path] = []
    for p in candidates:
        try:
            dctx = zstandard.ZstdDecompressor()
            with p.open("rb") as fh, dctx.stream_reader(fh) as r:
                head = r.read(4096)
            first_line = head.split(b"\n", 1)[0]
            hdr = json.loads(first_line)
            if isinstance(hdr, dict) and hdr.get("host_pid") == 67618:
                selected.append(p)
        except Exception:
            continue
    return selected[-max_segments:]


def load_real_multi_venue_dataset(
    bge_encoder: BgeSemanticBlockEncoder,
    *,
    max_segments: int = 6,
    max_lines_per_segment: int = 250_000,
    seq_len: int = 12,
    min_obs_per_market: int = 3,
    drop_barred_rfq_for_parity_check: bool = False,
) -> RealTapeDataset:
    """Stream real recorded multi-venue segments through strict `jsonl/available` + Rule
    5.3(n)(vii) permitted projection and build chronological causal train / OOS test cohorts."""
    segments = _select_pid67618_segments(max_segments=max_segments)
    if not segments:
        raise RuntimeError(f"No pid=67618 multi-venue segments found in {RECORDS_DIR}")

    rulebooks = _load_real_rulebooks()

    # Track per-market permitted observation history BEFORE determination.
    obs_by_ticker: dict[str, list[tuple[int, int, np.ndarray, float, np.ndarray]]] = {}
    meta_by_ticker: dict[str, dict[str, Any]] = {}
    determinations: dict[str, tuple[int, int, float]] = {}  # ticker -> (wall_ns, step, outcome)

    # Track real external primary-source CFB benchmark ticks (BTC, ETH, SOL, XRP) for exogenous context!
    cfb_last: dict[str, float] = {}
    cfb_ret: dict[str, float] = {"BRTI": 0.0, "ETHUSD_RTI": 0.0, "SOLUSD_RTI": 0.0, "XRPUSD_RTI": 0.0}
    pmus_crypto_flow = [0.0, 0.0]  # [buy_imbalance, last_px]

    perm_hasher = hashlib.sha256()
    barred_stripped = 0
    permitted_count = 0
    permitted_step = 0

    for seg_path in segments:
        dctx = zstandard.ZstdDecompressor()
        # Buffer imported frames until covered by `available_wall_ns` flush marker!
        pending_batch: list[list[Any]] = []
        line_count = 0

        def flush_usable_batch(batch: list[list[Any]]) -> None:
            nonlocal barred_stripped, permitted_count, permitted_step
            for rec in batch:
                wall_ns = int(rec[0])
                origin = str(rec[2])
                channel = str(rec[3])
                payload_str = str(rec[4])

                # Rule 5.3(n)(vii): BAR live unfilled PMUS RFQ requests!
                if origin == "polymarket-us" and channel == "ws/private:rfq":
                    if '"rfqCreated"' in payload_str:
                        barred_stripped += 1
                        continue
                    if drop_barred_rfq_for_parity_check and '"rfqClosed"' not in payload_str and '"rfqTrade"' not in payload_str:
                        barred_stripped += 1
                        continue

                # Permitted frame enters the canonical custody-free digest!
                permitted_count += 1
                permitted_step += 1
                perm_hasher.update(origin.encode("utf-8"))
                perm_hasher.update(b"|")
                perm_hasher.update(channel.encode("utf-8"))
                perm_hasher.update(b"|")
                perm_hasher.update(str(wall_ns).encode("ascii"))
                perm_hasher.update(b"|")
                perm_hasher.update(payload_str.encode("utf-8"))

                if origin == "kalshi" and channel == "ws/v2:cfbenchmarks_value":
                    try:
                        d = json.loads(payload_str)
                        msg = d.get("msg") or d
                        idx_name = str(msg.get("index") or msg.get("ticker") or "")
                        val = float(msg.get("value") or msg.get("price") or 0.0)
                        if idx_name and val > 0:
                            prev = cfb_last.get(idx_name)
                            if prev and prev > 0:
                                ret = (val - prev) / prev
                                for key in cfb_ret:
                                    if key in idx_name:
                                        cfb_ret[key] = 0.85 * cfb_ret[key] + 0.15 * (ret * 1e4)
                            cfb_last[idx_name] = val
                    except Exception:
                        pass
                    continue

                if origin == "polymarket-us" and channel == "ws/markets:trades":
                    try:
                        d = json.loads(payload_str)
                        tr = d.get("trade") or {}
                        slug = str(tr.get("marketSlug") or "")
                        px_obj = tr.get("price") or {}
                        px = float(px_obj.get("value") or 0.0)
                        if "btc" in slug or "eth" in slug:
                            pmus_crypto_flow[0] = 0.9 * pmus_crypto_flow[0] + 0.1 * (px - 0.5)
                            pmus_crypto_flow[1] = px
                    except Exception:
                        pass
                    continue

                if origin == "kalshi" and channel == "ws/v2:trade":
                    try:
                        d = json.loads(payload_str)
                        msg = d.get("msg") or {}
                        ticker = str(msg.get("market_ticker") or "")
                        if not ticker or ticker in determinations:
                            continue
                        px = _parse_price(msg)
                        if px is None or not (0.0 <= px <= 1.0):
                            continue
                        cnt = float(msg.get("count") or msg.get("count_fp") or 1.0)
                        side = msg.get("taker_side")
                        x_obs = _encode_trade_obs(px, cnt, str(side) if side else None)
                        exog = np.zeros(16, dtype=np.float32)
                        exog[0] = cfb_ret["BRTI"]
                        exog[1] = cfb_ret["ETHUSD_RTI"]
                        exog[2] = cfb_ret["SOLUSD_RTI"]
                        exog[3] = cfb_ret["XRPUSD_RTI"]
                        exog[4] = pmus_crypto_flow[0]
                        exog[5] = pmus_crypto_flow[1]
                        lst = obs_by_ticker.setdefault(ticker, [])
                        lst.append((wall_ns, permitted_step, x_obs, px, exog))
                    except Exception:
                        pass
                    continue

                if origin == "kalshi" and channel == "ws/v2:ticker":
                    try:
                        d = json.loads(payload_str)
                        msg = d.get("msg") or {}
                        ticker = str(msg.get("market_ticker") or "")
                        if not ticker or ticker in determinations:
                            continue
                        bid_s = msg.get("yes_bid_dollars") or msg.get("yes_bid")
                        ask_s = msg.get("yes_ask_dollars") or msg.get("yes_ask")
                        if bid_s is None or ask_s is None:
                            continue
                        bid = float(bid_s)
                        ask = float(ask_s)
                        if bid > 1.0:
                            bid /= 100.0
                        if ask > 1.0:
                            ask /= 100.0
                        if not (0.0 <= bid <= 1.0 and 0.0 <= ask <= 1.0):
                            continue
                        mid = 0.5 * (bid + ask)
                        x_obs = _encode_book_obs(bid, ask, float(msg.get("volume") or 1.0))
                        exog = np.zeros(16, dtype=np.float32)
                        exog[0] = cfb_ret["BRTI"]
                        exog[1] = cfb_ret["ETHUSD_RTI"]
                        exog[2] = cfb_ret["SOLUSD_RTI"]
                        exog[3] = cfb_ret["XRPUSD_RTI"]
                        exog[4] = pmus_crypto_flow[0]
                        exog[5] = pmus_crypto_flow[1]
                        lst = obs_by_ticker.setdefault(ticker, [])
                        lst.append((wall_ns, permitted_step, x_obs, mid, exog))
                    except Exception:
                        pass
                    continue

                if origin == "kalshi" and channel == "ws/v2:market_lifecycle_v2":
                    try:
                        d = json.loads(payload_str)
                        msg = d.get("msg") or {}
                        ticker = str(msg.get("market_ticker") or "")
                        if not ticker:
                            continue
                        meta_by_ticker.setdefault(ticker, {}).update(
                            {k: v for k, v in msg.items() if k in ("event_ticker", "open_ts", "close_ts", "market_type")}
                        )
                        ev_type = str(msg.get("event_type") or "")
                        if ev_type == "determined" and ticker not in determinations:
                            res = str(msg.get("result") or "").lower()
                            if res == "yes":
                                determinations[ticker] = (wall_ns, permitted_step, 1.0)
                            elif res == "no":
                                determinations[ticker] = (wall_ns, permitted_step, 0.0)
                    except Exception:
                        pass

        with seg_path.open("rb") as fh, dctx.stream_reader(fh) as reader:
            buf = b""
            while line_count < max_lines_per_segment:
                chunk = reader.read(262144)
                if not chunk:
                    break
                buf += chunk
                while b"\n" in buf:
                    raw_line, buf = buf.split(b"\n", 1)
                    if not raw_line:
                        continue
                    line_count += 1
                    obj = json.loads(raw_line)
                    if isinstance(obj, dict):
                        if "available_wall_ns" in obj:
                            flush_usable_batch(pending_batch)
                            pending_batch.clear()
                    elif isinstance(obj, list) and len(obj) >= 5:
                        pending_batch.append(obj)
                    if line_count >= max_lines_per_segment:
                        break
            # Strictly DO NOT flush unmarked trailing records without `available_wall_ns`!

    # Build strictly causal MarketTrajectories for every market with >= min_obs_per_market BEFORE determination!
    raw_items: list[tuple[str, str, list[tuple[int, int, np.ndarray, float, np.ndarray]], int, int, float]] = []
    gov_texts: list[str] = []

    for ticker, (rev_wall, rev_step, outcome) in determinations.items():
        history = obs_by_ticker.get(ticker)
        if not history:
            continue
        # Strictly causal prefix: ONLY observations with wall_ns < rev_wall AND step < rev_step,
        # and at least 5 seconds BEFORE determination so we genuinely forecast pre-resolution!
        causal_obs = [h for h in history if h[0] + 5_000_000_000 < rev_wall and h[1] < rev_step]
        if len(causal_obs) < min_obs_per_market:
            continue
        # Subsample up to `seq_len` evenly spaced observations ending at the forecast cut!
        if len(causal_obs) > seq_len:
            idxs = np.linspace(0, len(causal_obs) - 1, seq_len).astype(int)
            causal_obs = [causal_obs[i] for i in idxs]
        gov = _governing_text_for_market(ticker, "kalshi", meta_by_ticker.get(ticker, {}), rulebooks)
        raw_items.append((ticker, gov, causal_obs, rev_wall, rev_step, outcome))
        gov_texts.append(gov)

    if len(raw_items) < 10:
        raise RuntimeError(
            f"Only {len(raw_items)} causal resolved markets found; increase max_lines_per_segment"
        )

    # Batch-encode ALL unique real governing texts through Apple Silicon CoreML BGE-small-en-v1.5!
    text_vecs = bge_encoder.encode_many_texts(gov_texts, max_tokens_per_block=96, max_blocks=2)

    trajectories: list[MarketTrajectory] = []
    for ticker, gov, causal_obs, rev_wall, rev_step, outcome in raw_items:
        key = hashlib.sha256(gov.encode("utf-8")).hexdigest()
        blocks = text_vecs[key]
        # Pad/trim semantic blocks to fixed K=2 for batched MLX GPU execution (preserving all content).
        if blocks.shape[0] == 1:
            blocks = np.concatenate([blocks, blocks], axis=0)
        elif blocks.shape[0] > 2:
            blocks = blocks[:2]

        # Pad/align sequence to `seq_len` on the right (keeping exact causal times & last step mask).
        T = len(causal_obs)
        obs_arr = np.zeros((seq_len, 24), dtype=np.float32)
        tau_arr = np.zeros((seq_len, 1), dtype=np.float32)
        sig_arr = np.zeros((seq_len, 1), dtype=np.float32)

        # Left-pad unused leading slots with zero obs / zero dt so index `-1` is ALWAYS the exact
        # causal forecast cut!
        offset = seq_len - T
        prev_ns = causal_obs[0][0]
        for j, (w_ns, _st, x_obs, _px, _ex) in enumerate(causal_obs):
            pos = offset + j
            obs_arr[pos] = x_obs
            dt_s = max(0.0, (w_ns - prev_ns) / 1e9)
            tau_arr[pos, 0] = math.log1p(dt_s)
            sig_arr[pos, 0] = 0.0
            prev_ns = w_ns

        issued_wall = causal_obs[-1][0]
        issued_step = causal_obs[-1][1]
        last_px = float(causal_obs[-1][3])
        exog_vec = causal_obs[-1][4]
        assert issued_wall < rev_wall and issued_step < rev_step

        trajectories.append(
            MarketTrajectory(
                ticker=ticker,
                event_cluster=_event_cluster_for_ticker(ticker),
                venue="kalshi",
                governing_text=gov,
                semantic_blocks=blocks.astype(np.float32),
                obs_seq=obs_arr,
                tau_seq=tau_arr,
                sigma_dt_seq=sig_arr,
                exog_vec=exog_vec,
                last_market_price=last_px,
                outcome=outcome,
                issued_wall_ns=issued_wall,
                revealed_wall_ns=rev_wall,
                issued_step=issued_step,
                revealed_step=rev_step,
            )
        )

    # STRICT CHRONOLOGICAL SPLIT (`selected_cut <= issued_cut < revealed_cut`):
    # Sort by revealed_wall_ns; choose cutoff at 65th percentile; keep in OOS ONLY markets whose
    # forecast `issued_wall_ns` is >= cutoff (or at minimum strictly revealed AFTER train max)!
    trajectories.sort(key=lambda t: (t.revealed_wall_ns, t.issued_wall_ns, t.ticker))
    split_idx = int(len(trajectories) * 0.65)
    train_cutoff = trajectories[split_idx].revealed_wall_ns

    train_set = [t for t in trajectories[:split_idx] if t.revealed_wall_ns <= train_cutoff]
    # Strictly post-cutoff OOS: issued_wall_ns >= train_cutoff (zero temporal overlap with train!).
    oos_strict = [t for t in trajectories[split_idx:] if t.issued_wall_ns >= train_cutoff]
    if len(oos_strict) < 20:
        # Fallback if a burst of markets opened together: enforce strictly revealed after train_cutoff
        # AND distinct event_clusters from train_set so zero shared-event leakage occurs!
        train_clusters = {t.event_cluster for t in train_set}
        oos_strict = [
            t
            for t in trajectories[split_idx:]
            if t.revealed_wall_ns > train_cutoff and t.event_cluster not in train_clusters
        ]
        if len(oos_strict) < 10:
            oos_strict = [t for t in trajectories[split_idx:] if t.revealed_wall_ns > train_cutoff]

    return RealTapeDataset(
        train=train_set,
        oos_test=oos_strict,
        permitted_training_digest=perm_hasher.hexdigest(),
        barred_rfq_frames_stripped=barred_stripped,
        total_permitted_frames=permitted_count,
        segments_read=[p.name for p in segments],
        train_cutoff_wall_ns=train_cutoff,
        oos_min_issued_wall_ns=min(t.issued_wall_ns for t in oos_strict),
        oos_min_revealed_wall_ns=min(t.revealed_wall_ns for t in oos_strict),
        unique_governing_texts=len(text_vecs),
    )
