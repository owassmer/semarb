"""Export strictly causal untouched OOS predictions of `semarb-zstar-v2` into the exact JSONL
schema expected by `/Users/owenwassmer/dev/semarb/docs/local/audits/code-review/scripts/audit_prelive_gate.py`
Gate 4 (`--predictions`, `--train-max-det-ns`)!

Emits THREE strictly zero-stale-quote, zero-mid-fallback cohorts:
1. `gate4_oos_full.jsonl`: ALL `2,948` untouched resolved OOS markets (trades attached strictly on
   fresh two-sided exact ask/bid OR fresh real trade prints + 1c crossing slip, zero stale quotes);
2. `gate4_oos_fresh_two_sided.jsonl`: Strictly fresh two-sided liquid tickers (`0.01 <= bid < ask <= 0.99`,
   spread <= 10c) executing at FULL OBSERVED SPREAD (`ask` for BUY, `bid` for SELL);
3. `gate4_oos_cfb_primary_source.jsonl`: Strictly CFB primary-source-linked liquid markets (fresh
   two-sided full-spread tickers + fresh real trade prints with 1c slip).
"""
from __future__ import annotations

import json
import pickle
from pathlib import Path
from typing import Any

import mlx.core as mx
import numpy as np

from model.architecture import ArchSpec, ZStarModel
from model.calibration import kalshi_taker_fee_usd
from model.real_tape_dataset import DATASET_CACHE_PATH
from model.train_and_export import DEFAULT_OUT_DIR, _evaluate_cohort

OUT_DIR = DEFAULT_OUT_DIR


def _load_exported_model(bundle_dir: Path) -> ZStarModel:
    manifest = json.loads((bundle_dir / "manifest.json").read_text(encoding="utf-8"))
    w_flat = np.frombuffer((bundle_dir / "weights.bin").read_bytes(), dtype="<f4")
    spec = ArchSpec(**manifest["spec"])
    model = ZStarModel(spec=spec, seed=0)
    for tmeta in manifest["tensors"]:
        off = int(tmeta["offset_floats"])
        ln = int(tmeta["len_floats"])
        arr = w_flat[off : off + ln].reshape(tmeta["shape"])
        setattr(model, str(tmeta["name"]).replace(".", "_"), mx.array(arr))
    return model


def _build_gate4_record(
    t: Any,
    p_law: float,
    *,
    min_edge_buffer: float = 0.015,
) -> tuple[dict[str, Any], bool, bool]:
    """Return `(record, is_fresh_two_sided, is_fresh_trade_print)` with ZERO stale-quote fallback!"""
    is_trade = bool(float(t.obs_seq[-1, 4]) == 1.0)
    bid, ask = t.last_bid, t.last_ask
    is_fresh_two_sided = (
        (not is_trade)
        and bid is not None
        and ask is not None
        and 0.01 <= bid < ask <= 0.99
        and (ask - bid) <= 0.10
    )

    p_mkt_clipped = min(max(float(t.last_market_price), 0.001), 0.999)
    p_law_clipped = min(max(float(p_law), 0.001), 0.999)

    rec: dict[str, Any] = {
        "t_pose_ns": int(t.issued_wall_ns),
        "market_id": t.ticker,
        "event_id": t.event_cluster,
        "p_market": round(p_mkt_clipped, 6),
        "p_law": round(p_law_clipped, 6),
        "outcome_y": float(t.outcome),
    }

    # Attach strictly executable zero-stale-quote taker proposals ONLY!
    if is_fresh_two_sided:
        assert bid is not None and ask is not None
        fy = kalshi_taker_fee_usd(ask, 1, centicent=True)
        buy_no = 1.0 - bid
        fn = kalshi_taker_fee_usd(buy_no, 1, centicent=True)
        ey = p_law_clipped - ask - fy
        en = (1.0 - p_law_clipped) - buy_no - fn
        if ey >= min_edge_buffer and ey >= en:
            rec.update(
                {
                    "side": "BUY",
                    "qty": "1",
                    "fill_price": f"{ask:.4f}",
                    "fee_rule": "kalshi_taker",
                    "fee_multiplier": "1",
                }
            )
        elif en >= min_edge_buffer:
            # In Gate 4 schema, SELL YES at `fill_price = bid` == BUY NO at `1 - bid`!
            rec.update(
                {
                    "side": "SELL",
                    "qty": "1",
                    "fill_price": f"{bid:.4f}",
                    "fee_rule": "kalshi_taker",
                    "fee_multiplier": "1",
                }
            )
    elif is_trade and 0.01 <= float(t.last_market_price) <= 0.99:
        px = float(t.last_market_price)
        buy_yes = min(0.99, px + 0.01)
        sell_yes = max(0.01, px - 0.01)  # 1 - sell_yes = (1 - px) + 0.01
        fy = kalshi_taker_fee_usd(buy_yes, 1, centicent=True)
        fn = kalshi_taker_fee_usd(1.0 - sell_yes, 1, centicent=True)
        ey = p_law_clipped - buy_yes - fy
        en = (1.0 - p_law_clipped) - (1.0 - sell_yes) - fn
        if ey >= min_edge_buffer and ey >= en:
            rec.update(
                {
                    "side": "BUY",
                    "qty": "1",
                    "fill_price": f"{buy_yes:.4f}",
                    "fee_rule": "kalshi_taker",
                    "fee_multiplier": "1",
                }
            )
        elif en >= min_edge_buffer:
            rec.update(
                {
                    "side": "SELL",
                    "qty": "1",
                    "fill_price": f"{sell_yes:.4f}",
                    "fee_rule": "kalshi_taker",
                    "fee_multiplier": "1",
                }
            )

    return rec, is_fresh_two_sided, is_trade


def export_gate4_jsonl() -> dict[str, Any]:
    _sig, ds = pickle.loads(DATASET_CACHE_PATH.read_bytes())
    model = _load_exported_model(OUT_DIR)
    probs, _, _ = _evaluate_cohort(model, ds.oos_test)

    train_max_det_ns = int(ds.val_cutoff_wall_ns)
    full_rows: list[dict[str, Any]] = []
    fresh_2s_rows: list[dict[str, Any]] = []
    cfb_liquid_rows: list[dict[str, Any]] = []

    for t, p in zip(ds.oos_test, probs):
        assert int(t.issued_wall_ns) >= train_max_det_ns, (
            f"Causal violation: {t.issued_wall_ns} < {train_max_det_ns}"
        )
        rec, is_2s, is_tr = _build_gate4_record(t, p)
        full_rows.append(rec)
        if is_2s:
            fresh_2s_rows.append(rec)
        if t.has_primary_source_signal and (is_2s or is_tr):
            cfb_liquid_rows.append(rec)

    p_full = OUT_DIR / "gate4_oos_full.jsonl"
    p_2s = OUT_DIR / "gate4_oos_fresh_two_sided.jsonl"
    p_cfb = OUT_DIR / "gate4_oos_cfb_primary_source.jsonl"
    for path, rows in ((p_full, full_rows), (p_2s, fresh_2s_rows), (p_cfb, cfb_liquid_rows)):
        path.write_text("\n".join(json.dumps(r) for r in rows) + "\n", encoding="utf-8")

    meta = {
        "train_max_det_ns": train_max_det_ns,
        "oos_censored_count_unwritten": int(ds.oos_censored_count),
        "full_path": str(p_full),
        "full_count": len(full_rows),
        "fresh_two_sided_path": str(p_2s),
        "fresh_two_sided_count": len(fresh_2s_rows),
        "cfb_liquid_path": str(p_cfb),
        "cfb_liquid_count": len(cfb_liquid_rows),
    }
    print(json.dumps(meta, indent=2), flush=True)
    return meta


if __name__ == "__main__":
    export_gate4_jsonl()
