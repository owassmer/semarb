"""Isolated 10-Minute Micro-Regime Analyzer & Cross-Window Meta-Synthesis.

Slices ONLY the isolated `[end - window_minutes, end]` span from `data/equity_history.jsonl`
and `data/order_events.jsonl` to analyze micro-regime patterns (trendiness / Kaufman efficiency,
realized-vol shifts, expiry boundary clustering, pillar/venue fill conversion, and isolated
equity delta), appends the structured record to `data/window_analyses.jsonl`, and computes a
rolling cross-window meta-synthesis across the full 8-hour live daemon!
"""

from __future__ import annotations

from collections import Counter, defaultdict
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
from typing import Any


def _parse_iso(ts: str) -> datetime | None:
    if not ts:
        return None
    try:
        dt = datetime.fromisoformat(ts.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt
    except Exception:
        return None


def _read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    rows: list[dict[str, Any]] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        raw = raw.strip()
        if not raw:
            continue
        try:
            obj = json.loads(raw)
            if isinstance(obj, dict):
                rows.append(obj)
        except Exception:
            continue
    return rows


def _path_efficiency(prices: list[float]) -> float:
    """Kaufman path-efficiency ratio in [0, 1]: 1.0 = pure monotonic trend, 0.0 = pure chop/mean-reversion."""
    if len(prices) < 2:
        return 0.0
    net = abs(prices[-1] - prices[0])
    gross = sum(abs(prices[i] - prices[i - 1]) for i in range(1, len(prices)))
    if gross <= 1e-12:
        return 0.0
    return round(min(1.0, net / gross), 4)


def analyze_isolated_window(
    *,
    data_dir: Path,
    window_minutes: float = 10.0,
    end_utc: datetime | None = None,
) -> dict[str, Any]:
    """Extract pure isolated `[end - window_minutes, end]` metrics with zero lookback bleed."""
    end_dt = end_utc or datetime.now(timezone.utc)
    start_dt = end_dt - timedelta(minutes=window_minutes)

    eq_rows = [
        r
        for r in _read_jsonl(data_dir / "equity_history.jsonl")
        if (dt := _parse_iso(str(r.get("ts_utc") or ""))) is not None and start_dt <= dt <= end_dt
    ]
    ev_rows = [
        r
        for r in _read_jsonl(data_dir / "order_events.jsonl")
        if (dt := _parse_iso(str(r.get("ts_utc") or ""))) is not None and start_dt <= dt <= end_dt
    ]

    eq_start = float(eq_rows[0]["total_usd"]) if eq_rows else None
    eq_end = float(eq_rows[-1]["total_usd"]) if eq_rows else None
    eq_delta = round(eq_end - eq_start, 4) if (eq_start is not None and eq_end is not None) else 0.0
    pmus_delta = round(float(eq_rows[-1]["pmus_usd"]) - float(eq_rows[0]["pmus_usd"]), 4) if len(eq_rows) >= 2 else 0.0
    kalshi_delta = round(float(eq_rows[-1]["kalshi_usd"]) - float(eq_rows[0]["kalshi_usd"]), 4) if len(eq_rows) >= 2 else 0.0

    btc_px = [float(r["btc"]) for r in eq_rows if r.get("btc")]
    eth_px = [float(r["eth"]) for r in eq_rows if r.get("eth")]
    sol_px = [float(r["sol"]) for r in eq_rows if r.get("sol")]
    vol_btc_vals = [float(r["vol_btc"]) for r in eq_rows if r.get("vol_btc")]

    def _ret_bps(series: list[float]) -> float:
        if len(series) < 2 or series[0] <= 0:
            return 0.0
        return round((series[-1] / series[0] - 1.0) * 10_000.0, 2)

    btc_eff = _path_efficiency(btc_px)
    btc_ret = _ret_bps(btc_px)
    mean_vol = round(sum(vol_btc_vals) / len(vol_btc_vals), 4) if vol_btc_vals else 0.0
    vol_regime = "storm" if mean_vol >= 2.0 else ("elevated" if mean_vol >= 1.1 else "normal")
    price_regime = "trending" if (btc_eff >= 0.55 and abs(btc_ret) >= 15.0) else ("choppy_mean_revert" if btc_eff <= 0.30 else "mixed")

    # Classify clock-boundary slot (settlement clustering at :55-:05 hourly, :10-:20 / :25-:35 / :40-:50 15m)
    minute = end_dt.minute
    if minute <= 5 or minute >= 55:
        clock_slot = "hourly_expiry_boundary"
    elif minute in (14, 15, 16, 29, 30, 31, 44, 45, 46):
        clock_slot = "quarter_hour_boundary"
    else:
        clock_slot = "mid_interval"

    by_venue: dict[str, dict[str, int]] = defaultdict(lambda: {"sent": 0, "accepted": 0, "rejected": 0})
    by_pillar: dict[str, dict[str, int]] = defaultdict(lambda: {"sent": 0, "accepted": 0, "rejected": 0})
    error_counts: Counter[str] = Counter()

    for ev in ev_rows:
        v = str(ev.get("venue") or "unknown")
        p = str(ev.get("pillar") or "unknown")
        acc = bool(ev.get("accepted"))
        by_venue[v]["sent"] += 1
        by_pillar[p]["sent"] += 1
        if acc:
            by_venue[v]["accepted"] += 1
            by_pillar[p]["accepted"] += 1
        else:
            by_venue[v]["rejected"] += 1
            by_pillar[p]["rejected"] += 1
            error_counts[str(ev.get("status") or "err")] += 1

    return {
        "window_start_utc": start_dt.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "window_end_utc": end_dt.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "window_minutes": window_minutes,
        "samples": len(eq_rows),
        "equity_start_usd": eq_start,
        "equity_end_usd": eq_end,
        "equity_delta_usd": eq_delta,
        "pmus_delta_usd": pmus_delta,
        "kalshi_delta_usd": kalshi_delta,
        "btc_ret_bps": btc_ret,
        "eth_ret_bps": _ret_bps(eth_px),
        "sol_ret_bps": _ret_bps(sol_px),
        "btc_path_efficiency": btc_eff,
        "btc_mean_vol": mean_vol,
        "vol_regime": vol_regime,
        "price_regime": price_regime,
        "clock_slot": clock_slot,
        "orders_sent": len(ev_rows),
        "orders_accepted": sum(1 for e in ev_rows if e.get("accepted")),
        "orders_rejected": sum(1 for e in ev_rows if not e.get("accepted")),
        "by_venue": dict(by_venue),
        "by_pillar": dict(by_pillar),
        "top_errors": dict(error_counts.most_common(5)),
    }


def append_window_record(
    record: dict[str, Any],
    *,
    data_dir: Path,
    pattern_note: str = "",
    action_taken: str = "",
) -> dict[str, Any]:
    """Persist an isolated 10-minute window analysis record with human/agent pattern synthesis notes."""
    out_path = data_dir / "window_analyses.jsonl"
    existing = _read_jsonl(out_path)
    full = {
        "window_index": len(existing) + 1,
        **record,
        "pattern_note": pattern_note,
        "action_taken": action_taken,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(full, separators=(",", ":")) + "\n")
    return full


def synthesize_windows(data_dir: Path) -> dict[str, Any]:
    """Cross-window meta-synthesis over all isolated 10-minute windows accumulated so far."""
    windows = _read_jsonl(data_dir / "window_analyses.jsonl")
    if not windows:
        return {"n_windows": 0, "cumulative_window_delta_usd": 0.0, "by_price_regime": {}, "by_clock_slot": {}, "by_vol_regime": {}}

    def _agg(field: str) -> dict[str, dict[str, Any]]:
        buckets: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for w in windows:
            buckets[str(w.get(field) or "unknown")].append(w)
        out: dict[str, dict[str, Any]] = {}
        for k, items in sorted(buckets.items()):
            deltas = [float(x.get("equity_delta_usd") or 0.0) for x in items]
            accs = sum(int(x.get("orders_accepted") or 0) for x in items)
            sent = sum(int(x.get("orders_sent") or 0) for x in items)
            out[k] = {
                "n_windows": len(items),
                "total_delta_usd": round(sum(deltas), 4),
                "avg_delta_usd": round(sum(deltas) / len(deltas), 4),
                "win_windows": sum(1 for d in deltas if d > 0),
                "orders_accepted": accs,
                "accept_rate": round(accs / sent, 3) if sent > 0 else 0.0,
            }
        return out

    return {
        "n_windows": len(windows),
        "cumulative_window_delta_usd": round(sum(float(w.get("equity_delta_usd") or 0.0) for w in windows), 4),
        "by_price_regime": _agg("price_regime"),
        "by_vol_regime": _agg("vol_regime"),
        "by_clock_slot": _agg("clock_slot"),
        "latest_window": windows[-1],
    }
