"""Capped, recorded live Baseten `bison-1` System One read pass against active overnight Kalshi
multi-leg events & Polymarket US governing rulebooks.

Enforces:
- Strict spend cap (`max_usd = 0.05` -> <= 500k input tokens at $0.10/M);
- Zero secret logging (reads `BASETEN_API_KEY` strictly in memory via `DeskSystemOneClient`);
- Positive conservative ontology-grounded questions (`Settled` vs `NotSettledByText`), keeping
  full reported probability distributions intact;
- Exact SHA-256 `request_digest`, `reply_digest`, `deployment_version`, live book sums, and
  flagged structural dislocations saved to `model/artifacts/bison_live_reads_20261207.json`.
"""
from __future__ import annotations

import hashlib
import json
import time
from pathlib import Path
from typing import Any

import httpx

from model.semantic_blocks import DeskSystemOneClient

OUT_PATH = Path("/Users/owenwassmer/dev/semarb-codec/model/artifacts/bison_live_reads_20261207.json")
KALSHI_EVENTS_URL = "https://api.elections.kalshi.com/trade-api/v2/events"
BISON_USD_PER_M_INPUT = 0.10


def _fetch_live_kalshi_multi_leg_events(limit: int = 40) -> list[dict[str, Any]]:
    """Fetch active open Kalshi events with nested markets and live bids/asks + verbatim rules."""
    events: list[dict[str, Any]] = []
    with httpx.Client(timeout=15.0) as client:
        resp = client.get(
            KALSHI_EVENTS_URL,
            params={"status": "open", "with_nested_markets": "true", "limit": limit},
        )
        resp.raise_for_status()
        for ev in resp.json().get("events") or []:
            mkts = [
                m
                for m in (ev.get("markets") or [])
                if m.get("status") in ("active", "open") and m.get("rules_primary")
            ]
            if not mkts:
                continue
            ask_sum = 0.0
            bid_sum = 0.0
            vol_sum = 0.0
            valid_quotes = 0
            for m in mkts:
                ya = m.get("yes_ask_dollars")
                yb = m.get("yes_bid_dollars")
                if ya is not None and yb is not None:
                    ask_sum += float(ya)
                    bid_sum += float(yb)
                    valid_quotes += 1
                vol_sum += float(m.get("volume") or 0.0)
            events.append(
                {
                    "event_ticker": ev.get("event_ticker"),
                    "series_ticker": ev.get("series_ticker"),
                    "title": ev.get("title"),
                    "mutually_exclusive_flag": ev.get("mutually_exclusive"),
                    "n_markets": len(mkts),
                    "valid_quotes": valid_quotes,
                    "yes_ask_sum": round(ask_sum, 4),
                    "yes_bid_sum": round(bid_sum, 4),
                    "total_volume": vol_sum,
                    "markets": mkts,
                }
            )
    # Prioritize active multi-leg events with live quotes and high volume or interesting basket sums!
    events.sort(
        key=lambda e: (
            1 if e["n_markets"] >= 3 and e["valid_quotes"] == e["n_markets"] else 0,
            1 if (e["n_markets"] >= 3 and (e["yes_ask_sum"] < 1.0 or e["yes_bid_sum"] > 1.0)) else 0,
            e["total_volume"],
        ),
        reverse=True,
    )
    return events


def _build_event_context(ev: dict[str, Any]) -> str:
    mkts = ev["markets"]
    lines = [
        f"Event: {ev['event_ticker']} ({ev['title']})",
        f"Venue mutually_exclusive metadata flag: {ev['mutually_exclusive_flag']}",
        f"Number of currently listed open contracts: {len(mkts)}",
        "Listed contracts and verbatim governing rules:",
    ]
    for m in mkts[:12]:
        lines.append(
            f"- {m.get('ticker')} ({m.get('yes_sub_title') or m.get('title')}): "
            f"yes_bid={m.get('yes_bid_dollars')} yes_ask={m.get('yes_ask_dollars')} | "
            f"rules_primary: {m.get('rules_primary')} | "
            f"rules_secondary: {m.get('rules_secondary') or ''}"
        )
    if len(mkts) > 12:
        lines.append(f"... ({len(mkts) - 12} additional legs in the same event; same rule family)")
    return "\n".join(lines)[:14_000]


def _bison_questions() -> dict[str, dict[str, Any]]:
    return {
        "mutually_exclusive": {
            "type": "choice",
            "instructions": (
                "Based strictly on the verbatim governing rules provided above, can at most one "
                "of the listed contracts resolve YES?"
            ),
            "criteria": {
                "yes_mutually_exclusive": "The text positively establishes that at most one listed contract can resolve YES.",
                "no_multiple_can_pay": "The text positively allows two or more listed contracts to resolve YES simultaneously.",
                "not_settled_by_text": "The provided text leaves mutual exclusivity open or underspecified.",
            },
        },
        "exhaustive_listed_set": {
            "type": "choice",
            "instructions": (
                "Based strictly on the verbatim governing rules provided above, must at least one "
                "of the CURRENTLY LISTED contracts resolve YES, or can every currently listed "
                "contract resolve NO (for example via an unlisted candidate, tie, cancellation, or outside range)?"
            ),
            "criteria": {
                "yes_exhaustive": "The text positively guarantees at least one currently listed contract resolves YES.",
                "no_all_no_possible": "The text admits a valid outcome in which every currently listed contract resolves NO.",
                "not_settled_by_text": "The provided text does not settle exhaustiveness.",
            },
        },
        "void_or_discretion": {
            "type": "choice",
            "instructions": (
                "Does the verbatim governing text explicitly provide for voiding, early cancellation, "
                "fractional/prorated payout, or exchange/source discretion in edge cases?"
            ),
            "criteria": {
                "yes_void_or_discretion": "Yes, the text states voiding, prorating, fallback, or exchange discretion clauses.",
                "no_strict_binary": "No, the text specifies strictly binary $1/$0 resolution with no stated discretion.",
                "not_settled_by_text": "Not settled by the provided text.",
            },
        },
        "deterministic_primary_source": {
            "type": "noul",
            "instructions": (
                "Does the governing text name an objective, deterministic primary data source or "
                "official agency publication that settles the contract without subjective judgment?"
            ),
            "criteria": {
                "true": "Yes, a named objective primary source / formula settles the contract.",
                "false": "No, settlement involves subjective or unnamed sources.",
            },
        },
    }


def run_bison_live_pass(*, max_events: int = 12, max_usd: float = 0.05) -> dict[str, Any]:
    t0 = time.perf_counter()
    events = _fetch_live_kalshi_multi_leg_events(limit=40)
    selected = events[:max_events]
    client = DeskSystemOneClient(authorize_spend=True, timeout_s=60.0)
    questions = _bison_questions()

    results: list[dict[str, Any]] = []
    total_tokens = 0
    total_cost_usd = 0.0
    flagged_dislocations: list[dict[str, Any]] = []

    for ev in selected:
        if total_cost_usd >= max_usd:
            break
        ctx = _build_event_context(ev)
        ctx_sha = hashlib.sha256(ctx.encode("utf-8")).hexdigest()
        reply = client.ask("bison", ctx, questions)
        cost = reply.input_tokens * BISON_USD_PER_M_INPUT / 1e6
        total_tokens += reply.input_tokens
        total_cost_usd += cost

        # Normalize reported probabilities without collapsing ties!
        ans = reply.answers
        exh = (ans.get("exhaustive_listed_set") or {}).get("probabilities") or {}
        mex = (ans.get("mutually_exclusive") or {}).get("probabilities") or {}
        void_p = (ans.get("void_or_discretion") or {}).get("probabilities") or {}
        det_p = (ans.get("deterministic_primary_source") or {}).get("noul")

        p_exh = float(exh.get("yes_exhaustive") or 0.0)
        p_all_no = float(exh.get("no_all_no_possible") or 0.0)
        p_mex = float(mex.get("yes_mutually_exclusive") or 0.0)

        # Check structural arbitrage candidates strictly gated by bison-1's reading!
        structural_note = "no_structural_dislocation"
        if ev["n_markets"] >= 2 and ev["valid_quotes"] == ev["n_markets"]:
            if ev["yes_ask_sum"] < 0.995:
                if p_exh >= 0.85:
                    structural_note = (
                        f"CANDIDATE_BUY_BASKET_DISLOCATION(ask_sum={ev['yes_ask_sum']}, p_exh={p_exh:.3f})"
                    )
                    flagged_dislocations.append(
                        {
                            "event_ticker": ev["event_ticker"],
                            "side": "buy_all_yes",
                            "ask_sum": ev["yes_ask_sum"],
                            "p_exhaustive": p_exh,
                            "p_all_no": p_all_no,
                        }
                    )
                else:
                    structural_note = (
                        f"GUARDED_NON_EXHAUSTIVE_TRAP(ask_sum={ev['yes_ask_sum']}, p_all_no={p_all_no:.3f})"
                    )
            elif ev["yes_bid_sum"] > 1.005:
                if p_mex >= 0.85:
                    structural_note = (
                        f"CANDIDATE_SELL_BASKET_DISLOCATION(bid_sum={ev['yes_bid_sum']}, p_mex={p_mex:.3f})"
                    )
                    flagged_dislocations.append(
                        {
                            "event_ticker": ev["event_ticker"],
                            "side": "sell_all_yes",
                            "bid_sum": ev["yes_bid_sum"],
                            "p_mutually_exclusive": p_mex,
                        }
                    )
                else:
                    structural_note = (
                        f"GUARDED_MULTI_PAYOUT_TRAP(bid_sum={ev['yes_bid_sum']}, p_mex={p_mex:.3f})"
                    )

        row = {
            "event_ticker": ev["event_ticker"],
            "title": ev["title"],
            "n_markets": ev["n_markets"],
            "yes_bid_sum": ev["yes_bid_sum"],
            "yes_ask_sum": ev["yes_ask_sum"],
            "total_volume": ev["total_volume"],
            "context_sha256": ctx_sha,
            "model_slug": reply.model_slug,
            "deployment_version": reply.deployment_version,
            "request_digest": reply.request_digest,
            "reply_digest": reply.reply_digest,
            "input_tokens": reply.input_tokens,
            "cost_usd": round(cost, 6),
            "bison_mutually_exclusive_probs": mex,
            "bison_exhaustive_probs": exh,
            "bison_void_or_discretion_probs": void_p,
            "bison_deterministic_primary_source_p": det_p,
            "structural_assessment": structural_note,
        }
        results.append(row)
        print(
            f"  [bison-1] {ev['event_ticker']} (n={ev['n_markets']}, bid={ev['yes_bid_sum']:.3f}, "
            f"ask={ev['yes_ask_sum']:.3f}) -> p_mex={p_mex:.3f}, p_exh={p_exh:.3f}, "
            f"p_all_no={p_all_no:.3f} | {structural_note}",
            flush=True,
        )

    out = {
        "model_slug": "decision-models/baseten-bison-latest",
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "events_read": len(results),
        "total_input_tokens": total_tokens,
        "total_cost_usd": round(total_cost_usd, 6),
        "flagged_dislocations": flagged_dislocations,
        "reads": results,
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(
        f"[bison-1 done] events={len(results)}, tokens={total_tokens}, "
        f"cost=${total_cost_usd:.5f}, flagged={len(flagged_dislocations)}",
        flush=True,
    )
    return out


if __name__ == "__main__":
    run_bison_live_pass()
