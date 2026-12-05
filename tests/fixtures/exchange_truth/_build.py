"""Rebuild the recorded-exchange fixtures from raw GET captures (run from the repo root).

    python tests/fixtures/exchange_truth/_build.py data/exchange_payloads/<full capture> data/exchange_payloads/<order/fill capture>

Raw captures stay in `data/exchange_payloads/` (gitignored). This script copies what the tests read and
blanks account identifiers: Kalshi `user_id`, and on PMUS balance changes the payment references.
"""
from __future__ import annotations

import glob
import gzip
import json
import pathlib
import sys

FULL, ORDERS = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
OUT = pathlib.Path(__file__).parent
_PAYMENT_KEYS = ("externalId", "paymentMethod", "metadata", "description", "checkMessage", "paypal", "promoCode", "failureReason")


def _scrub_change(ch: dict) -> None:
    for k in _PAYMENT_KEYS:
        if k in ch:
            ch[k] = None
    for t in ch.get("transactions") or []:
        _scrub_change(t)


def _gz(name: str, obj: object) -> None:
    with gzip.GzipFile(OUT / name, "wb", mtime=0) as f:
        f.write(json.dumps(obj, separators=(",", ":"), sort_keys=True).encode())


def _pages(pattern: str, key: str) -> list:
    return [x for p in sorted(glob.glob(str(pattern))) for x in json.load(open(p))[key]]


acts = _pages(FULL / "pmus/portfolio_activities_p*.json", "activities")
for a in acts:
    if isinstance(a.get("accountBalanceChange"), dict):
        _scrub_change(a["accountBalanceChange"])
_gz("pmus_activities.json.gz", acts)
for src, dst in (("pmus/account_balances.json", "pmus_account_balances.json"), ("pmus/portfolio_positions.json", "pmus_portfolio_positions.json"), ("kalshi/portfolio_balance.json", "kalshi_balance.json")):
    (OUT / dst).write_text(json.dumps(json.load(open(FULL / src)), indent=1, sort_keys=True) + "\n")
(OUT / "pmus_order_found.json").write_text(json.dumps(json.load(open(ORDERS / "pmus/order_E44C1GJG15P5.json")), indent=1, sort_keys=True) + "\n")
(OUT / "pmus_order_not_found.json").write_text(json.dumps(json.load(open(ORDERS / "pmus/order_E3V47MDG15S4.json")), indent=1, sort_keys=True) + "\n")

fills = _pages(ORDERS / "kalshi/portfolio_fills_p*.json", "fills")
orders = _pages(ORDERS / "kalshi/portfolio_orders_*_p*.json", "orders")
for o in orders:
    o["user_id"] = None
_gz("kalshi_fills.json.gz", fills)
_gz("kalshi_orders.json.gz", orders)
_gz("kalshi_settlements.json.gz", _pages(ORDERS / "kalshi/portfolio_settlements_p*.json", "settlements"))
first_fill_ts = min(f["ts"] for f in fills)
deposits = [d for d in json.load(open(FULL / "kalshi/portfolio_deposits.json"))["deposits"] if d["created_ts"] >= first_fill_ts]
(OUT / "kalshi_deposits_in_window.json").write_text(json.dumps({"deposits": deposits, "first_fill_ts": first_fill_ts}, indent=1, sort_keys=True) + "\n")
partial = json.load(open(ORDERS / "kalshi/order_01a23d7e-e0d8-7025-a35a-7ed277960096.json"))
partial["order"]["user_id"] = None
(OUT / "kalshi_order_canceled_partial.json").write_text(json.dumps(partial, indent=1, sort_keys=True) + "\n")
print("activities", len(acts), "kalshi fills", len(fills), "orders", len(orders), "in-window deposits", len(deposits))
