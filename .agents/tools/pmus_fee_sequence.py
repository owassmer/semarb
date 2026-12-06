"""Measure which fee rule and which sequence of an order's fills reproduce what Polymarket US collected.

Usage: pmus_fee_sequence.py [COEFFICIENT [RULE]]

Reads the desk's activity history (tests/fixtures/exchange_truth/pmus_activities.json.gz). For
every order, it charges the taker fills in each candidate sequence under each candidate rule and
counts the fills, and the orders, on which the rule gives what the venue collected. Then it prints
every order on which the best pair still differs, fill by fill, or with RULE given, every order
on which that rule differs in the sequence by time and execution id. Read-only.

Rules, with e the exact fee of a fill, S the sum of exact fees over the order's fills so far,
C the sum collected before the fill, and R rounding to the cent with a half going to the even cent:
  own         R(e)
  published   the smaller of R(e) and R(S) - C
  cumulative  R(S) - C

It then measures the cumulative rule again with S and C running over a part of the order's fills
in place of all of them: the fills against one resting order, the fills of one trade link, and the
fills at one price.
"""

from __future__ import annotations

import gzip
import json
import sys
from fractions import Fraction as F
from pathlib import Path

from semarb.ontology.amounts import round_to
from semarb.ontology.types import Rounding

FIX = Path(__file__).resolve().parents[2] / "tests" / "fixtures" / "exchange_truth"
CENT = F(1, 100)


def R(x: F) -> F:
    return round_to(Rounding.halfEven, CENT, x)


def charge(rule: str, exacts: list[F]) -> list[F]:
    out, total, collected = [], F(0), F(0)
    for e in exacts:
        total += e
        if rule == "own":
            c = R(e)
        elif rule == "published":
            c = min(R(e), R(total) - collected)
        else:
            c = R(total) - collected
        collected += c
        out.append(c)
    return out


def main() -> None:
    coefficient = F(sys.argv[1]) if len(sys.argv) > 1 else F("0.0695")
    activities = json.loads(gzip.decompress((FIX / "pmus_activities.json.gz").read_bytes()))
    orders: dict[str, list] = {}
    for index, activity in enumerate(activities):
        if activity["type"] != "ACTIVITY_TYPE_TRADE":
            continue
        trade = activity["trade"]
        if not trade["isAggressor"]:
            continue
        ours = trade["aggressorExecution"]
        q, p = F(ours["lastShares"]), F(ours["lastPx"]["value"])
        orders.setdefault(ours["order"]["id"], []).append(dict(
            passive=(trade.get("passive") or {}).get("id"), link=trade.get("tradeLinkId"),
            order={k: ours["order"].get(k) for k in (
                "type", "tif", "intent", "action", "side", "outcomeSide", "quantity", "cumQuantity", "manualOrderIndicator",
                "commissionsBasisPoints", "state",
            )} | {
                "cash": (ours["order"].get("cashOrderQty") or {}).get("value"), "limit": (ours["order"].get("price") or {}).get("value"),
                "total": (ours["order"].get("commissionNotionalTotalCollected") or {}).get("value"),
                "passive_tif": (trade.get("passive") or {}).get("tif"), "passive_intent": (trade.get("passive") or {}).get("intent"),
            },
            index=index, time=ours["transactTime"], execution=ours["id"], trade=trade["id"], quantity=q, price=p,
            exact=coefficient * q * p * (1 - p), collected=F(ours["commissionNotionalCollected"]["value"]),
            market=trade["marketSlug"],
        ))
    sequences = {
        "time, execution id": lambda f: (f["time"], f["execution"]),
        "time, trade id": lambda f: (f["time"], f["trade"]),
        "listing order": lambda f: f["index"],
        "listing order reversed": lambda f: -f["index"],
        "time, listing reversed": lambda f: (f["time"], -f["index"]),
        "time, price, execution id": lambda f: (f["time"], f["price"], f["execution"]),
        "time, price descending, execution id": lambda f: (f["time"], -f["price"], f["execution"]),
    }
    fills = sum(len(o) for o in orders.values())
    multi = sum(1 for o in orders.values() if len(o) > 1)
    print(f"{fills} taker fills on {len(orders)} orders, {multi} of them with more than one fill; coefficient {coefficient}")
    best = None
    for rule in ("own", "published", "cumulative"):
        for name, key in sequences.items():
            same = whole = 0
            for o in orders.values():
                ordered = sorted(o, key=key)
                got = charge(rule, [f["exact"] for f in ordered])
                hits = sum(g == f["collected"] for g, f in zip(got, ordered))
                same += hits
                whole += hits == len(ordered)
            print(f"  {rule:10s} in {name:38s}: {same} of {fills} fills, {whole} of {len(orders)} orders")
            if best is None or same > best[0]:
                best = (same, rule, name, key)
    base = sequences["time, execution id"]
    for part in ("passive", "link", "price"):
        same = whole = 0
        groups = 0
        for o in orders.values():
            ordered = sorted(o, key=base)
            got: dict[int, F] = {}
            keys = list(dict.fromkeys(f[part] for f in ordered))
            groups += len(keys)
            for k in keys:
                members = [f for f in ordered if f[part] == k]
                for f, g in zip(members, charge("cumulative", [m["exact"] for m in members])):
                    got[f["index"]] = g
            hits = sum(got[f["index"]] == f["collected"] for f in ordered)
            same += hits
            whole += hits == len(ordered)
        print(f"  cumulative over the fills of one {part:8s} ({groups} parts): {same} of {fills} fills, {whole} of {len(orders)} orders")
    _, rule, name, key = best
    if len(sys.argv) > 2:
        rule, name = sys.argv[2], "time, execution id"
        key = sequences[name]
    print(f"orders on which {rule} in {name} still differs, and the order's totals:")
    for order_id, o in orders.items():
        ordered = sorted(o, key=key)
        got = charge(rule, [f["exact"] for f in ordered])
        if all(g == f["collected"] for g, f in zip(got, ordered)):
            continue
        total_exact = sum(f["exact"] for f in ordered)
        print(f"  {order_id} {ordered[0]['market'][:44]}: exact total {float(total_exact):.6f}, collected {float(sum(f['collected'] for f in ordered)):.2f}, rule {float(sum(got)):.2f}")
        print(f"     order: {json.dumps(ordered[0]['order'])}")
        for g, f in zip(got, ordered):
            print(f"     #{f['index']:5d} {f['time'][11:30]} {f['execution']} {float(f['quantity']):g} @ {float(f['price']):g} exact {float(f['exact']):.6f} collected {float(f['collected']):.2f} rule {float(g):.2f}")


if __name__ == "__main__":
    main()
