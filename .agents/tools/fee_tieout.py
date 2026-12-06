"""Run the laws over the desk's recorded account histories and compare with what each venue charged and states.

Usage: fee_tieout.py

Reads tests/fixtures/exchange_truth (the desk's own Polymarket US activity history, and its Kalshi
fills and orders: raw responses of the venues' read endpoints), writes each as a world with
semarb/ontology/recorded.py, and prints: for each fee term, how many fills the term charges what
the venue collected; for Polymarket US, the balance of the keeper's books beside the balance the
venue states, and each posting on which the books and the terms differ. Read-only.
"""

from __future__ import annotations

import gzip
import json
import time
from fractions import Fraction as F
from pathlib import Path

from semarb.ontology import instances, law
from semarb.ontology.recorded import fee_on, kalshi_account, keep_books, pmus_account

FIX = Path(__file__).resolve().parents[2] / "tests" / "fixtures" / "exchange_truth"


def load(name: str):
    path = FIX / name
    return json.loads(gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes())


def pmus() -> None:
    activities = load("pmus_activities.json.gz")
    stated = F(str(load("pmus_account_balances.json")["balances"][0]["currentBalance"]))
    for coefficient in ("0.0695", "0.11"):
        started = time.time()
        v = pmus_account(activities, instances.pmus_fee_as_published(F(coefficient)))
        due = law.dues(v.rows.world(), v.last, v.account)
        fees = {m.fee for m in v.markets.values()}
        differing = [c for c in v.charged if fee_on(due, c.fill, fees) != c.collected]
        print(f"PMUS fee as published at {coefficient}: {len(v.charged) - len(differing)} of {len(v.charged)} fills charged what the venue collected ({time.time() - started:.1f} s)")
        if coefficient != "0.0695":
            continue
        for c in differing:
            print(f"    {c.when[:26]} order {c.order} {'taker' if c.taker else 'maker'} {float(c.quantity):g} @ {float(c.price):g}: collected {float(c.collected):.2f}, term {float(fee_on(due, c.fill, fees)):.2f}  {c.market[:40]}")
        keep_books(v)
        w = v.rows.world()
        postings = law.postings_at(w, v.last, v.account)
        balance = law.balance_of(postings, instances.USD)
        open_positions = sum(1 for m in v.markets.values() if law.balance_of(postings, m.held) != 0)
        missing, extra = law.unposted(w, v.last, v.account)
        print(
            f"  the keeper's books: {len(postings)} postings on {len(v.markets)} markets; balance {float(balance):.4f} against "
            f"{float(stated):.4f} stated; {open_positions} positions open; cash credited {float(v.credited):g}"
        )
        print(f"  against the terms: {len(missing)} due and unposted, {len(extra)} posted beyond what is due")
        for p in missing:
            print(f"    due      {p.performs.name[:60]} {float(p.amount):.2f} on {p.cause.name}")
        for p in extra:
            adjusts = law.may_adjust(w, v.last, v.account, p.performs)
            print(f"    posted   {p.performs.name[:60]} {float(p.amount):.2f} on {p.cause.name if p.cause else 'the keeper own act'}; within the keeper's discretion: {adjusts}")


def kalshi() -> None:
    fills, orders = load("kalshi_fills.json.gz"), load("kalshi_orders.json.gz")
    for maker in ("0", "0.0175"):
        v = kalshi_account(fills, orders, taker=F(7, 100), maker=F(maker), precision=F(1, 10_000))
        due = law.dues(v.rows.world(), v.last, v.account)
        fees = {m.fee for m in v.markets.values()} | {v.rounding}
        differing = [c for c in v.charged if fee_on(due, c.fill, fees) != c.collected]
        by_order: dict[str, list] = {}
        for c in v.charged:
            by_order.setdefault(c.order, []).append(c)
        orders_differing = [
            o for o, cs in by_order.items() if sum(fee_on(due, c.fill, fees) for c in cs) != sum(c.collected for c in cs)
        ]
        print(
            f"Kalshi maker coefficient {maker}: {len(v.charged) - len(differing)} of {len(v.charged)} fills charged what the venue "
            f"collected; {len(by_order) - len(orders_differing)} of {len(by_order)} orders charged the venue's total"
        )
        for c in differing[:8]:
            print(f"    {c.when} order {c.order[:8]} {'taker' if c.taker else 'maker'} {c.quantity} @ {c.price}: collected {c.collected}, terms {fee_on(due, c.fill, fees)}  {c.market}")


if __name__ == "__main__":
    pmus()
    kalshi()
