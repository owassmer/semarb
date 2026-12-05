"""Whole-book RFQ counterfactual. All in-window trades compete for the same venue cash."""

import collections
import json
import math
import os
import sqlite3
import sys
from pathlib import Path

from scipy.optimize import linprog
from scipy.sparse import coo_matrix

OUT = Path(__file__).resolve().parent
BUDGET = float(os.environ.get("VENUE_BUDGET", "155.4499"))
BUY = "SIDE_BUY"
SELL = "SIDE_SELL"


def decode(raw):
    legs = json.loads(raw or "[]")
    pairs = [(l["symbol"], l["side"]) if isinstance(l, dict) else tuple(l) for l in legs]
    if (
        not pairs
        or any(not m or side not in (BUY, SELL) for m, side in pairs)
        or len({m for m, s in pairs}) != len(pairs)
    ):
        return ()
    return tuple(sorted((m, side == BUY) for m, side in pairs))


def book_at(db, sid):
    prices = {}
    for m, bid, ask, bq, aq in db.execute(
        "select market_id,bid,ask,bid_qty,ask_qty from markets where venue='pmus' and snapshot_id=?", (sid,)
    ):
        for sign, px, q in ((True, ask, aq), (False, None if bid is None else 1 - bid, bq)):
            if px is not None and 0 < px < 1 and q >= 0.01:
                prices[m, sign] = (px + 0.0695 * px * (1 - px), q)
    return prices


def exact_peak(claims):
    # Branch on genuinely conflicting coordinates only. Once none remain,
    # one Boolean world simultaneously pays every surviving conjunction.
    sides = collections.defaultdict(set)
    for literals, _ in claims:
        for m, sign in literals:
            sides[m].add(sign)
    for market, values in sides.items():
        if len(values) == 2:
            return max(
                exact_peak([(l, q) for l, q in claims if (market, not sign) not in l])
                for sign in (False, True)
            )
    return sum(q for _, q in claims)


def solve(rows, books, reuse, budget=BUDGET, residual_credit=None):
    if residual_credit and reuse:
        raise ValueError("A retained residual requires its own inventory allocation")
    # A parent pays for any child containing it. Conditional on that parent, each
    # other literal partitions its payout into complementary branches. A unit of
    # inventory can support both branches. Different partitions share parent size.
    choices = [tuple(p for p in claim if p in books) for _, _, _, _, claim in rows]
    pivots = collections.defaultdict(lambda: collections.defaultdict(set))
    if reuse:
        for (_, _, _, _, claim), parents in zip(rows, choices):
            for p in parents:
                for m, s in claim:
                    if m != p[0]:
                        pivots[p][m].add(s)
    groups = {p: {m for m, sided in vals.items() if len(sided) == 2} for p, vals in pivots.items()}
    bounds, obj, rhs, ri, ci, vs = [], [], [budget], [], [], []

    def row(b):
        rhs.append(b)
        return len(rhs) - 1

    def var(c, upper, items):
        j = len(obj)
        obj.append(c)
        bounds.append((0, upper))
        for i, v in items:
            ri.append(i)
            ci.append(j)
            vs.append(v)
        return j

    parent_rows, parent_vars, branches, sold = {}, {}, {}, []
    for p in set(p for pp in choices for p in pp):
        r = parent_rows[p] = row(0)
        cost, q = books[p]
        parent_vars[p] = var(cost, math.floor(q * 100 + 1e-7) / 100, [(r, -1), (0, cost)])
        for m in groups.get(p, ()):
            a, b = row(0), row(0)
            var(0, None, [(a, -1), (b, -1), (r, 1)])
            branches[p, m] = (a, b)
    for n, ((tid, t, px, qty, claim), parents) in enumerate(zip(rows, choices)):
        if not parents:
            continue
        limit = row(math.floor(qty * 100 + 1e-7) / 100)
        net = px - (0.03 if len(claim) > 1 else 0) * px * (1 - px)
        for p in parents:
            options = [(m, s) for m, s in claim if (p, m) in branches]
            for opt in options or [None]:
                cap = parent_rows[p] if opt is None else branches[p, opt[0]][opt[1]]
                credit = residual_credit(n, p) if residual_credit else 0.0
                v = var(-(net + credit), None, [(0, 1 - net), (limit, 1), (cap, 1)])
                sold.append((v, n, p, opt))
    if not obj:
        return {"net": 0, "cash": 0, "offered": 0, "parents": 0, "prints": 0, "arity": {}, "lp": 0}, {}
    A = coo_matrix((vs, (ri, ci)), shape=(len(rhs), len(obj))).tocsr()
    res = linprog(obj, A_ub=A, b_ub=rhs, bounds=bounds, method="highs")
    assert res.success, res.message
    assigned = collections.defaultdict(int)
    totals = collections.Counter()
    details = []
    for v, n, p, opt in sold:
        q = math.floor(res.x[v] * 100 + 1e-7)
        if q:
            assigned[p, opt] += q
            totals[n] += q
            details.append((rows[n][0], p, opt, q))
    positions = {}
    for p in parent_vars:
        q = assigned.get((p, None), 0) + sum(
            max(assigned.get((p, (m, True)), 0), assigned.get((p, (m, False)), 0)) for m in groups.get(p, ())
        )
        if q:
            positions[p] = q
            assert q <= books[p][1] * 100 + 1e-6
    exposures = collections.defaultdict(list)
    by_id = {r[0]: r[-1] for r in rows}
    for tid, p, opt, q in details:
        assert p in by_id[tid]
        exposures[p].append((by_id[tid], q))
    maxima = {p: exact_peak(items) for p, items in exposures.items()}
    assert all(q <= positions[p] for p, q in maxima.items())
    basis = sum(books[p][0] * q / 100 for p, q in positions.items())
    prem = 0
    units = 0
    arity = collections.Counter()
    for n, q in totals.items():
        _, _, px, available, legs = rows[n]
        assert q <= available * 100 + 1e-6
        prem += (px - (0.03 if len(legs) > 1 else 0) * px * (1 - px)) * q / 100
        units += q / 100
        arity[len(legs)] += 1
    cash = basis + units - prem
    assert cash <= budget + 1e-7
    return dict(
        net=prem - basis,
        cash=cash,
        offered=len(sold),
        parents=len(positions),
        prints=len(totals),
        arity=dict(arity),
        lp=-res.fun,
        units=units,
        parent_units=sum(positions.values()) / 100,
        exact_peak_units=sum(maxima.values()) / 100,
        maximum_distinct_prints_per_parent=max(
            (len({tid for tid, parent, _, _ in details if parent == p}) for p in positions), default=0
        ),
        assignments=details,
    ), positions


def chronological(rows, books, previous):
    # Choose inventory with only prior trades; reserve enough for each child at the
    # parent's all-in basis. Public-price crosses are observed, priority is unknown.
    _, inv = solve(previous, books, False)
    cost = sum(books[p][0] * q / 100 for p, q in inv.items())
    free = BUDGET - cost
    remaining = dict(inv)
    receipts = qty = 0
    n = 0
    for _, _, px, vol, claim in rows:
        net = px - (0.03 if len(claim) > 1 else 0) * px * (1 - px)
        used = 0
        vol = math.floor(vol * 100 + 1e-7)
        for p in sorted((p for p in claim if remaining.get(p, 0) > 0), key=lambda p: books[p][0]):
            if net < books[p][0]:
                continue
            take = min(vol, remaining[p], math.floor(100 * free / (1 - net) + 1e-7))
            vol -= take
            remaining[p] -= take
            free -= (1 - net) * take / 100
            receipts += net * take / 100
            used += take
        if used:
            n += 1
            qty += used / 100
    return dict(
        basis=cost, prints=n, units=qty, premiums=receipts, cash_floor=receipts - cost, parents=len(inv)
    )


def main():
    hist, capt, pub = [sqlite3.connect(f"file:{x}?mode=ro", uri=True) for x in sys.argv[1:4]]
    end = int(sys.argv[4])
    start = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    trades = {}
    terms = {}
    times = {}
    conflicting = set()
    epochs = []

    def add(sym, raw, t):
        legs = decode(raw)
        if legs:
            if sym in terms and terms[sym] != legs:
                conflicting.add(sym)
            terms[sym] = legs
            times[sym] = min(t, times.get(sym, t))

    for db in (hist, capt):
        db.execute("begin")
        for sid, t in db.execute(
            "select snapshot_id,captured_at_ms from snapshots where captured_at_ms<?", (end,)
        ):
            epochs.append((t, sid, db))
        for sym, raw, t in db.execute(
            "select combo_symbol,legs_json,captured_at_ms from rfqs join snapshots using(snapshot_id)"
        ):
            add(sym, raw, t)
        for tid, sym, t, px, q, side, raw in db.execute(
            "select trade_id,combo_symbol,executed_at_ms,price,qty_decimal,aggressor_side,matched_legs_json from rfq_trades"
        ):
            trades[tid] = (sym, t, px, q, side)
            if raw:
                add(sym, raw, end)
    pub.execute("begin")
    for sym, raw, t in pub.execute("select symbol,legs,ts from inquiries"):
        add(sym, raw, t)
    for sym, raw, t in pub.execute("select symbol,legs,verified from terms"):
        add(sym, raw, t)
    for tid, sym, t, px, q, side in pub.execute("select id,symbol,ts,price,qty,side from trades"):
        trades[tid] = (sym, t, px, q, side)
    epochs = sorted(e for e in epochs if e[0] >= start)
    ordered = sorted(
        [
            (t, tid, sym, px, q, side)
            for tid, (sym, t, px, q, side) in trades.items()
            if epochs[0][0] <= t < end
        ]
    )

    def subset(low, high, asof=False):
        return [
            (tid, t, px, q, terms[sym])
            for t, tid, sym, px, q, side in ordered
            if low <= t < high
            and side == BUY
            and sym in terms
            and sym not in conflicting
            and (not asof or times[sym] <= t)
        ]

    summary = {
        "budget": BUDGET,
        "trades": len(ordered),
        "sides": dict(collections.Counter(r[-1] for r in ordered)),
        "resolved_buys": len(subset(0, end)),
        "resolved_asof": len(subset(0, end, True)),
        "arity": dict(collections.Counter(len(r[-1]) for r in subset(0, end))),
        "conflicting_symbols": len(conflicting),
        "end": end,
        "windows": [],
    }
    remaining = {}
    held_cost = {}
    cash = BUDGET
    persist_basis = 0
    persist_premium = 0
    persist_sales = 0
    persist_qty = 0
    prev_rows = []
    last_price = {}
    for ix, (t, sid, db) in enumerate(epochs):
        stop = epochs[ix + 1][0] if ix + 1 < len(epochs) else end
        books = book_at(db, sid)
        rows = subset(t, stop)
        a, _ = solve(rows, books, False)
        b, _ = solve(rows, books, True)
        prev = epochs[ix - 1][0] if ix else t
        ch = chronological(subset(t, stop, True), books, subset(prev, t, True))
        # Stage parent acquisitions at the current displayed book using only the
        # preceding interval’s already public terms. Each acquired lot stays
        # funded across window boundaries. No scheduled settlement is assumed.
        buys = {}
        if cash >= 0.01 and prev_rows:
            _, buys = solve(prev_rows, books, False, cash)
            for p, q in buys.items():
                cost = books[p][0]
                persist_basis += cost * q / 100
                cash -= cost * q / 100
        for tid, ts, px, qty, claim in subset(t, stop, True):
            quote = last_price.get(claim)
            last_price[claim] = px
            if quote is None or px < quote:
                continue
            net = quote - (0.03 if len(claim) > 1 else 0) * quote * (1 - quote)
            vol = math.floor(qty * 100 + 1e-7)
            used = 0
            for p in sorted((p for p in claim if remaining.get(p, 0) > 0), key=held_cost.get):
                if net < held_cost[p] or cash <= 0:
                    continue
                q = min(remaining[p], vol, math.floor(100 * cash / (1 - net) + 1e-7))
                cash -= (1 - net) * q / 100
                remaining[p] -= q
                vol -= q
                used += q
            if used:
                persist_sales += 1
                persist_qty += used / 100
                persist_premium += net * used / 100
        assert cash >= -1e-6
        for p, q in buys.items():
            held_cost[p] = max(books[p][0], held_cost.get(p, 0))
            remaining[p] = remaining.get(p, 0) + q
        prev_rows = subset(t, stop, True)
        record = dict(
            start=t,
            end=stop,
            snapshot=sid,
            book_sides=len(books),
            all_prints=sum(t <= r[0] < stop for r in ordered),
            known_buys=len(rows),
            covered_buys=sum(any(p in books for p in claim) for *_, claim in rows),
            single=a,
            joint=b,
            chronological=ch,
        )
        summary["windows"].append(record)
    summary["persistent"] = dict(
        starting_cash=BUDGET,
        free_cash=cash,
        basis=persist_basis,
        premiums=persist_premium,
        crossed_prints=persist_sales,
        sold_units=persist_qty,
        terminal_cash_floor=persist_premium - persist_basis,
    )
    (OUT / os.environ.get("PORTFOLIO_RESULT", "portfolio.json")).write_text(
        json.dumps(summary, separators=(",", ":"))
    )
    print({k: v for k, v in summary.items() if k != "windows"})
    for k in ["single", "joint", "chronological"]:
        print(
            k,
            {
                j: round(sum(w[k].get(j, 0) for w in summary["windows"]), 4)
                for j in ["net", "cash_floor", "premiums", "basis", "prints", "units", "parent_units"]
            },
        )


if __name__ == "__main__":
    main()
