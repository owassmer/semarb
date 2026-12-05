"""Time-ordered, funded, two-sided same-contract shadow quotes using only earlier public prices."""

from collections import Counter, defaultdict, deque
from pathlib import Path
import json
import sqlite3
import sys

out = Path(__file__).parent
BUDGET = 155.4499


def replay(trades, fraction):
    inventory = defaultdict(deque)
    basis = defaultdict(float)
    paid = Counter()
    seen = {}
    cash = BUDGET
    deployed = 0
    recycled = 0
    earned = 0
    n_buy = n_sale = 0
    max_locked = 0
    for t, tid, sym, side, px, qty in trades:
        # A prior transaction sets the displayed-price counterfactual for the next
        # observation; never use the new execution to choose its own quote.
        prior = seen.get(sym)
        seen[sym] = px
        if prior is None:
            continue
        vol = int(qty * 100 + 1e-8)
        if side == "SIDE_SELL" and px <= prior:
            unit = prior + 0.03 * prior * (1 - prior)
            take = (
                min(
                    vol,
                    int(100 * cash / unit + 1e-8),
                    int(max(0, BUDGET * fraction - basis[sym]) * 100 / unit + 1e-8),
                )
                if unit > 0
                else 0
            )
            if take:
                amount = take / 100 * unit
                cash -= amount
                deployed += amount
                basis[sym] += amount
                inventory[sym].append([take, unit])
                n_buy += 1
        elif side == "SIDE_BUY" and px >= prior:
            net = prior - 0.03 * prior * (1 - prior)
            q = 0
            while vol and inventory[sym] and net >= inventory[sym][0][1]:
                shares, unit = inventory[sym][0]
                take = min(shares, vol)
                vol -= take
                q += take
                recovered = take / 100 * unit
                basis[sym] -= recovered
                recycled += recovered
                cash += take / 100 * net
                earned += take / 100 * (net - unit)
                if shares == take:
                    inventory[sym].popleft()
                else:
                    inventory[sym][0][0] -= take
            n_sale += bool(q)
        assert cash >= -1e-6
        max_locked = max(max_locked, BUDGET + earned - cash)
    locked = sum(basis.values())
    assert abs(cash + locked - BUDGET - earned) < 1e-6
    return dict(
        cash=cash,
        open_basis=locked,
        closed_spread=earned,
        purchases=n_buy,
        sales=n_sale,
        recycled_basis=recycled,
        max_locked=max_locked,
        deployed=deployed,
        open_contracts=sum(bool(q) for q in inventory.values()),
    )


def main():
    db = sqlite3.connect(sys.argv[1])
    data = {r[1]: r for r in db.execute("select ts,id,symbol,side,price,qty from trades")}
    for f in sys.argv[2:]:
        cx = sqlite3.connect(f"file:{f}?mode=ro", uri=True)
        for row in cx.execute(
            "select executed_at_ms,trade_id,combo_symbol,aggressor_side,price,qty_decimal from rfq_trades"
        ):
            data[row[1]] = row
    tape = sorted(
        r for r in data.values() if 1796379127394 <= r[0] < 1796434853278 and 0 < r[-2] < 1 and r[-1] > 0
    )
    cases = {str(frac): replay(tape, frac) for frac in [0.01, 0.05, 0.25, 1.0]}
    (out / "turnover.json").write_text(
        json.dumps(
            dict(
                prints=len(tape),
                symbols=len({r[2] for r in tape}),
                events_by_side=dict(Counter(r[3] for r in tape)),
                cases=cases,
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
