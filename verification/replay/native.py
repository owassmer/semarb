"""Reconstruct each whole selected portfolio and send it through the native successor verifier."""

import collections, json, sqlite3, sys, time
from pathlib import Path
from fractions import Fraction
from semarb.growth.coverable_policy import InventoryLot, can_portfolio_support_joint_actions
from semarb.dynamic.dated_filtration import VenueKind
from portfolio import decode, exact_peak

out = Path(__file__).parent
pub = sqlite3.connect(sys.argv[1])
ids = {r[0]: r[1] for r in pub.execute("select id,symbol from trades")}
terms = {s: decode(l) for s, l in pub.execute("select symbol,legs from inquiries group by symbol")}
terms.update({s: decode(l) for s, l in pub.execute("select symbol,legs from terms")})
for path in sys.argv[2:]:
    c = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
    ids.update(dict(c.execute("select trade_id,combo_symbol from rfq_trades")))
    terms.update(
        {
            s: decode(l)
            for s, l in c.execute(
                "select combo_symbol,legs_json from rfqs where legs_json!='[]' group by combo_symbol"
            )
        }
    )
port = json.load(open(out / "portfolio.json"))
results = []
for w in port["windows"]:
    sold = collections.Counter()
    by_parent = collections.defaultdict(lambda: collections.Counter())
    for tid, p, split, q in w["joint"].get("assignments", []):
        sold[tid] += q
        by_parent[tuple(p)][terms[ids[tid]]] += q
    if not sold:
        continue
    parents = []
    for (m, s), claims in by_parent.items():
        q = exact_peak(list(claims.items()))
        parents.append(
            InventoryLot(VenueKind.PMUS, m, Fraction(q if s else -q, 100), Fraction(1, 2), lot_id=f"{m}.{s}")
        )
    children = [
        ([(m, "SIDE_BUY" if s else "SIDE_SELL") for m, s in terms[ids[tid]]], q / 100)
        for tid, q in sold.items()
    ]
    a = time.perf_counter()
    ok = can_portfolio_support_joint_actions(owned_inventory=parents, additional_short_combos=children)
    results.append(
        dict(
            snapshot=w["snapshot"],
            parents=len(parents),
            children=len(children),
            markets=len({m for legs, q in children for m, s in legs}),
            accepted=bool(ok),
            ms=round(1000 * (time.perf_counter() - a), 2),
        )
    )
dest = Path(sys.argv[0]).parent / ("native-" + __import__("os").environ.get("VARIANT", "improved") + ".json")
dest.write_text(json.dumps(results, indent=1))
print(len(results), sum(r["accepted"] for r in results))
