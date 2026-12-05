"""Time the native connectivity step on every resolved public signed combo."""

import math, sqlite3, time, statistics, sys, json
from collections import Counter
from pathlib import Path
from portfolio import decode

out = Path(__file__).parent
db = sqlite3.connect(sys.argv[1])
terms = {sym: decode(raw) for sym, raw in db.execute("select symbol,legs from inquiries group by symbol")}
terms.update({sym: decode(raw) for sym, raw in db.execute("select symbol,legs from terms")})
for path in sys.argv[2:]:
    c = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
    terms.update(
        {
            sym: decode(l)
            for sym, l in c.execute(
                "select combo_symbol,legs_json from rfqs where legs_json!='[]' group by combo_symbol"
            )
        }
    )
rows = [
    tuple(m for m, s in terms.get(sym, ()))
    for (sym,) in db.execute(
        "select distinct symbol from trades where ts>=1796429183050 and ts<1796434853278"
    )
    if terms.get(sym)
]


def build(star):
    a = {}
    for ms in rows:
        for m in ms:
            a.setdefault(m, set())
        if star:
            for m in ms[1:]:
                a[ms[0]].add(m)
                a[m].add(ms[0])
        else:
            for i, m in enumerate(ms):
                for n in ms[i + 1 :]:
                    a[m].add(n)
                    a[n].add(m)
    groups = set()
    seen = set()
    for m in a:
        if m in seen:
            continue
        part = {m}
        stack = [m]
        seen.add(m)
        while stack:
            n = stack.pop()
            for x in a[n] - seen:
                part.add(x)
                seen.add(x)
                stack.append(x)
        groups.add(frozenset(part))
    return groups, sum(map(len, a.values())) // 2


measures = {}
ref = None
for name in ["clique", "star"]:
    reps = []
    for _ in range(5):
        t = time.perf_counter()
        g, n = build(name == "star")
        reps.append(time.perf_counter() - t)
    if ref is None:
        ref = g
    assert g == ref
    measures[name] = dict(
        median_seconds=statistics.median(reps),
        edges=n,
        components=len(g),
        edge_visits=sum((len(r) - 1 if name == "star" else math.comb(len(r), 2)) for r in rows),
    )
(out / "components.json").write_text(
    json.dumps(dict(combos=len(rows), arities=dict(Counter(map(len, rows))), measurements=measures), indent=1)
)
