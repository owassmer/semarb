"""Recompute every chosen receipt from held quantities, individual listings and the two payout regimes."""

import collections
import csv
import json
import sys
from fractions import Fraction as F
from pathlib import Path
import httpx

out = Path(__file__).parent
state = json.load(open(sys.argv[1]))
lots = collections.defaultdict(list)
for l in json.load(open(sys.argv[2]))["owned_inventory"]:
    lots[l["lot_id"].rsplit(":", 1)[0]].append(l)
report = []
records = []
surfaces = []
with httpx.Client(timeout=30) as http:
    for r in state["recent_receipts"]:
        key = r["policy_id"]
        eid = key.split(":")[-1]
        holdings = lots[key]
        ev = (
            http.get("https://gateway.polymarket.us/v1/events", params={"slug": eid, "limit": 1})
            .raise_for_status()
            .json()["events"][0]
        )
        assert ev["slug"] == eid
        docs = {m["slug"]: m for m in ev["markets"]}
        raw = []
        for h in holdings:
            m = docs[h["instrument_id"]]
            raw.append(
                {
                    k: m.get(k)
                    for k in [
                        "slug",
                        "description",
                        "contractTermsUrl",
                        "title",
                        "outcomes",
                        "minimumTradeQty",
                    ]
                }
            )
        records.append(dict(event=eid, title=ev["title"], event_fields=sorted(ev), contracts=raw))
        # These investor-facing listings explicitly define the individual nomination predicate.
        assert all("nominat" in m["description"].lower() for m in raw)
        k = 5 if "99th Oscars" in raw[0]["description"] else 8 if "Box Office" in ev["title"] else 6
        q = sorted([-F(str(h["net_qty"])) for h in holdings], reverse=True)
        assert all(v > 0 for v in q)
        prem = sum(-F(str(h["net_qty"])) * F(str(h["avg_entry_price"])) for h in holdings) - F(
            str(r["upfront_fees_usd"])
        )
        floor = prem - max(q)
        assert r["accepted"] and r["dry_run"]
        report.append(
            [
                eid,
                len(q),
                k,
                float(prem),
                float(floor),
                float(prem - sum(q[:k])),
                r["buying_power_used_usd"],
                r["expected_settlement_floor_usd"],
                float(floor) - r["expected_settlement_floor_usd"],
            ]
        )
        surfaces.append([eid, *[float(prem - sum(q[:j])) for j in range(1, max(len(q), 8) + 1)]])
with (out / "receipts.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(
        [
            "event",
            "held_legs",
            "nomination_slots",
            "net_premiums",
            "unit_total_payout_floor",
            "individual_nomination_stress",
            "receipt_buying_power",
            "reported_floor",
            "floor_difference",
        ]
    )
    w.writerows(report)
(out / "listing-terms.json").write_text(json.dumps(records, indent=1))
(out / "receipt-cardinality-surface.json").write_text(json.dumps(surfaces))
print(
    {
        k: sum(row[i] for row in report)
        for i, k in [(1, "held_legs"), (3, "premiums"), (4, "one"), (5, "individual"), (6, "buying_power")]
    }
)
print("positive independent", sum(r[5] > 0 for r in report))
