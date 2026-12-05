"""Reprice every reference-model receipt against every possible number of paying held nominees."""

import json
from fractions import Fraction as F
from pathlib import Path
import httpx

out = Path(__file__).parent / "final-live"
state = json.load(open(out / "reference-state.json"))
cp = json.load(open(out / "reference-checkpoint.json"))
rows = []
with httpx.Client(timeout=25) as http:
    for r in state["recent_receipts"]:
        if not r["accepted"]:
            continue
        eid = r["policy_id"].split(":")[-1]
        ev = (
            http.get("https://gateway.polymarket.us/v1/events", params={"slug": eid, "limit": 1})
            .raise_for_status()
            .json()["events"][0]
        )
        assert ev["slug"] == eid
        contracts = {m["slug"]: m for m in ev["markets"]}
        h = [l for l in cp["owned_inventory"] if l["lot_id"].rsplit(":", 1)[0] == r["policy_id"]]
        q = sorted([-F(l["net_qty"]) for l in h], reverse=True)
        assert min(q) > 0
        prem = sum(-F(l["net_qty"]) * F(l["avg_entry_price"]) for l in h) - F(str(r["upfront_fees_usd"]))
        evidence = [
            {
                k: contracts[l["instrument_id"]].get(k)
                for k in ["slug", "description", "contractTermsUrl", "title"]
            }
            for l in h
        ]
        rows.append(
            dict(
                event=eid,
                contracts=evidence,
                reported=r["expected_settlement_floor_usd"],
                cash_used=r["buying_power_used_usd"],
                stress=[float(prem - sum(q[:k])) for k in range(len(q) + 1)],
            )
        )
(out / "reference-payouts.json").write_text(json.dumps(rows, indent=1))
print([(k, sum(r["stress"][min(k, len(r["stress"]) - 1)] for r in rows)) for k in (1, 2, 3, 4, 5)])
print(
    sum(len(r["contracts"]) for r in rows),
    sum("nominat" in x["description"].lower() for r in rows for x in r["contracts"]),
)
