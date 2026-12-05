"""Bind the official 84th Golden Globes nomination counts to the full captured venue listing."""

import hashlib, json, sqlite3, sys
from pathlib import Path
import httpx

from semarb.universe.settlement_bindings import listing_fingerprint

out = Path(__file__).parent / "evidence"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


db = sqlite3.connect(f"file:{sys.argv[1]}?mode=ro", uri=True)
titles = db.execute(
    "select distinct event_id,title from events where venue='pmus' and title like 'Golden Globe Nominees:%'"
).fetchall()
url = "https://www.polymarketexchange.com/files/product-terms/TAC.pdf"
source = "https://goldenglobes.com/wp-content/uploads/2026/05/FINAL_84th-ANNUAL-GOLDEN-GLOBES-ELIGIBILITY-AND-CONSIDERATION-RULES-.pdf"
rules = dict(db.execute("select uri,content_sha256 from rulebooks"))
assert sha(out / "TAC.pdf") == rules[url]
records = []
evidence = {}
with httpx.Client(timeout=20) as http:
    for eid, title in sorted(titles):
        ev = (
            http.get("https://gateway.polymarket.us/v1/events", params={"slug": eid, "limit": 1})
            .raise_for_status()
            .json()["events"][0]
        )
        assert ev["slug"] == eid and ev["title"] == title
        ms = [m for m in ev["markets"] if m.get("active", True) and not m.get("closed")]
        if not ms:
            continue
        names = [m.get("title", "").strip().casefold() for m in ms]
        if not all(names) or len(set(names)) != len(names):
            continue
        if not all(
            "officially nominated" in m.get("description", "").lower()
            and "84th golden globe" in m["description"].lower()
            and m.get("contractTermsUrl") == url
            for m in ms
        ):
            continue
        records.append(
            dict(
                event=eid,
                maximum=8 if "Cinematic and Box Office Achievement" in title else 6,
                listings=[listing_fingerprint(m) for m in ms],
                rule_hashes={url: rules[url]},
                sources=[
                    dict(uri=source, file="globes.pdf", sha256=sha(out / "globes.pdf")),
                    dict(uri=url, file="TAC.pdf", sha256=rules[url]),
                ],
            )
        )
        evidence[eid] = [
            {k: m.get(k) for k in ["slug", "description", "contractTermsUrl", "title"]} for m in ms
        ]
(out / "settlement-bounds.json").write_text(json.dumps(records, indent=1))
(out / "bound-listings.json").write_text(json.dumps(evidence, indent=1))
print(
    "issued",
    len(records),
    "of",
    len(titles),
    "groups;",
    sum(len(r["listings"]) for r in records),
    "contracts",
)
