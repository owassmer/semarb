"""Independent post-capture pagination of exactly the venue's recorded time intervals."""

import json, sys, time
from pathlib import Path
from datetime import datetime, timezone
from semarb.live.auth import load_credentials, ExecutionMode
from semarb.universe.ingestor import UniversalMarketIngestor

out = Path(sys.argv[1])
snapshots = [json.loads(l) for l in (out / "captures.jsonl").read_text().splitlines()]
ing = UniversalMarketIngestor(creds=load_credentials(execution_mode=ExecutionMode.PAPER_ONLY))


def fmt(t):
    return datetime.fromtimestamp(t / 1000, timezone.utc).isoformat(timespec="milliseconds")


previous = out / "independent-feed.json"
results = json.loads(previous.read_text()) if previous.exists() else []
verified = {row["snapshot"] for row in results if not row["missing_on_recheck"]}
for snap in snapshots:
    if snap["id"] in verified:
        continue
    cov = snap["cov"]
    pars = dict(
        limit=100, startTime=fmt(cov["public_trade_start_ms"]), endTime=fmt(cov["public_trade_end_ms"])
    )
    ids = set()
    cursors = set()
    pages = 0
    while True:
        if pages:
            time.sleep(1)
        for delay in (1, 2, 4, 8, 16, 32):
            code, page = ing._pmus_api_get("/v1/rfqs/trades", pars)
            if code == 200:
                break
            time.sleep(delay)
        assert code == 200, code
        ids.update(r["tradeId"] for r in page["trades"])
        pages += 1
        token = page.get("cursor")
        if not token:
            break
        assert token not in cursors
        cursors.add(token)
        pars["cursor"] = token
    recorded = set(snap["trade_ids"])
    results.append(
        dict(
            snapshot=snap["id"],
            recorded=len(recorded),
            recheck=len(ids),
            common=len(ids & recorded),
            newly_visible=sorted(ids - recorded),
            missing_on_recheck=sorted(recorded - ids),
            pages=pages,
        )
    )
(out / "independent-feed.json").write_text(json.dumps(results, indent=1))
print(results)
