"""Resolve all native tape prints and the entire newly observed controller interval."""

import concurrent.futures
import json
import os
import sqlite3
import sys
import time
from pathlib import Path
from threading import local
from collect import UniversalMarketIngestor, ExecutionMode, load_credentials

out = Path(__file__).parent
conn = sqlite3.connect(out / "public.sqlite", timeout=60)
conn.execute("create table if not exists terms(symbol text primary key, legs text, verified integer)")
state = local()


def lookup(s):
    if not hasattr(state, "client"):
        state.client = UniversalMarketIngestor(
            creds=load_credentials(execution_mode=ExecutionMode.PAPER_ONLY)
        )
    for retry in range(8):
        code, body = state.client._pmus_api_get("/v1/combos", {"symbol": s})
        if code == 200:
            combos = body.get("combos", [])
            for c in combos:
                if c["id"] == s:
                    return (
                        s,
                        json.dumps([[l["symbol"], l["side"]] for l in c["legs"]]),
                        int(time.time() * 1000),
                    )
            return s, "[]", int(time.time() * 1000)
        if code not in (429, 500, 502, 503, 504):
            raise RuntimeError((s, code))
        time.sleep(min(60, 2 ** (retry + 1)))
    raise RuntimeError((s, code))


native = set()
known = set()
for path in sys.argv[1:]:
    db = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
    native.update(r[0] for r in db.execute("select distinct combo_symbol from rfq_trades"))
    known.update(r[0] for r in db.execute("select distinct combo_symbol from rfqs where legs_json!='[]'"))
from_public = {
    r[0]
    for r in conn.execute(
        "select distinct symbol from trades where ts>=? and ts<1796434853278",
        (int(os.getenv("RESOLVE_FROM", "1796434714160")),),
    )
}
known.update(r[0] for r in conn.execute("select distinct symbol from inquiries where legs!='[]'"))
known.update(r[0] for r in conn.execute("select symbol from terms"))
todo = sorted((native | from_public) - known)
print("lookups", len(todo), flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    for i, res in enumerate(pool.map(lookup, todo)):
        conn.execute("insert or replace into terms values (?,?,?)", res)
        if i % 20 == 0:
            conn.commit()
conn.commit()
print("complete", len(todo))
