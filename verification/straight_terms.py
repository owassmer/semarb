"""Classify RFQ-originated straight prints by their exact listed venue instrument."""

from pathlib import Path
import json, sqlite3, time
from semarb.universe.ingestor import UniversalMarketIngestor
from semarb.live.auth import load_credentials, ExecutionMode

out = Path(__file__).parent
db = sqlite3.connect(out / "original-acquisition/public.sqlite")
ing = UniversalMarketIngestor(creds=load_credentials(execution_mode=ExecutionMode.PAPER_ONLY))
found = []
for (symbol,) in db.execute("select symbol from terms where legs='[]'").fetchall():
    m = ing.fetch_pmus_market_by_slug(symbol)
    if m and m.get("slug") == symbol:
        found.append(dict(symbol=symbol, title=m.get("title"), terms=m.get("contractTermsUrl")))
        db.execute(
            "update terms set legs=?,verified=? where symbol=?",
            (json.dumps([[symbol, "SIDE_BUY"]]), int(time.time() * 1000), symbol),
        )
db.commit()
(out / "evidence/straight-instruments.json").write_text(json.dumps(found, indent=1))
print(len(found))
