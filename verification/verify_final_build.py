"""Verify the final code on the conserved live snapshot and fresh official API reads for precisely its trade window."""

from dataclasses import replace
from pathlib import Path
import gzip, json, pickle, time
from semarb.universe.ingestor import UniversalMarketIngestor
from semarb.live.auth import ExecutionMode, load_credentials
from semarb.live.universal_executor import aggregate_public_rfq_cover_demand, UniversalExecutionEngine
from semarb.latent.controller import UniversalBothSidesController

out = Path(__file__).parent / "final-live"
with gzip.open(out / "first-snapshot.gz", "rb") as f:
    s, raw = pickle.load(f)
with gzip.open(out / "decision-inputs.gz", "rb") as f:
    kw = pickle.load(f)
c = s.coverage
g = UniversalMarketIngestor(
    creds=load_credentials(execution_mode=ExecutionMode.PAPER_ONLY),
    public_trades_since_ms=c.public_trade_start_ms,
)
t = time.monotonic()
tr = g.fetch_pmus_rfq_trades(window_end_ms=c.public_trade_end_ms)
by_symbol = {
    r.combo_symbol: dict(
        symbol=r.combo_symbol, comboLegs=[dict(symbol=l.market_id, side=l.side) for l in r.legs]
    )
    for r in s.rfqs
}
# Reuse signed venue definitions observed in the original interval. Every new
# or previously unresolved exact symbol still goes through the official lookup.
for trade in s.rfq_trades:
    if trade.signed_legs:
        by_symbol[trade.combo_symbol] = dict(
            symbol=trade.combo_symbol, comboLegs=[dict(symbol=m, side=side) for m, side in trade.signed_legs]
        )
tr = g.attach_trade_terms(tr, list(by_symbol.values()))
s = replace(s, rfq_trades=tuple(tr))
books = {m.market_id: m.orderbook for m in s.all_markets if m.orderbook}
dem = aggregate_public_rfq_cover_demand(
    snapshot_rfqs=s.rfqs,
    snapshot_rfq_trades=s.rfq_trades,
    snapshot_books_by_id=books,
    tape_db_path=Path("data/tapes/universal_shadow_24h.sqlite"),
    snapshot_captured_at_ms=json.loads((out / "captures.jsonl").read_text().splitlines()[0])["at"],
    max_direct_hydrate=0,
)
kw.update(public_rfq_trade_cover_value_by_market=dem)
kw.pop("successor_residual_bounds_by_rfq", None)
ctrl = UniversalBothSidesController()
d = ctrl.run_cycle(s, **kw)
eng = UniversalExecutionEngine(
    execution_mode=ExecutionMode.PAPER_ONLY,
    starting_pmus_cash_usd=kw["pmus_budget_usd"],
    starting_kalshi_cash_usd=kw["kalshi_budget_usd"],
)
rr = eng.process_controller_cycle(
    d,
    rfq_constituents_by_id={r.rfq_id: tuple(l.market_id for l in r.legs) for r in s.rfqs},
    current_books_by_instrument=books,
    dry_run=True,
)
recorded = set(json.loads((out / "captures.jsonl").read_text().splitlines()[0])["trade_ids"])
live_ids = {r.trade_id for r in tr}
record = dict(
    snapshot=s.snapshot_id,
    mode="paper_only",
    wall_seconds=time.monotonic() - t,
    books=len(books),
    markets=len(s.all_markets),
    rfqs=len(s.rfqs),
    public_trades=len(tr),
    missing=len(recorded - live_ids),
    late=len(live_ids - recorded),
    public_window=g._trade_coverage,
    terms=sum(bool(x.signed_legs) for x in tr),
    unresolved_symbols=sorted({x.combo_symbol for x in tr if not x.signed_legs}),
    signed_demand_keys=len(dem),
    actions=d.action_counts,
    selected=d.sequence_allocation.selected_candidate_ids,
    receipts=[r.status for r in rr],
    account_cash={k.value: v for k, v in eng.free_bp_by_venue.items()},
)
(out / "final-build.json").write_text(json.dumps(record, indent=1))
print(record)

assert record["public_window"]["public_trade_window_complete"]
assert record["missing"] == 0 and record["terms"] == len(tr)
