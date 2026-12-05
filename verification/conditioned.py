"""Apply the native residual pricer to a pre-funded alternative and survey all signed RFQs."""

import collections, gzip, json, pickle, sqlite3, sys, os
from pathlib import Path
from fractions import Fraction as F
from semarb.growth.coverable_policy import InventoryLot, signed_parent_residual_bounds
from semarb.dynamic.dated_filtration import VenueKind
from semarb.latent.controller import UniversalBothSidesController
from semarb.live.auth import ExecutionMode
from semarb.live.universal_executor import UniversalExecutionEngine

sys.path.insert(0, str(Path(__file__).parent / "replay"))
from portfolio import decode, book_at, solve

out = Path(__file__).parent
trial = out / "final-live"
with gzip.open(trial / "first-snapshot.gz", "rb") as f:
    s, raw = pickle.load(f)
with gzip.open(trial / "decision-inputs.gz", "rb") as f:
    kw = pickle.load(f)
hist = sqlite3.connect(out / "original-acquisition/public.sqlite")
terms = {k: decode(v) for k, v in hist.execute("select symbol,legs from inquiries group by symbol")}
terms.update({k: decode(v) for k, v in hist.execute("select symbol,legs from terms")})
d = sqlite3.connect("data/tapes/universal_shadow_24h.sqlite")
terms.update(
    {
        k: decode(v)
        for k, v in d.execute(
            "select combo_symbol,legs_json from rfqs where legs_json!='[]' group by combo_symbol"
        )
    }
)
cap = sqlite3.connect("data/tapes/universe-audit-live.sqlite")
book_id, t = cap.execute(
    "select snapshot_id,captured_at_ms from snapshots order by captured_at_ms limit 1"
).fetchone()
prev = d.execute("select max(captured_at_ms) from snapshots where captured_at_ms<?", (t,)).fetchone()[0]
rows = [
    (tid, ts, px, q, terms[sym])
    for tid, ts, sym, px, q in hist.execute(
        "select id,ts,symbol,price,qty from trades where side='SIDE_BUY' and ts>=? and ts<? order by ts,id",
        (prev, t),
    )
    if terms.get(sym)
]
prices = book_at(cap, book_id)
marginals = {}
for m, bid, ask in cap.execute(
    "select market_id,bid,ask from markets where venue='pmus' and snapshot_id=?", (book_id,)
):
    marginals[m, True] = (bid or 0, 1 if ask is None else ask)
    marginals[m, False] = (0 if ask is None else 1 - ask, 1 if bid is None else 1 - bid)


def residual_credit(n, p):
    rest = [marginals.get(l, (0, 1))[1] for l in rows[n][-1] if l != p]
    return max(0, marginals.get(p, (0, 1))[0] - min(rest)) if rest else 0


residual_training = bool(os.getenv("RESIDUAL_TRAINING"))
_, units = solve(rows, prices, False, residual_credit=residual_credit if residual_training else None)
inv = []
cost = 0
for (m, side), q in units.items():
    mark = cap.execute(
        "select bid,ask from markets where snapshot_id=? and venue='pmus' and market_id=?", (book_id, m)
    ).fetchone()
    # Include the actual acquisition fee in the scenario cash account.
    price = F(str(mark[1] if side else mark[0]))
    lot = InventoryLot(VenueKind.PMUS, m, F(q if side else -q, 100), price, lot_id="pre:" + m + str(side))
    inv.append(lot)
    cost += prices[m, side][0] * q / 100
books = {m.market_id: m.orderbook for m in s.all_markets if m.venue == VenueKind.PMUS and m.orderbook}
coverage = collections.Counter()
crossed = collections.Counter()
positive = collections.Counter()
unique = {}
for r in s.rfqs:
    H = tuple((l.market_id, l.side) for l in r.legs)
    if not H or len(set(m for m, ss in H)) != len(H):
        continue
    coverage[len(H)] += 1
    if H not in unique:
        vals = []
        for m, side in H:
            book = books.get(m)
            if not book or not book.asks or not book.bids:
                continue
            lot = InventoryLot(VenueKind.PMUS, m, F(1 if side == "SIDE_BUY" else -1), F(1, 2), lot_id=m)
            bounds = signed_parent_residual_bounds([lot], H, 1.0, books, owned_inventory=[lot])
            if bounds:
                vals.append(bounds[0])
        unique[H] = max(vals, default=0)
    if unique[H] > 1e-9:
        positive[len(H)] += 1
kw.update(
    owned_inventory=tuple(inv),
    pmus_budget_usd=max(0, kw["pmus_budget_usd"] - cost),
    max_standalone_drawdown_usd=0.0,
)
kw.pop("successor_residual_bounds_by_rfq", None)
outcomes = {}
for risk in [0.0, 5.0]:
    kw["max_standalone_drawdown_usd"] = risk
    d = UniversalBothSidesController().run_cycle(s, **kw)
    plans = [p for p in d.covered_rfq_plans if p.policy]
    inc = [p for p in plans if p.policy.diagnostics.get("successor_incremental_pricing_active")]
    engine = UniversalExecutionEngine(
        execution_mode=ExecutionMode.PAPER_ONLY,
        starting_pmus_cash_usd=155.4499,
        starting_kalshi_cash_usd=22.69,
    )
    engine.owned_inventory = list(inv)
    engine.free_bp_by_venue[VenueKind.PMUS] = kw["pmus_budget_usd"]
    receipts = engine.process_controller_cycle(
        d,
        rfq_constituents_by_id={r.rfq_id: tuple(l.market_id for l in r.legs) for r in s.rfqs},
        current_books_by_instrument=books,
        dry_run=True,
    )
    rmeta = [
        dict(id=r.policy_id, status=r.status, accepted=r.accepted, paper=r.dry_run, reason=r.block_reason)
        for r in receipts
    ]
    selected_details = [
        dict(
            id=p.policy.policy_id,
            arity=len(p.constituent_signed_legs),
            qty=p.requested_qty_contracts,
            bid=p.maker_bid_price,
            ask=p.maker_ask_price,
        )
        for p in plans
        if p.policy.policy_id in d.sequence_allocation.selected_candidate_ids
    ]
    outcomes[str(risk)] = dict(
        receipts=rmeta,
        selected_details=selected_details,
        plans=len(plans),
        executable=sum(p.policy.executable_ready for p in plans),
        incremental=len(inc),
        incremental_arity=dict(collections.Counter(len(p.constituent_signed_legs) for p in inc)),
        selected=list(d.sequence_allocation.selected_candidate_ids),
        quotes={
            p.rfq_id: [p.maker_bid_price, p.maker_ask_price] for p in plans if p.maker_ask_price is not None
        },
    )
record = dict(
    snapshot=s.snapshot_id,
    prior_book=book_id,
    prior_prints=len(rows),
    parent_lots=len(inv),
    basis=cost,
    free_cash=kw["pmus_budget_usd"],
    all_rfq_arities=dict(coverage),
    positive_residual_arities=dict(positive),
    unique_claims=len(unique),
    outcomes=outcomes,
)
(trial / ("retention-funded-replay.json" if residual_training else "funded-replay.json")).write_text(
    json.dumps(record, separators=(",", ":"))
)
print(len(inv), cost, [(k, v["plans"], v["incremental"], len(v["selected"])) for k, v in outcomes.items()])
