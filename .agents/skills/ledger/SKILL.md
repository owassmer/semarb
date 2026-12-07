---
name: ledger
description: Measure both sides of the SemArb ledger on real data and keep docs/NORTH_STAR_AND_REALITY.md current. Use when updating the ledger, sizing an opportunity, stating a plan or status for SemArb, or when a new extent of the universe becomes measurable.
---

# SemArb ledger

Sections 3 and 6 of [`docs/NORTH_STAR_AND_REALITY.md`](../../../docs/NORTH_STAR_AND_REALITY.md) hold both sides of the bracket: what is attained, and the measured extent of what is available. This skill measures them.

## Measure

```bash
.venv/bin/python .agents/skills/ledger/scripts/measure_ledger.py
```

The script reads the executor state and the recorded tape read-only and prints both tables with their sources. Pass `--tape` for another tape and `--snapshot` for a specific capture.

The tapes under `data/tapes` are stored compressed without loss as `.sqlite.zst`, so a run needs `.venv/bin/python .agents/tools/zstd_pack.py unpack data/tapes/universal_shadow_24h.sqlite.zst` first (it writes the 2.3 GB SQLite file beside the `.zst` and keeps the `.zst`); remove the unpacked file after the run to return the space.

## What the figures mean

- **Customer combo flow** sums `price × qty_decimal` over `rfq_trades`. `qty_decimal` is the venue's `qtyDecimal` in contracts, and `price` is dollars per contract.
- **Open customer requests** come from `rfqs` at one capture: `cash_order_qty` is requested dollars and `order_qty_contracts` is requested contracts.
- **Resting size at the touch** sums best bid × bid size and best ask × ask size over `markets` at one capture. Touch sizes are in contracts and equal the first level of the native ladder.
- **Attained** figures come from `data/universal_executor_state.json`, the executor's own scoreboard.

## Extend the measured extent

The ledger names each extent that is still unmeasured. When one becomes measurable (depth behind the touch, traded volume and open interest, incentive pools, options and futures books, another venue, acceptance of the desk's own quotes), add its measurement to the script, confirm its units against a native record, and move its row from unmeasured to measured in both sections.

## Update the ledger

Replace each changed figure in place, with its capture time and source. Git holds the history.
