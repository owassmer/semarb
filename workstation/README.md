# SemArb Quant Desk Workstation

Run `python3 -m workstation` from the repository root, or double-click `workstation/Launch.command` (masked balances) / `workstation/Launch-Balances.command` (private balances included in this local browser session). Stop with Ctrl-C. Zero CDN, zero npm install required to run.

```sh
# Auto-detect (local supervised desk if active, else live Ashburn probe-2 over read-only SSH)
python3 -m workstation --balances

# Explicit live Ashburn probe-2 stream (read-only, zero files written on probe-2)
python3 -m workstation --source probe-2 --balances

# Explicit local supervised desk observer
python3 -m workstation --source local --balances

# Offline inspection of a sanitized JSON snapshot
python3 -m workstation --snapshot path/to/semarb-desk-snapshot.json

# Export the standalone offline Scenario Lab
python3 -m workstation --export-lab docs/local/workstation/Lab.html
```

## Architecture & Epistemic Boundaries

- **Strictly read-only:** Zero order, transfer, or config-mutation channel. Never starts, stops, or modifies the supervisor, `capture`, or `decide`.
- **Zero proxy conflation:** Refusals are explicitly partitioned into **Economic Rejections**, **Missing Inputs / Pools / Terms**, and **Software / Runtime Blocks**. Pipeline lag (`ring.next` vs `catalog.receipt` vs `decision.cut`) is surfaced continuously so stalled consumers cannot hide behind a healthy global heartbeat.
- **Exact rational arithmetic:** Arbitrary-precision `BigInt` formatting on the client and exact `fractions.Fraction` summation on the server (only over verified, conserved, fundable USD pools) — never rounding nonzero edges to zero and never mixing unverified or multi-asset balances.
- **Privacy boundary:** Raw venue account identifiers are hashed to 8-character SHA-256 prefixes at collection time and never enter browser memory. Private balances (`funds`, `cash`, `usdFundable`) are omitted by default unless `--balances` is explicitly passed.
- **Zero-impact Ashburn telemetry (`probe.py`):** Runs one persistent `nice -n 19` read-only collector over SSH, performing seqlock-verified 88-byte `SEMRING2` header reads and byte-offset incremental log tailing (`desk-decisions.jsonl`, `desk-decisions.state.json`, `capture.err`, `order-audit.log`, `catalog.log`, `recorder.log`, `desk.err`, `checkpoint.err`, `systemctl show`). Zero disk writes, zero tape locks, zero `.zst` segment reads.

## Shortcuts & Navigation

- `1`–`6`: Switch primary workspaces (`Overview`, `Decisions`, `Capital`, `Intelligence`, `Universe`, `Systems`)
- `/` or `⌘K`: Spotlight command palette across workspaces, venues, pools, systemd units, blockers, and refusals (`↑` / `↓` + `Enter`)
- `b`: Toggle sidebar collapse (compact icon rail ↔ labeled rail)
- `i`: Toggle contextual right Forensic Inspector drawer
- `0`: Clear active venue cross-filter (`All Venues`)
- `[` / `]`: Time-travel backward/forward through cached session snapshots; `End` resumes live following
- `Esc`: Close inspector, modal, or inline filter; click any digest or order ID copy button for clipboard copy

## Checks

```sh
python3 -m unittest workstation.checks.test_probe workstation.checks.test_observer -v
node workstation/checks/browser_ashburn.cjs
.venv/bin/python -m ruff check workstation
```
