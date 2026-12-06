# SemArb

SemArb prices contingent claims by what their governing text makes them pay, and trades the difference between that and what markets charge. The charter is [`AGENTS.md`](AGENTS.md). The mechanism in full, and both sides of where it stands on real venues, are in [`docs/NORTH_STAR_AND_REALITY.md`](docs/NORTH_STAR_AND_REALITY.md). The proved mathematics of the exact core is in [`docs/mathematics.md`](docs/mathematics.md) and [`lean/SemArb/`](lean/SemArb/). The domain model that binds the proofs to real venues, accounts, and sources is [`docs/ONTOLOGY_SPEC.md`](docs/ONTOLOGY_SPEC.md).

This file says how to install, verify, and run what is in the repository. The North Star's inventory says what each package holds and its measured state.

## Install and verify

Python 3.11 or newer.

```sh
python -m pip install -r requirements-dev.txt
python -m pip install -e .
semarb-prepare-encoder
python -m pytest -q
```

`semarb-prepare-encoder` installs the pinned BGE ONNX weights and tokenizer under `data/models/bge-small-en-v1.5` and verifies both SHA-256 digests. Set `SEMARB_SEMANTIC_MODEL_DIR` to use an existing copy.

The Lean project is pinned to Lean and Mathlib 4.12.0. From `lean/`, run `lake exe cache get` and `lake build`. `python lean/tools/export_tables.py /absolute/path/to/lean` regenerates the finite operator fixture at `tests/fixtures/lean_tables.json`, which [`tests/test_lean_sync.py`](tests/test_lean_sync.py) checks against the Python algebra.

## Packages

| Package | Holds |
|---|---|
| [`semarb/core`](semarb/core/) | Exact rational LP with certificates, semantic factor graphs and their pricing bounds, contextual separation, clash duality over finite books, the epistemic and normative algebra, execution guards. |
| [`semarb/compiler`](semarb/compiler/) | Typed rulebook IR, the grounded compiler and amendment workspace, equivalence and disagreement checks. |
| [`semarb/dynamic`](semarb/dynamic/), [`semarb/cross_asset`](semarb/cross_asset/) | Dated funding and filtration arbitrage, combinatorial market making, separate-(P, Q) risk transfer. |
| [`semarb/growth`](semarb/growth/) | Asynchronous execution, collateral, funded and endogenous growth, capacity and value of information, coverable policy, sequence financing, combinatorial dealership; the seam ([`seam.py`](semarb/growth/seam.py)) and System One publications ([`publications.py`](semarb/growth/publications.py)). |
| [`semarb/latent`](semarb/latent/) | The both-sides controller, discovery, the passage encoder, the bracket proposer, refinement selector and basis router. |
| [`semarb/universe`](semarb/universe/) | Catalog ingestion, rulebooks and external sources, the content-addressed source store, the snapshot tape, settlement bindings, the snapshot-to-seam compiler. |
| [`semarb/live`](semarb/live/) | The executor, the execution ledger, venue feeds and message decoders, the decision replay, the dashboard. |

## Replay recorded decisions

The executor prices a recorded tape in receipt order, with the buying power you give it, and writes each decision to a ledger.

```sh
python -m semarb.live.universal_executor \
  --replay-tape recorded.sqlite \
  --replay-pmus-cash 155.4499 --replay-kalshi-cash 22.6911 \
  --replay-ledger decisions.sqlite
```

Add `--s1-publications publications.json` to supply versioned joint cash judgments (a JSON file with a `joint_scopes` array). The replay admits each publication at its recorded availability time and only while the listing and source versions it read are the ones on the tape. A verified joint cash judgment supersedes the conditional payout inquiry for the claims it covers, and the ledger's `scope_supervision` table keeps the joint worlds, exact payoff rows, book receipts, and the primal and dual witnesses.

The executor runs in paper mode unless started with `--mode live` and its arming token. Live orders, transfers, and balance changes require Owen's explicit authorization.

## Measure

- `python .agents/skills/ledger/scripts/measure_ledger.py` prints both sides of the ledger from the executor state and a recorded tape.
- `python .agents/tools/import_reach.py` lists which modules the executor and the decision replay load.
- `benchmark_exact_lp.py`, [`benchmarks/`](benchmarks/), and `scripts/core_latencies.py` time the exact core, the learned proposer, the rulebook compiler, and the queue policy. Their recorded outputs are in [`reports/`](reports/), with the build and axiom audit in [`reports/validation.md`](reports/validation.md).
