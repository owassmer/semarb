# SemArb Canonical Simplification & Execution Roadmap

This document records the complete set of open items across SemArb and marks every piece of gauge bloat for elimination before downstream wiring. It stands alongside [`AGENTS.md`](../AGENTS.md), [`NORTH_STAR_AND_REALITY.md`](NORTH_STAR_AND_REALITY.md), [`ONTOLOGY_SPEC.md`](ONTOLOGY_SPEC.md), [`SYSTEM_ONE.md`](SYSTEM_ONE.md), and [`mathematics.md`](mathematics.md).

**Measured baseline (2026-12-09 ~21:20 UTC):**
- **Realized strategy cash (Rust desk):** `$0.00` across `0` fills and `0` live orders.
- **Reconciled accounts:** `$183.128451` (2026-12-07 tie-out: PMUS `$155.4499`, Kalshi `$22.6911`, Coinbase `$4.987451`; retained PMUS & Kalshi histories independently tie out with `$0.000000` residual through the Rust fold), plus `$59.00` live IBKR (`U30490765`, attested on today's live tapes) and `$0.16029` Coinbase USD (attested on today's signed tape).
- **Codebase footprint:** `127,997` lines of Rust across 12 crates (`43,500`L in `exact`, `26,856`L in `codec`, `10,473`L in `proposer`, `7,945`L in `tape`, `7,547`L in `wire`, `7,348`L in `latent`, `6,128`L in `intake`, `4,825`L in `desk`, `4,423`L in `capture`, `4,415`L in `reading`, `1,612`L in `xtask`, `210`L in `judge`), `72.6 MB` of generated catalog JSON (`rows/compiled/{pure,full}.json`), `209` Python scripts in `.agents/tools/`, `127` files (`7.0 MB`) in `docs/local/`, and `16` git worktrees.
- **Formal proofs:** `7,725+` audited Lean 4 theorems (`0 sorryAx`, standard axioms only). Refinement proofs over `Exact.Funs` cover `exact::num` and `exact::amount` (`NumbersMag`, `NumbersQ`, `Numbers`); `lean/Exact/{Types,Funs}.lean` sits 59 commits behind `xray/realization` (`ac05222`), and `xtask gate` currently fails on `931cd31` (Aeneas `FunsExternal_Template.lean`) and `main` (`d2102ee`, Clippy).
- **Live recorder:** Pinned to stale `8b55842` on `/Volumes/SemArbTape/tape_20261209T204749Z-yke_r8ac` (`4.7 GiB` free on shared APFS container; ~2.5 GB/hr growth).

---

## Track 0 — Gauge Elimination & Architectural Simplification (First Step)

By the meta-law of canonical realization ($Z^* = \mathcal{W}/{\sim_{\mathcal{Q},\mathcal{T}}}$, [`CanonicalRealization.lean`](../lean/S1/CanonicalRealization.lean)), every distinction or mechanism that leaves all admissible funded decisions and cash outcomes unchanged is **gauge** and strictly costs latency, complexity, and failure surface (`raoBlackwellStrictGaugePenalty`, `shannonChainRuleGauge`).

Below is the exact file-by-file classification separating **real domain physics** (retained at full rigor) from **removable gauge bloat** (eliminated or collapsed before further wiring).

| # | Subsystem | Current Footprint on Disk | Real Physics to Keep (100% Intact) | Removable Bloat & Concrete Simplification | Estimated Cut |
|---|---|---|---|---|---|
| **B1** | **Cryptographic & Custody Ceremony** (`tape`, `wire`, `intake`, `exact::instruct`, `exact::view`) | ~`14,000`L across `tape/src/{record,segment,receipt,directory,gate,source,this_run}.rs` (`4,897`L), `wire/src/{ring,auth,gate}.rs` (`917`L), `intake/src/{sink,statement,door}.rs` (`1,408`L), `exact/src/instruct.rs` (`3,417`L), plus ~`2,500`L of `ActLog`/`TiedBy`/`Opening`/`Holding`/`Due`/`Earliest` inside `exact/src/view.rs` | (1) Venue API authentication (`wire/src/sign.rs`: Kalshi RSA-PSS/Ed25519, PMUS Ed25519, Coinbase ES256 JWT) + TLS (`rustls`). (2) SHA-256 content-addressing of archived governing texts (`rows/evidence`, `reading::archive`). (3) One atomic `F_FULLFSYNC` WAL append before live money-moving orders leave the wire, with a unique idempotent `client_order_id` (UUIDv7 / monotonic `(run_id, seq)`), key isolation from replay, and explicit `--word` worst-case loss bound. | (1) **Drop per-record SHA-256 hash-chaining** (`Cut::then` + dual logical/physical mark digests) across 67M+ market-data ticks; rely on zstd's built-in `xxHash64` frame checksums + sequence numbers (20× faster, zero blockchain-on-localhost overhead). (2) **Drop SPKI SHA-256 key-fingerprinting & synthetic redacted-header round-tripping** (`wire::ring`/`auth` → `codec::framing` → `Custody::Holding`); identify accounts directly by typed `(origin, account_id)`. (3) **Drop the 12-layer linear witness round-trip** (`Instruction` → `statement::bytes_of` → `SHA-256` identity → `Tie` → `Synced` → `Own` fold → `Verdict::Eligible` → `Right` → `dyn Gate` → `Entered`/`Reading<'e>` → `Attempt`/`Withhold`) for **all read-only traffic** and simplify money-moving dispatch to: `exact` admission check → WAL `F_FULLFSYNC` → direct deadline-checked send → outcome record. | **~11,500L cut** (~82%) + major latency & CPU reduction |
| **B2** | **Dynamic JSON-Schema Engine & Database Inside `#![no_std]` `exact`** (`exact/src/{view,fit,row,establish,evidence,description,table,tree,decimal,instant,ordered}.rs`) | `30,000+`L of `exact`'s `43,500`L total (`view.rs` alone is `12,306`L; `fit`+`row`+`establish`+`evidence`+`description`+`table` = `13,162`L), hand-contorted for Aeneas (`Opt<T>`, `both`/`either`, custom AVL `Map`, divide-by-halves recursion, manual `Clone`/`Eq`, zero `BTreeMap`/`HashMap`) despite having **zero** Lean refinement proofs | Pure `#![no_std]` mathematical & financial kernel (`exact`): `num` (`Mag`/`PosMag`/`Int`/`PosQ`/`Q`), `amount` (`Rounding`/`ScalarExpr`/`Expr`), `unit`, `payout` (`ProductWritten`/`worlds`), `fees` & `funding` (exact fee folds, multi-pool/portfolio-margin/partial-fill $O(n)$ admission, `--word` bound), `cash` conservation, and `certificate` (`[L, U]` primal–dual, `PiecewiseAffinePayoff`, Tier-2 credal KR verifier) — **~6,000–8,000L**, 100% Aeneas-clean and formally refined. | Move wire parsing, book/account state tables, pagination tracking, and event routing **out of `#![no_std]` Aeneas-constrained `exact`** into normal idiomatic `std` Rust (`BTreeMap`, `HashMap`, `Option`, typed structs). Eliminates the exact source of `FunsExternal_Template.lean` breakages, 1 GiB stack hacks, and 59 commits of extraction drift. | **~24,000L cut** + 100% fast Aeneas extraction |
| **B3** | **72.6 MB Generated JSON Catalog & Dynamic Schema Interpreter** (`rows/compiled/{pure,full}.json`, `rows/compile_schemas.py`, `codec/src/rows_description.rs`) | `72.6 MB` of compiled JSON in git (`1,594` rows, `97.6%` carrying `outputs: []`), `215 KB` (`~5,000`L) Python schema compiler, `4,883`L `rows_description.rs` runtime loader + `11,500`L `exact` runtime interpreter (while `ibkr_tws.rs` `3,181`L, `kalshi_ws_sbe_v1.rs` `727`L, `kalshi_ws_v2.rs` `619`L, `pmus_ws_retail.rs` `570`L are already hand-coded) | Archived venue OpenAPI, AsyncAPI, `.proto`, SBE, CSV, and RFC specs in `rows/evidence/sources/` as single source of truth; component-level mapping from each venue's ~10–15 domain types (`Market`, `Event`, `Series`, `Book`, `Trade`, `Order`, `Fill`, `Settlement`, `Balance`, `Position`) into SemArb's canonical domain structs; empirically verified wire departures. | Replace the 72.6 MB runtime JSON AST + dynamic schema interpreter with **build-time typed Rust schema codegen** from archived OpenAPI/AsyncAPI/`.proto` specs + thin explicit component-to-domain mappers. Eliminates 5-layer edit chains per field and cuts live WebSocket decoding CPU by >10×. | **72.6 MB JSON + ~15,000L** cut |
| **B4** | **Read-Only Round-Trip Loop Between `capture` and `desk record`** (`desk/src/carried.rs`, `intake/src/recording.rs`, `capture/src/acts.rs` read loop) | `2,395`L (`carried.rs` `1,248`L + `recording.rs` `1,147`L) + `198%` combined live CPU (`capture` `110.5%` + `desk record` `87.4%`) just to tail tape, fold 67M frames, send `Instruction::Informs` over Unix socket, tie/sync, and open public GET/WS feeds | Bounded-RAM stateless venue feed workers writing framed market/account records directly to compressed segments; separate acting-order boundary holding keys & enforcing `--word`. | Let `capture` directly manage its own stateless venue WebSocket subscriptions, REST pagers, and source pollers (zero `Instruction`/`Tie`/`Synced`/`Right`/fee-closure ceremony for read-only feeds). Retires `carried.rs` and `recording.rs`. | **~2,400L cut** + >5× live CPU/RAM drop |
| **B5** | **Heavy Release-Gate Ceremony Blocking Production Rollout** (`rust/xtask/src/main.rs`) | `1,612`L + 6 control workspaces; `xtask gate` builds `desk` twice from scratch (`verify_reproducible_release_desk`) and runs 55-min Charon/Aeneas extraction over 43.5kL of unproved Rust inside the live recorder supervisor (burning 14.1 GiB swap on an 8 GB Mac) | Fast deploy gate (`cargo test`, workspace `clippy -D warnings`, `aarch64-unknown-none` `#![no_std]` check on `exact`, crate-DAG check); Lean extraction + `lake build` + `Audit.lean` on the compact ~6–8kL `exact` kernel whenever `exact/` or `lean/` changes. | Remove double reproducible-build temp compilation from the production recorder rollout path; run Lean extraction/proof verification solely against the trimmed `#![no_std]` math kernel so extraction completes in seconds and passes cleanly. | **~1,000L cut** + rollout time drops from ~55m to <60s |
| **B6** | **Duplicate Verifiers & Synthetic Fixtures in `rust/proposer`** (`proposer/src/{semantic,bracket,execution,credal,growth}.rs`) | `10,473`L completely unwired from `desk`; embeds `verify_*` functions duplicating `exact::certificate` and hand-constructed test fixtures inside `semantic.rs` | All 9.2 mathematical pillar search/optimization engines (`simplex`, `bracket`, `replication`, `execution`, `credal`, `growth`, `qmath`). | Move every soundness verifier once into `#![no_std]` `exact::certificate`; strip duplicate `verify_*` checks and synthetic callers from `proposer`; wire `proposer` directly to live `View` + `reading::JointSettlement`. | **~1,500L dedup** + eliminates dual verifier drift |
| **B7** | **Worktree Sprawl, Throwaway Tools, Retired Tapes & Stale Local Docs** | `16` git worktrees (10 dirty, 1 conflicted), `209` Python scripts in `.agents/tools/` (`182` untracked one-offs like `byte_offsets.py`, `cut_lines.py`, `dir_sizes.py`), `127` files (`7.0 MB`) in `docs/local/`, `~40` superseded Dec 9 tapes (`15 GiB`) leaving `4.7 GiB` free | Single canonical checkout on `main`; ~5 maintained operational scripts (`recorder.py`, `toolchain.py`, `rust_spellings.py`, `tape_inspect.py`); active live tape + retained tie-out fixtures; canonical docs (`AGENTS.md`, `NORTH_STAR_AND_REALITY.md`, `ONTOLOGY_SPEC.md`, `SYSTEM_ONE.md`, `mathematics.md`, `ROADMAP.md`). | Converge all valuable commits/edits from active worktrees into `main`, delete the other 15 worktrees and idle `target/` dirs, purge ~195 throwaway scripts from `.agents/tools/`, purge superseded pre-`8b55842` tapes from `/Volumes/SemArbTape`, and remove superseded agent journals/v1–v3 plan churn in `docs/local/`. | **~15 GiB+ disk freed**, ~195 scripts & 15 worktrees gone |

**Net simplification impact:** Shrinks the Rust workspace from `~128,000`L (with `0` live trading code) down to a razor-sharp **~55,000–65,000L**, shrinks `#![no_std]` Lean-extracted `exact` from `43,500`L to **~6,000–8,000L** (100% extractable & provable), removes `72.6 MB` of compiled JSON bloat, cuts live capture CPU by >5×, and reclaims `>15 GiB` of disk immediately.

---

## Track A — Storage Recovery, Worktree Convergence, Bloat Purge & Green Release Gate

*Immediate structural foundation: reclaim disk before the live recorder hits `--floor`, land all real work from today's branches onto one `main`, execute Track 0's boundary cuts, and promote production off `8b55842`.*

- [ ] **A1. Immediate disk relief & clean recorder shutdown**
  - Prune superseded pre-`8b55842` Dec 9 tapes on `/Volumes/SemArbTape` and idle worktree `rust/target/` directories (reclaiming `>15 GiB`).
  - Fix graceful stop under load in `rust/capture` + `rust/wire/src/http1.rs`: derive floor from clean-stop bytes, interrupt in-flight streaming HTTP reads on stop, remove arbitrary 30s hard kill and polling sleeps, add bounded segment retention/rotation.
  - *Acceptance:* Live `capture` stops cleanly under full dual-socket Kalshi load in `<2s` with a sealed segment and exit code `0`.
- [ ] **A2. Converge all valuable work from active worktrees onto one clean `main` & retire the other 15 worktrees**
  - Harvest and merge in dependency order:
    1. `xray/realization` (`780f67b` + uncommitted `Custody::Forecast`, `settlement::History`, `payout_fix_named`),
    2. `semarb-whiskey` uncommitted Coinbase + IBKR cash/orders/fills/executions/commissions/`whatIfOrder`/403 error-schema work (reconciled to `$0.16029` Coinbase USD + `$59.00` IBKR), carrying any unique Coinbase null departures from `victor/coinbase-rest` (`0a9321e`),
    3. `kilo/reading-and-latent` (`7e5b207` Kalshi PDF `contract_terms`/`contract_filing` URL fetch + issuer-served version checks + uncommitted `source_text.rs` PDF text layer),
    4. `victor/recording` (`7ae6f65` retryable make-before-break handover),
    5. `kernel/book-law` (`704b960` + `semarb-codec` operator maintenance & subscription-ended book invalidation), `semarb-capture` (Kalshi IOC `CreateOrderV2` 201 final-state meaning), `semarb-kernel` Aeneas view fixes, and `semarb-latent` act-encoding updates.
  - Delete all 15 retired/merged worktrees (`semarb-whiskey`, `semarb-kilo`, `semarb-victor`, `semarb-scan`, `semarb-kernel`, `semarb-codec`, `semarb-capture`, `semarb-latent`, `semarb-lima`, `semarb-lean436`, `semarb-connection`, `semarb-proposer`, `semarb-reading`, `/tmp/semarb-victor-*`), purge ~195 throwaway scripts in `.agents/tools/`, and purge superseded draft plans/journals in `docs/local/`.
- [ ] **A3. Execute Track 0 architectural simplification (B1–B5)**
  - Separate `#![no_std]` `rust/exact` (pure math, payouts, fee folds, funding/margin, cash conservation, `certificate`) from idiomatic `std` Rust state/decoding (`rust/state` or `rust/intake` + build-time typed `rust/codec`).
  - Strip per-tick SHA-256 chain hashing, SPKI header-marker round-tripping, and read-only `Instruction`/`Tie`/`Synced`/`Right` ceremony; collapse live read-only feed management directly into stateless bounded-RAM workers inside `capture` (retiring `desk::carried` and `intake::recording`).
  - Keep `F_FULLFSYNC` WAL + unique idempotent `client_order_id` + `--word` authorization cap on the money-moving order path.
- [ ] **A4. Restore Aeneas extraction parity & pass fast deploy gate + Lean audit**
  - Re-extract `lean/Exact/{Types,Funs}.lean` cleanly from the trimmed `#![no_std]` `rust/exact` with zero `FunsExternal_Template.lean`.
  - Pass `xtask` deploy gate (`cargo test`, workspace `clippy -D warnings`, `aarch64-unknown-none`, crate DAG + controls) and Lean `lake build` + `Audit.lean` (`0 sorryAx`, standard axioms only).
  - Promote live production recorder cleanly off `8b55842` onto converged `main`.

---

## Track B — Multi-Venue Typed Codecs, Complete Custody & Reconciled 4-Venue Cash/Order Fold

*Built directly on Track A's simplified typed `codec` + stateless `capture`; brings every reachable venue, order lifecycle, external source, and capital rail into one reconciled bankroll.*

- [ ] **B1. Build-time typed schema codegen & complete component mappers across all connected venues**
  - Generate typed wire structs from archived OpenAPI/AsyncAPI/`.proto`/SBE/CSV specs (replacing the 72.6 MB `pure.json`/`full.json` runtime interpreter) with thin, verified component-to-domain mappers covering:
    - **Kalshi:** markets/events/series + inline & PDF rule links, dual-socket L2 `orderbook_delta` union + `Operator::Maintenance` + `ticker` + `trade` + `cfbenchmarks_value`, `market_lifecycle_v2`/`event_lifecycle`/`event_finalized` determinations & settlement values, full create/cancel/batch/fill/alias/order-group lifecycle, `$0.0001` per-order fee accumulator + per-series multiplier, and RFQ stream/REST.
    - **Polymarket US (PMUS):** markets/events/product terms, straight L2 books + trades + RFQ stream by slug, full order/cancel/partial-fill/no-echo reconciliation, per-price-level buy fee fold + sell cap + 70% API taker rebate tracking.
    - **IBKR (TWS `1053.01` protobuf):** `reqContractDetails`, `reqMktDepth` (with ForecastEx YES/NO mirror deduplication), `whatIfOrder` exact funding, `placeOrder`/`cancelOrder`/`execDetails`/`commissionReport`, and live coverage of **ForecastEx**, **CME Event Contracts**, and **OPRA/XSP atomic `BAG` verticals**.
    - **Coinbase (signed standard US retail Advanced Trade):** accounts, 901 products (spot + 100 CFTC-regulated `CDE` futures/perps), L2 WebSocket + user-channel JWT auth, orders/fills/commissions, and HTTP 403/general error decoding.
    - **Authoritative primary sources & rails:** BLS (`registrationkey` query auth), SEC EDGAR, NWS (`User-Agent`), ForecastEx S3 & CME anonymous passive FTP (`ftp` worker in `capture`), Cloudflare NTP, and USDC/Base transfer accounting.
- [ ] **B2. Zero-residual 4-venue retained & live account reconciliation through the single fold**
  - *Acceptance:* All four venues reconcile with `$0.000000` residual through the normal `desk` fold:
    - PMUS `$155.4499` (2,676 postings, 1,258 fills, 15 fills on 14 overlapping orders, rejected order `E44BZ6YG15P5`),
    - Kalshi `$22.6911` (595 postings, 208 fills, canceled 10.37/11 order `$5.392400` debit under both lost-ack and terminal-before-fills orderings),
    - Coinbase `$0.16029` (21 USD transactions + 2 commissions + 403 reply),
    - IBKR `$59.00` live (`whatIfOrder` funding verified read-only across ForecastEx, CME EC, XSP vertical).
- [ ] **B3. Host-wide venue rate-limit ledger & latency instrumentation**
  - Single host-wide per-account token bucket derived from venue statements (`GET /account/limits`, `endpoint_costs`, PMUS `25/s` & `400/s` quote limits, `Retry-After` on 429).
  - Measure end-to-end tick-to-rest and tick-to-cancel latency at every venue's matching engine.

---

## Track C — `exact::certificate`, Unified Whole-View Decision Engine & Live Funded Execution

*Closes the loop from live world view to verified after-fee orders and realized cash growth.*

- [ ] **C1. Implement `#![no_std]` `rust/exact/src/certificate.rs` & generalize `exact` funding/admission**
  - Exact `Q` primal–dual `[L, U]` bracket verifier (`Established` / `Refuted(ω*)` / `Rejected`),
  - Universal `PiecewiseAffinePayoff` global infimum verifier over $\mathbb{Q}_{\ge 0}$,
  - Tier-2 credal KR / GROW certificate verifier enforcing `law_never_shrinks_admitted` and worst-case solvency over $\Gamma$,
  - Multi-pool segregated collateral + clearing portfolio-margin (`mutually_exclusive`, `directional_ladder`, originating-event collateral return, atomic `BAG` debit/credit) + exact $O(n)$ partial-fill prefix admission + cancel-relief + anti-Martingale 4-account `TreasuryState` transfer check + `--word` cumulative worst-case loss bound.
  - Delete duplicate `verify_*` checkers from `rust/proposer`; migrate all positive/negative controls to `exact::certificate`.
- [ ] **C2. Wire `proposer` + `SoPlex` + live `View` + `reading` + `latent` into one deciding `desk`**
  - Add `proposer`, `reading` (with `encoder` enabled), and `judge` to `rust/desk/Cargo.toml`; retire the narrowed Kalshi-only `semarb-scan` draft.
  - Build the event-driven connected-component problem assembler across all venues, uniting venue-enforced structure, System One joint settlement relations, `latent` forecasts/fill laws, live deduplicated L2 books, exact fee folds, and pool balances.
  - Add **SoPlex** exact-rational LP backend to `proposer/src/simplex.rs` for large multi-venue LPs (verified independently by `exact::certificate`).
  - Rank all act kinds—liquidity takes, `$0`-fee passive/upstream-anchored quotes (Coinbase/CFB → Kalshi/PMUS straights; `PMUS Maker $0 -> Kalshi Taker` on verbatim-identical 15m crypto), RFQ answers, cross-venue ForecastEx/Kalshi/PMUS/Coinbase/XSP hedges, and funded VoI reads—under one compound bankroll log-growth objective (`proposer/src/growth.rs`).
  - Route `Refuted(ω*)` counterexamples back to `proposer` CEGIS and `latent` supervision.
- [ ] **C3. Shadow measurement, demo drill, and live autonomous trading launch**
  - Run live read-only shadow decision over the converged 4-venue tape to measure real after-fee executable capacity, partial-fill risk, and tick-to-act latency.
  - Pass loopback fault-injection + Kalshi demo multi-order/partial-fill/cancel/crash-recovery drill with zero reserve leakage and `$0.000000` cash residual.
  - **Live launch (requires Owen's explicit authorization in that turn):** Start persistent `--word` trading tape (continuing across restarts so cumulative worst-case exposure never resets) under Owen's `$50` worst-case loss bound across all 4 accounts, with automatic halt at the bound and real-time reconciled PnL + capital recovery time $\tau$ recorded to `docs/NORTH_STAR_AND_REALITY.md`.

---

## Track D — Native Zero-Decode System One (Credal E-Graph Rulebook Compiler)

*Realizes [`SYSTEM_ONE.md`](SYSTEM_ONE.md) and `s1-lab`'s Gap #1–#5 mathematics in native Rust (zero `s1-lab` runtime code/weights) so unseen rulebooks and amendments price themselves automatically.*

- [ ] **D1. Complete native Burn 7-label GLiNER2.5 extractor, PDF/document addressing & semantic hierarchy**
  - Enable `reading`'s `encoder` feature in `desk`; integrate PDF/HTML/JSON/text byte-span extraction (`source_text.rs`) with SHA-256 `IssuerEntry::Served` version binding.
  - Complete the 7 orthogonal positive-MECE entity labels (`metric_or_term`, `governed_item`, `numeric_literal`, `calendar_date`, `time_duration`, `index_period`, `party_or_condition`) and lossless upward-union $B=8$ semantic hierarchy for $O(\log_B |D|)$ corpus routing.
- [ ] **D2. Implement & train native Burn `ClauseBiaffineHypergraphHead`**
  - Implement the ~1.6M-param biaffine head over GLiNER2.5's 768-dim span representations in `rust/reading` predicting the 7 MECE clause roles (`standing_declaration`, `arithmetic_definition`, `numeric_threshold_rule`, `date_window_rule`, `indexed_universal_rule`, `qualitative_judgment_rule`, `background_context`) and 16 typed operator edges in sub-ms CPU inference.
  - Train natively on SemArb's own multi-venue rulebook clauses; verify cross-venue/cross-category role & edge accuracy on held-out rulebooks.
- [ ] **D3. Wire deterministic zero-decode `judge` prefill partitions & Provenance-Stratified Credal E-Graph**
  - Extend `rust/judge` (`groundhog-1`/`bison-1` via Baseten `/v1/systemone`, deterministic request-keyed build cache in `data/reading/`, zero text generation, off-tape derived state) to serve all compiler-emitted positive-MECE partitions: coordinate unification (`same_coordinate`, `unit_scaled_same`, `distinct_coordinates`), Catala override/composition, exhaustiveness, and symmetric order-pooled 7-way predicate relations.
  - Implement the **Credal E-Graph $\mathcal{H} = (V, E, \mathcal{K})$** in `rust/reading`: verbatim-span `CoordEClass` union-find, 5-stratum provenance non-interference, Catala `⊕_ev`/`⊕_norm` separation, DBSP $O(|\Delta D|)$ incremental amendment propagation, lossless local-disagreement collapse, and automatic lowering to `exact::payout::ProductWritten` + joint credal settlement relations.
- [ ] **D4. Full-sample settlement-history validation & empirical wall soundness**
  - *Acceptance:* Stratified random sample of unseen listings across Kalshi, PMUS, ForecastEx, CME, and Coinbase compiles end-to-end from declaration + fetched governing documents with zero hand-written product files; every compiled payout reproduces its product's recorded settlement history; System One wall soundness is measured empirically per wall kind on structure-certified and settled cross-venue pairs before Tier-2 credal trades weight it.

---

## Track E — Complete & Continuously Train the $Z^*$ Latent Space (`rust/latent`)

*Transforms `rust/latent` from an untrained single-head (`SEED = 0`) stub into the desk's continuously compounding canonical state.*

- [ ] **E1. Stabilize joint training & unfreeze state encoder (`step` weights)**
  - Fix the joint-training collapse observed in `centre/read` (`1612bc2`) using the variance-stabilized losses verified in ablation audits: strictly proper nonnegative Laplace/Gaussian CRPS + Brier, `log1p` positive velocity, signed + relative price innovations (`asinh(dv)` and `asinh(dv/|prev|)`), exact integer-accumulated learned-sharpness induced universe bank (zero churn drift), and end-to-end BPTT through `step`.
- [ ] **E2. Build the full $Z^*$ head suite sharing one Burn state**
  - **Action-conditioned dynamics / prediction head:** successor distributions across tick-to-settlement horizons, including upstream external-source repricing (Coinbase/CFB/BLS/NWS/SEC/PACER → venue books).
  - **Policy- and latency-conditioned fill-law head:** resting-quote fill probability, queue priority, and adverse-selection covariance $\operatorname{Cov}(\phi, Y)$ conditioned on the desk's own quoting policy and measured end-to-end latency.
  - **Cross-claim discovery head:** 2-hop learned attention over the induced universe bank proposing sparse multi-venue, multi-arity candidate scopes across 180k+ contracts.
  - **Recurrent reasoning + continuation-value / VoI head:** iterative hypothesis refinement halting when VoI $\le$ liquidity decay, valuing trades, quotes, inquiries, and model updates in one currency.
- [ ] **E3. Durable live prospective issuance, anytime-valid calibration & continuous online learning**
  - Record frozen forecasts durably (`Custody::Forecast`) strictly before the outcome's first usable custodian mark; compute exact prequential Brier/log-growth scores and reverse-KL e-process calibration radii inside `exact`.
  - Run continuous online updates from live settlements, fills, and `exact::certificate` refutations.
  - *Acceptance:* Strictly prospective live OOS Brier/log-score and after-fee log-growth beat same-cut market prices on unseen listings and sources with empirical coverage inside the kernel's KL ball.

---

## Track F — Formal Refinement Closure & Earned-Capital Infrastructure Scaling

*Parallel proof depth on the trimmed kernel + infrastructure funded strictly by realized cash.*

- [ ] **F1. Extend Lean 4 refinement proofs over the trimmed `Exact.Funs`**
  - Beyond `NumbersMag`/`NumbersQ`/`Numbers`, prove `Exact.Funs` refines `payout::worlds`, exact fee folds, `funding` / multi-pool / partial-fill admission, `cash` conservation, `certificate::check`, and `DeskFold` faithfulness (`0 sorryAx`, standard axioms only).
  - Formally bind the remaining 12 of 16 mathematical pillars in `lean/SemArb/` to `SemArb/World/` in the hypothesis register.
- [ ] **F2. Scale compute & low-latency hosting strictly from realized bankroll growth**
  - Once realized after-fee profits fund hosting and GPU compute: deploy the compiled Rust desk on low-latency US-East Linux (`<5 ms` to PMUS/Kalshi/IBKR/Coinbase, normalizing `CLOCK_BOOTTIME` to root time namespace) and run burst GPU co-training of full `bison-1`-initialized block-encoded $Z^*$ weights continuously over the entire market universe.
