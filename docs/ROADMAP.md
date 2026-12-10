# SemArb Canonical Simplification & Execution Roadmap

This document records the complete set of open items across SemArb and marks every piece of gauge bloat for elimination before downstream wiring. It stands alongside [`AGENTS.md`](../AGENTS.md), [`NORTH_STAR_AND_REALITY.md`](NORTH_STAR_AND_REALITY.md), [`ONTOLOGY_SPEC.md`](ONTOLOGY_SPEC.md), [`SYSTEM_ONE.md`](SYSTEM_ONE.md), and [`mathematics.md`](mathematics.md).

**Measured state (2026-12-10 01:14 UTC, post Track 0 + Track A + seven canonical soundness mechanisms + Track C C1/C2/C3-shadow at `483ee0f`):**
- **Realized strategy cash (Rust desk):** `$0.00` across `0` fills and `0` live orders (strictly read-only capture; live `--word` execution awaits explicit authorization).
- **Reconciled accounts:** `$183.128451` (2026-12-07 tie-out: PMUS `$155.4499`, Kalshi `$22.6911`, Coinbase `$4.987451`; all four retained end-to-end `TapeWriter → TapeReader → Fold` tie-out tests pass with `$0.000000` residual), plus live 4-venue production capture on `/Volumes/SemArbTape/tape_20261210T011341Z-qu69pfkc` natively reconciling PMUS USD (`$155.4499`, `2,676` postings, `1/1` stream) and Coinbase USD (`$0.16029`, `23` postings, `2/2` streams) to **`$0.000000` live residual**, while honestly keeping cutoff-truncated Kalshi (`$22.6911`, `613` postings), point-in-time IBKR (`$59.00`, `U30490765`), and Coinbase non-USD wallets (`USDC $4.827161`, etc.) `UNESTABLISHED` with `conflicts=0`.
- **Codebase footprint:** `52,101` lines of Rust across 13 crates (down from `127,997`L — `−75,896`L / `−59.3%`): `exact` `11,413`L (incl. `1,703`L `#![no_std]` `certificate.rs`, still `−73.8%` from `43,500`L), `view` `2,273`L, `tape` `1,717`L (`−78.4%`), `wire` `2,655`L (`−64.8%`), `codec` `4,277`L (`−84.1%`), `intake` `907`L (`−85.2%`), `capture` `3,718`L, `desk` `2,950`L (incl. `1,568`L unified `decide.rs` + `529`L integration tests), `latent` `4,098`L (`−44.2%`), `proposer` `10,358`L (duplicate verifiers delegated to `exact::certificate`), `reading` `5,658`L, `judge` `210`L, `xtask` `1,867`L. Deleted `72.6 MB` of generated catalog JSON (`rows/compiled/{pure,full}.json`) and `compile_schemas.py`; retired 15 stale worktrees (`main` is the sole checkout); purged 194 throwaway `.agents/tools/` scripts (7 maintained remain) and 106 stale `docs/local/` drafts (14 referenced evidence files remain).
- **Formal proofs & gates:** `cargo clippy --workspace --all-targets --release --locked --offline -- -D warnings` (`0` warnings), `178/178` Rust tests (`0` failed, `0` ignored), `14/14` Python tests (including zero-regex `ruff` `TID251`), full `xtask gate` PASS (`aarch64-unknown-none`, `22` forbidden crate edges refused including `view` and `wire` controls, fresh release Charon+Aeneas extraction byte-identical to `lean/Exact/{Types,Funs}.lean`, `0` external templates, `51` approved external symbols — zero new external symbols added by `exact::certificate`), and `lake build` + `Audit.lean` PASS auditing both `.thmInfo` and `.defnInfo` (**`6,900` audited theorems** — `SemArb=4,795 [World=2,817, Realization=1,207]`, `S1=929`, `ExactThms=1,176` — plus **`3,825` audited `Exact.Funs` definitions**; `0` custom or non-standard axioms).
- **Live production recorder & shadow valuation:** Promoted onto `483ee0f` (`com.semarb.recording`, read-only, `--retain-segments 32`, zero `desk record` sidecar, no `--word`) writing live 4-venue + NTP frames to `/Volumes/SemArbTape/tape_20261210T011341Z-qu69pfkc` at **`73 MiB` RSS** (down from `101.7%–198%` CPU / `818–958 MiB` RSS), `0.0757s` verified clean stop under live load, **`decode_errors=0`** (verified live and across `1,511,344` records on prior `cc81c5d` tape), `284` orthogonal full L2 books (`200` whole-event Kalshi with 5-min snapshot refresh, `80` live PMUS via `WakeablePoll`, `4` Coinbase), `24,525+` top quotes, **`19 GiB` free** on `/` and `/Volumes/SemArbTape` (up from `4.7 GiB`), and live shadow `desk decide` proving `9` complete multi-leg Kalshi `mutually_exclusive` scopes (`2–34` legs) `DEAD U=0` via `exact::certificate` in **`649.0 ms`**.

---

## Track 0 — Gauge Elimination & Architectural Simplification (B1–B7 DONE)

By the meta-law of canonical realization ($Z^* = \mathcal{W}/{\sim_{\mathcal{Q},\mathcal{T}}}$, [`CanonicalRealization.lean`](../lean/S1/CanonicalRealization.lean)), every distinction or mechanism that leaves all admissible funded decisions and cash outcomes unchanged is **gauge** and strictly costs latency, complexity, and failure surface (`raoBlackwellStrictGaugePenalty`, `shannonChainRuleGauge`).

Below is the exact classification separating **real domain physics** (retained at full rigor) from **removable gauge bloat**, with measured results landed at `6750c65`.

| # | Subsystem | Prior Footprint | Real Physics Kept (100% Intact) | Simplification Shipped | Measured Result (`6750c65`) |
|---|---|---|---|---|---|
| **B1** | **Cryptographic & Custody Ceremony** (`tape`, `wire`, `intake`, `exact`) | ~`14,000`L across `tape`, `wire`, `intake`, `exact::instruct`, `exact::view` | (1) Venue API authentication (`wire::sign`: Kalshi RSA-PSS/Ed25519, PMUS Ed25519, Coinbase ES256 JWT) + `rustls` TLS. (2) SHA-256 content-addressing of archived governing texts (`reading`). (3) Atomic `F_FULLFSYNC` WAL (`tape::TapeWriter::append_durable`) + idempotent order IDs + `--word` worst-case loss cap (`capture::orders` + `exact::funding`). | Dropped per-record SHA-256 hash-chaining across ticks (replaced with zstd level-3 `xxHash64` checksums + raw streaming zstd tailing); dropped SPKI header-marker round-tripping; dropped 12-layer linear witness ceremony for read-only traffic. | **DONE** — `tape` `7,945→1,212`L (`−84.7%`), `wire` `7,547→1,857`L (`−75.4%`, zero workspace deps), `intake` `6,128→816`L (`−86.7%`). |
| **B2** | **Dynamic JSON-Schema Engine & Database Inside `#![no_std]` `exact`** | `30,000+`L of `exact`'s `43,500`L total | Pure `#![no_std]` mathematical & financial kernel (`exact`): `num`, `amount`, `unit`, `payout`, `fees`, `funding`, `cash`, `decimal`, `instant`, `key`, `label`, `subject`, `tree` — 100% Aeneas-clean and formally refined. | Moved wire parsing, book/account state tables, listing/term inheritance, and event routing out of `#![no_std]` `exact` into idiomatic `std` `rust/view` (`1,101`L, 17 orthogonal `Event` variants). | **DONE** — `exact` `43,500→9,216`L (`−78.8%`); Charon+Aeneas extraction passes in seconds with `0` external templates. |
| **B3** | **72.6 MB Generated JSON Catalog & Dynamic Schema Interpreter** (`rows/compiled/`, `codec`) | `72.6 MB` JSON in git + `215 KB` `compile_schemas.py` + `26,856`L `codec` | Archived venue OpenAPI, AsyncAPI, `.proto`, SBE, CSV, and RFC specs in `rows/evidence/sources/`; explicit typed Rust decoders for Kalshi, PMUS, Coinbase, IBKR TWS `v228`, and primary sources. | Deleted `rows/compiled/{pure,full}.json`, `rows/compile_schemas.py`, `rows/meaning/`, and `rows/sources/`; replaced runtime schema interpreter with direct typed Rust decoders in `rust/codec`. | **DONE** — **`72.6 MB` JSON deleted**; `codec` `26,856→2,896`L (`−89.2%`). |
| **B4** | **Read-Only Round-Trip Loop Between `capture` and `desk record`** | `2,395`L (`carried.rs` + `recording.rs`) + `101.7%–198%` combined CPU / `818–958 MiB` RSS | Bounded-RAM stateless venue feed workers writing compressed zstd segments directly; separate opt-in `--word` order boundary (`capture::orders`). | Retired `desk::carried`, `intake::recording`, and the `desk record` sidecar; `capture` directly runs stateless Kalshi, PMUS, IBKR, Coinbase, and NTP workers with shared `StopSignal` + `--retain-segments`. | **DONE** — `capture` `4,423→1,756`L (`−60.3%`), `desk` `4,825→647`L (`−86.6%`); live production CPU **`13.8%`**, RSS **`142 MiB`**, clean stop **`0.076s`**. |
| **B5** | **Heavy Release-Gate Ceremony Blocking Production Rollout** (`rust/xtask`) | Double full release rebuild of `desk` + 55-min Charon/Aeneas extraction over 43.5kL | `overflow-checks=true` / `codegen-units=1`, workspace Clippy `-D warnings`, `aarch64-unknown-none`, 17 forbidden crate-graph edges, fresh Charon+Aeneas byte-identity check + 3 extraction controls, `lake build` + `Audit.lean`. | Replaced duplicate temp reproducible-build recompilation with single shipping release `capture` & `desk` build (`4.5M` & `8.2M`) and extracted only the trimmed `9,216`L `exact` kernel. | **DONE** — `xtask gate --skip-lean` & Lean `Audit.lean` (`6,715` theorems, `0` non-standard axioms) both green in minutes. |
| **B6** | **Duplicate Verifiers & Synthetic Fixtures in `rust/proposer`** | `10,473`L unwired from `desk`; duplicate `verify_*` checks | All 9.2 mathematical pillar search/optimization engines (`simplex`, `bracket`, `replication`, `execution`, `credal`, `growth`, `qmath`). | Consolidated all verifiers once inside `#![no_std]` `exact::certificate` (`cc81c5d`), delegated every `proposer` verifier through exhaustive `verdict_to_result`, and wired `proposer` into `desk::decide`. | **DONE (`cc81c5d`; `15/15` proposer controls verify `exact::certificate`)** |
| **B7** | **Worktree Sprawl, Throwaway Tools, Retired Tapes & Stale Local Docs** | `16` worktrees, `209` `.agents/tools/` scripts, `127` `docs/local/` files, ~40 superseded tapes (`4.7 GiB` free) | Single canonical checkout on `main`; 7 maintained tools (`recorder.py`, `tape_segment_read.py`, etc.); active tape + retained tie-out fixtures; canonical docs + 14 referenced evidence files. | Harvested active worktrees (`fe65d37`..`1a257fb`), retired all 15 other worktrees & 52 stale branches, pruned 49 superseded tapes + stale target/bin artifacts, purged 194 scripts & 106 stale local drafts. | **DONE** — **`23 GiB` free** (`+18.3 GiB`), `1` worktree, `7` tools, `14` referenced local evidence files. |

**Measured net simplification (`6750c65`):** Shrunk the Rust workspace from `127,997`L down to **`40,899`L** (`−68.0%`, beating the 55–65kL target by 14k+ lines), shrunk `#![no_std]` Lean-extracted `exact` from `43,500`L to **`9,216`L** (`−78.8%`, `0` external templates), deleted `72.6 MB` of compiled JSON, cut live capture CPU by **7–14×** and RAM by **6.7×**, and reclaimed **`+18.3 GiB`** of disk (`4.7 → 23 GiB` free).

---

## Track A — Storage Recovery, Worktree Convergence, Bloat Purge & Green Release Gate (DONE)

*Completed in one clean sweep on `main` (`fe65d37`..`6750c65`) with live production promoted off `8b55842`.*

- [x] **A1. Immediate disk relief & clean recorder shutdown (`fe65d37`, `6750c65`)**
  - Pruned 49 superseded Dec 9 tapes, idle worktree `target/` dirs, stale `rust/target/debug`, and obsolete pre-simplification `data/bin/*` artifacts, raising free space from `4.7 GiB` to **`23 GiB`**.
  - Added shared `StopSignal`, RAII `HandleGuard`, stop-interruptible `rustls` TLS/HTTP/WS shutdown in `wire` + `capture`, and `--retain-segments 32` bounded rolling retention.
  - *Verified:* Live 4-venue acceptance probe stopped cleanly under 49,642 live frames in **`0.076s`** (76 ms) with exit code `0` and `capture: closed cleanly (stop_file)`.
- [x] **A2. Converge all valuable work from active worktrees onto one clean `main` & retire the other 15 worktrees (`fe65d37`, `3e61cfe`, `1a257fb`)**
  - Harvested `xray/realization`, `semarb-whiskey` (Coinbase + IBKR), `kilo/reading-and-latent` (Kalshi PDF terms + `source_text.rs`), `victor/recording`, `kernel/book-law`, and `semarb-lean436` onto `main`.
  - Retired all 15 other worktrees and 52 stale branches; purged 194 throwaway `.agents/tools/` scripts and 106 stale `docs/local/` drafts.
- [x] **A3. Execute Track 0 architectural simplification (B1–B5) (`6750c65`)**
  - Separated pure `#![no_std]` `rust/exact` (`9,216`L) from idiomatic `std` `rust/view` (`1,101`L) and typed `rust/codec` (`2,896`L); deleted `72.6 MB` compiled catalog JSON.
  - Stripped per-tick SHA-256 chain hashing (replaced with zstd `xxHash64` + raw streaming live tailing), SPKI header markers, and read-only custody ceremony; retired `desk::carried` and `intake::recording` in favor of stateless `capture` feed workers while keeping `F_FULLFSYNC` WAL + `--word` + `exact::funding` on the money-moving order path.
- [x] **A4. Restore Aeneas extraction parity, pass fast deploy gate + Lean audit, and promote live production (`6750c65`)**
  - Re-extracted `lean/Exact/{Types,Funs}.lean` cleanly from trimmed `rust/exact` with `0` external templates and `48` approved external symbols.
  - Passed `xtask gate --skip-lean`, `cargo clippy --workspace --all-targets --locked --offline -- -D warnings` (`0` warnings), `143/143` Rust tests, `13/13` Python tests, and `lake build` + `Audit.lean` (`6,715` audited theorems, `0` non-standard axioms).
  - Promoted `com.semarb.recording` off `8b55842` onto `6750c65` (strictly read-only, `--retain-segments 32`, zero `desk record` sidecar): live `/Volumes/SemArbTape/tape_20261209T224508Z-af3ww4b9` verified at **`13.8%` CPU / `142 MiB` RSS** with `344,237` frames across 4 segments in the first minute, live `desk reconcile` attesting PMUS `$155.4499`, Kalshi `$22.6911`, Coinbase `$0.16029` USD + `$4.827161` USDC, and IBKR `$59.00`.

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
- [x] **B2. Zero-residual 4-venue retained & live account reconciliation through the single fold (`782ae4b`)**
  - *Verified:* All four retained venue tie-outs ([`accounts.rs`](../rust/intake/tests/accounts.rs)) reconcile with `$0.000000` residual through the single `TapeWriter → TapeReader → Fold` pipeline, and live production reconciles PMUS (`$155.4499`, `2,676` postings, `1/1` stream) and Coinbase USD (`$0.16029`, `23` postings, `2/2` streams) live to `$0.000000` residual while keeping cutoff-truncated Kalshi (`$22.6911`, `613` postings) and point-in-time IBKR (`$59.00`) honestly `UNESTABLISHED` with `conflicts=0`.
- [ ] **B3. Host-wide venue rate-limit ledger & latency instrumentation**
  - Single host-wide per-account token bucket derived from venue statements (`GET /account/limits`, `endpoint_costs`, PMUS `25/s` & `400/s` quote limits, `Retry-After` on 429).
  - Measure end-to-end tick-to-rest and tick-to-cancel latency at every venue's matching engine.

---

## Track C — `exact::certificate`, Unified Whole-View Decision Engine & Live Funded Execution (C1, C2, C3a DONE; C3b Live `--word` Launch Awaits Authorization)

*Closes the loop from live world view to verified after-fee orders and realized cash growth.*

- [x] **C1. Implement `#![no_std]` `rust/exact/src/certificate.rs` & generalize `exact` funding/admission (`cc81c5d`)**
  - Pure `#![no_std]`, zero-dependency, Aeneas-extracted (`0` external templates, `0` new external symbols; `Audit.lean` `6,900` theorems + `3,825` `ExactDefs`, `0` custom axioms) `Verdict<T>::{Established, Refuted, Rejected}` with 34 positive MECE `RejectReason` variants.
  - Verifies Tier-1 `[L, U]` brackets (`check_tier1_bracket`), universal continuous `PiecewiseAffinePayoff` global infima (`check_piecewise_infimum`), Tier-2 credal KR / outward-Pinsker certificates with `law_never_shrinks_admitted` hard worst-case solvency over $\Gamma$ (`check_tier2_credal`), segregated multi-pool funding (`check_pool_funding`), clearing portfolio margins (`mutually_exclusive_margin`, `directional_ladder_margin`), exact $O(n)$ partial-fill proper-subset min (`proper_subset_partial_fill_min`), Phase-2 prefix release (`check_phase2_prefix_release`), disjoint RFQ/exit partition (`check_disjoint_rfq_exit`), anti-Martingale treasury transfer (`check_treasury_transfer`), and funded VoI (`check_voi_claim`).
  - Delegated all duplicate verifiers in `rust/proposer` onto `exact::certificate`; all `15/15` `proposer` control tests verify the `#![no_std]` kernel directly.
- [x] **C2. Wire `proposer` + live `View` + `reading` + `latent` into one deciding `desk` (`cc81c5d`)**
  - Built unified whole-view decision engine ([`rust/desk/src/decide.rs`](../rust/desk/src/decide.rs)) and `desk decide TAPE [--with-latent] [--max-scopes N]` CLI: assembles connected scopes across all venues (`CrossedBook`, `MutuallyExclusiveEvent` with all-NO admitted by default, `CompiledSharedValue` threshold ladders from `reading::rules::Compiled` + funded VoI on owed/unread sources, and semantic relations), converts live deduplicated L2 books via exact `exact::fees` schedules, verifies every candidate through `#![no_std]` `exact::certificate`, computes exact $n!$-optimal fragility order + `proper_subset_partial_fill_min` + segregated pool funding + optional 3-valued `Latent` Tier-2 credal transport, ranks moves by compound growth rate (`rank_candidates_by_growth_rate`), and builds `OrderSubmission`s with exact integer price formatting (`4/4` integration tests in [`rust/desk/tests/decide.rs`](../rust/desk/tests/decide.rs)).
  - *Note on LP backend:* `soplex` is not installed locally; `proposer::simplex` uses pure-Rust exact-rational Phase-I/II Bland simplex + `RA = 0` reduction + persistent `B^{-1}` reuse (`138 ms` on 34-leg live Kalshi scopes), independently verified by `exact::certificate`. Optional external SoPlex FFI can be added if/when multi-hundred-leg scopes require it.
- [x] **C3a. Shadow measurement & loopback fault-injection drill (`cc81c5d`, `483ee0f`)**
  - Verified live read-only shadow valuation on `/Volumes/SemArbTape/tape_20261210T011341Z-qu69pfkc` (`decode_errors=0`, `284` full L2 books across Kalshi/PMUS/Coinbase with whole-event 200-ticker Kalshi streaming + 5-min snapshot refresh): `desk decide` evaluated `278` active full books and proved all `9` complete live multi-leg Kalshi `mutually_exclusive` scopes (`2–34` legs) `DEAD U=0` via `exact::certificate` in `649.0 ms`.
  - Passed 6-scenario TLS + Ed25519 loopback order-boundary fault-injection drill ([`rust/capture/tests/run.rs`](../rust/capture/tests/run.rs), `0.68s`): HTTP 201 `Accepted` + `F_FULLFSYNC` WAL, HTTP 400 `VenueRejected` reserve release, slow TLS handshake pre-write deadline expiry (`PreSendRefused`, 0 wire bytes written), mid-flight disconnect (`WireUncertain`, reserve retained), partial fill + cancel preserving `--word` budget, and restart + full tape replay enforcing cumulative exposure (`$18/$20` committed, refusing `$3`).
- [ ] **C3b. Live autonomous trading launch (requires Owen's explicit authorization in that turn)**
  - Run Kalshi demo multi-order/partial-fill/cancel drill against live demo credentials if desired, then start persistent `--word` trading tape (continuing across restarts so cumulative worst-case exposure never resets) under whatever worst-case loss bound Owen authorizes in that turn across all connected accounts, with automatic halt at the bound and real-time reconciled PnL + capital recovery time $\tau$ recorded to `docs/NORTH_STAR_AND_REALITY.md`.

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
