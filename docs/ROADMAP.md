# SemArb Canonical Engineering Plan & Execution Status

*Role & Hierarchy: Frozen, implementation-agnostic acceptance outcomes live exclusively in locked [`docs/ACCEPTANCE.md`](ACCEPTANCE.md). This document carries the **mutable engineering plan, chosen mechanisms, active blockers, and measured execution status** designed to realize [`docs/ACCEPTANCE.md`](ACCEPTANCE.md) at full canonical generality and $\ge 100\times$ multi-scale compounding velocity. Any specific solver backend, model architecture, accelerator, transport primitive, or hosting topology named below is an active engineering vehicle — never a ceiling, closed enumeration, or permanent limitation — and must be replaced whenever a faster or more general mechanism improves canonical realization.*

It stands alongside [`ACCEPTANCE.md`](ACCEPTANCE.md), [`AGENTS.md`](../AGENTS.md), [`NORTH_STAR_AND_REALITY.md`](NORTH_STAR_AND_REALITY.md), [`ONTOLOGY_SPEC.md`](ONTOLOGY_SPEC.md), [`SYSTEM_ONE.md`](SYSTEM_ONE.md), and [`mathematics.md`](mathematics.md).

> **Mechanical Acceptance Lock:** Frozen acceptance criteria across the Universal Meta-Law, Foundation (`0/A`), and Tracks B–F (`B1`–`F2`) live in [`docs/ACCEPTANCE.md`](ACCEPTANCE.md) and are pinned byte-for-byte in [`docs/roadmap.lock.json`](roadmap.lock.json) (retargeted from legacy `ROADMAP.md` hashes upon Owen's lock commit), enforced automatically by [`xtask gate`](../rust/xtask/src/main.rs) and [`tests/test_roadmap_lock.py`](../tests/test_roadmap_lock.py). Assistants never edit [`docs/ACCEPTANCE.md`](ACCEPTANCE.md) or mark any item `[x]` here until its automated gates and fresh-context real-data subagent audit pass.

---

## Current integration with `779d81d`

The economic path now consumes the canonical View, compiles a sparse joint static allocation,
and verifies its numerical witnesses in the extracted exact kernel. Shared-liquidity admission
preserves native execution alternatives and authoritative capacity, including persistent holds.
The previous BUY NO, late-licensing and source-listing retirement defects have dedicated positive
and adverse controls. Mirror laws additionally require their actual named source bytes.

The conservation bridge now produces native occurrence inputs, retained source identities,
source-selected posting laws, exact request/cursor coverage and complete-inventory evidence.
It does not yet establish every live account from inception: missing posting causes, source
laws, inventory/history coverage and production-capital correspondence remain acquisition work.

Permanent economic records and cold replay use the same exclusive evidence prefix. Capture
records the declaration/source bundle, and production readers import no later checkout at
sequence zero. The full Lean build, complete module/axiom audit and strict release Clippy pass.
The actual runtime, extraction, private-tape and independent-review results are maintained in
[ECONOMIC_INTEGRATION.md](ECONOMIC_INTEGRATION.md), the
[verification receipt](../reports/economic_integration_verification.json), and
[NORTH_STAR_AND_REALITY.md](NORTH_STAR_AND_REALITY.md).

The next connected work is complete source-supported account admission, native semantic/credal
scope compilation and continuing-policy correspondence, followed by realistic all-act shadow
valuation and the full custody drills. Static certificate upper bounds remain explicitly scoped
to their supplied model; they do not establish the full-universe continuing-growth ceiling.
No acceptance item is checked by these component results.

## Historical measured state (`483ee0f`, 2026-12-10 01:38 UTC)

The following measurements describe that earlier commit and tape. They are retained as dated
evidence; the integration above and its verification receipt state the current contribution.

- **Realized strategy cash (Rust desk):** `$0.00` across `0` fills and `0` live orders (strictly read-only capture; live `--word` execution remains off until `B1`–`B3` and `C1`–`C3` satisfy locked [`ACCEPTANCE.md`](ACCEPTANCE.md) and Owen authorizes a live turn).
- **Reconciled accounts (retained tie-outs vs. live gap):** `$183.128451` tied out on 2026-12-07 retained fixtures (PMUS `$155.4499`, Kalshi `$22.6911`, Coinbase `$4.987451` [`$0.16029` USD + `$4.827161` USDC]; plus IBKR `$59.00` separately attested — `$242.13` combined; all four retained fixtures pass in [`rust/intake/tests/accounts.rs`](../rust/intake/tests/accounts.rs)). On live rolling tape `/Volumes/SemArbTape/tape_20261210T011341Z-qu69pfkc`, `B2` is **not yet met**: rolling `--retain-segments 32` pruned one-shot genesis pages after ~10 minutes, Kalshi/IBKR did not reconcile live, and the overlapping review caught a PMUS `BUY_SHORT`/`SELL_SHORT` `$1.00/ct` cash-flow bug, Kalshi balance-basis/pair-netting mismatches, and Coinbase commission/FCM/CDE defects. **Root fix (no shortcuts):** Permanently decouple the non-pruned account/custody/provenance ledger from rolling market-data segment retention so live reconciliation holds strictly **from account inception (`0` opening)** across restarts forever — never downgrading to rolling-anchor delta reconciliation.
- **Codebase footprint:** `51,941` lines of workspace Rust across 13 crates (`52,101`L including `160`L `xtask/controls`, down `−59.4%` from `127,997`L): `exact` `11,413`L (`−73.8%` from `43,500`L), `view` `2,273`L, `tape` `1,717`L (`−78.4%`), `wire` `2,655`L (`−64.8%`), `codec` `4,277`L (`−84.1%`), `intake` `907`L (`−85.2%`), `capture` `3,718`L, `desk` `2,950`L, `latent` `4,098`L (`−44.2%`), `proposer` `10,358`L, `reading` `5,658`L, `judge` `210`L, `xtask` `1,707`L (+ `160`L controls).
- **Formal proofs & gates:** `cargo clippy --workspace --all-targets --release --locked --offline -- -D warnings` (`0` warnings), `178/178` Rust tests, `14/14` Python tests, full `xtask gate` PASS (`aarch64-unknown-none`, `22` forbidden crate edges refused, Charon+Aeneas byte-identical extraction with `0` external templates and `51` currently approved external symbols — to be audited and minimized to irreducible primitives), and `lake build` + [`Audit.lean`](../lean/Audit.lean) PASS (`6,900` audited theorems + `3,825` audited `Exact.Funs` definitions; `0` custom axioms). **Epistemic boundary:** Lean refinement proofs currently cover `exact::num` and `exact::amount` only; `exact::{certificate,funding,fees,payout}` and state-fold refinement remain open in Track F1, and `.opaqueInfo` / filesystem completeness auditing remains to be closed.
- **Open Stage-0 → A → C review blockers (must be resolved at root):**
  - `exact::certificate`: flat-fee, downside-coupling, payout-cap, post-cancel, path-solvency, and VoI defects;
  - `capture::orders`: unverified wire body vs. `worst_debit`, cancel refusal, `PreSendRefused` reserve-wipe on duplicate ID, dropped HTTP ack bodies, deprecated Kalshi `/portfolio/orders`, invalid Coinbase `limit_limit_ioc`, and PMUS v1/v2 order mismatches;
  - `tape`: `TapeWriter::recover` leaving corrupt torn tails that brick `TapeReader`;
  - `desk::decide`: closed venue branching, overstated `1¢/ct` fee ceilings, `format_q_decimal_ceil` qty/limit corruption, dead/untrained `conditioning_covered: true` Tier-2 block, empty `Corpus::default()`, single-venue pool double-spend, page-1 keyholes, and hardcoded `3600s` / `0.8` constants;
  - Meta-Law violations: pipeline-ignorance resting states (`Wanted`, `owed`, `unread`, `Unestablished`, `Unshown`) and `LatentState::universe` leaking private account cash balances into predictive world heads.

---

## Track 0 — Gauge Elimination & Architectural Simplification (B1–B5, B7 DONE; B6 Open Until C1 Closes)

By the meta-law of canonical realization ($Z^* = \mathcal{W}/{\sim_{\mathcal{Q},\mathcal{T}}}$, [`CanonicalRealization.lean`](../lean/S1/CanonicalRealization.lean)), every distinction or mechanism that leaves all admissible funded decisions and cash outcomes unchanged is **gauge** and strictly costs latency, complexity, and failure surface (`raoBlackwellStrictGaugePenalty`, `shannonChainRuleGauge`).

| # | Subsystem | Prior Footprint | Real Physics Kept (100% Intact) | Simplification Shipped | Measured Result (`6750c65`) |
|---|---|---|---|---|---|
| **B1** | **Cryptographic & Custody Ceremony** (`tape`, `wire`, `intake`, `exact`) | ~`14,000`L across `tape`, `wire`, `intake`, `exact::instruct`, `exact::view` | (1) Venue authentication (`wire::sign`: Kalshi RSA-PSS/Ed25519, PMUS Ed25519, Coinbase ES256 JWT) + TLS. (2) SHA-256 content-addressing of archived governing texts (`reading`). (3) Atomic `F_FULLFSYNC` WAL (`tape::TapeWriter::append_durable`) + idempotent order IDs + `--word` worst-case loss cap (`capture::orders` + `exact::funding`). | Dropped per-record SHA-256 hash-chaining across ticks (replaced with zstd level-3 `xxHash64` checksums + raw streaming zstd tailing); dropped SPKI header-marker round-tripping; dropped 12-layer linear witness ceremony for read-only traffic. | **DONE** — `tape` `7,945→1,212`L (`−84.7%`), `wire` `7,547→1,857`L (`−75.4%`, zero workspace deps), `intake` `6,128→816`L (`−86.7%`). |
| **B2** | **Dynamic JSON-Schema Engine & Database Inside `#![no_std]` `exact`** | `30,000+`L of `exact`'s `43,500`L total | Pure `#![no_std]` mathematical, financial, and state-transition kernel (`exact`): `num`, `amount`, `unit`, `payout`, `fees`, `funding`, `cash`, `decimal`, `instant`, `key`, `label`, `subject`, `tree` — 100% Aeneas-clean and formally refined. | Moved wire parsing, book/account state tables, listing/term inheritance, and event routing out of `#![no_std]` `exact` into idiomatic `std` `rust/view` (`1,101`L initially; `2,273`L at `483ee0f`). | **DONE** — `exact` `43,500→9,216`L (`−78.8%` at `6750c65`; `11,413`L with `certificate` at `483ee0f`); Charon+Aeneas extraction passes in seconds with `0` external templates. |
| **B3** | **72.6 MB Generated JSON Catalog & Dynamic Schema Interpreter** (`rows/compiled/`, `codec`) | `72.6 MB` JSON in git + `215 KB` `compile_schemas.py` + `26,856`L `codec` | Archived venue OpenAPI, AsyncAPI, `.proto`, SBE, CSV, and RFC specs in `rows/evidence/sources/`; direct typed zero-`f64` Rust decoders in `rust/codec`. | Deleted `rows/compiled/{pure,full}.json`, `rows/compile_schemas.py`, `rows/meaning/`, and `rows/sources/`; replaced runtime schema interpreter with direct typed Rust decoders. | **DONE** — **`72.6 MB` JSON deleted**; `codec` `26,856→2,896`L (`−89.2%` at `6750c65`). |
| **B4** | **Read-Only Round-Trip Loop Between `capture` and `desk record`** | `2,395`L (`carried.rs` + `recording.rs`) + `101.7%–198%` combined CPU / `818–958 MiB` RSS | Bounded-RAM stateless venue feed workers writing compressed zstd segments directly; separate opt-in `--word` order boundary (`capture::orders`). | Retired `desk::carried`, `intake::recording`, and the `desk record` sidecar; `capture` directly runs stateless venue + NTP workers with shared `StopSignal` + rolling market-data retention. | **DONE** — `capture` `4,423→1,756`L (`−60.3%`), `desk` `4,825→647`L (`−86.6%`); live production CPU **`13.8%`**, RSS **`142 MiB`**, clean stop **`0.076s`**. |
| **B5** | **Heavy Release-Gate Ceremony Blocking Production Rollout** (`rust/xtask`) | Double full release rebuild of `desk` + 55-min Charon/Aeneas extraction over 43.5kL | `overflow-checks=true` / `codegen-units=1`, workspace Clippy `-D warnings`, `aarch64-unknown-none`, forbidden crate-graph edges, fresh Charon+Aeneas byte-identity check + extraction controls, `lake build` + `Audit.lean`. | Replaced duplicate temp reproducible-build recompilation with single shipping release `capture` & `desk` build (`4.5M` & `8.2M`) and extracted only the trimmed `exact` kernel. | **DONE** — `xtask gate --skip-lean` & Lean `Audit.lean` green in minutes. |
| **B6** | **Duplicate Verifiers & Synthetic Fixtures in `rust/proposer`** | `10,473`L unwired from `desk`; duplicate `verify_*` checks | Mathematical search/optimization engines (`simplex`, `bracket`, `replication`, `execution`, `credal`, `growth`, `qmath`). | Core verifiers partially delegated to `exact::certificate`, but `proposer` still duplicates `BookLevel`/`InstrumentBook`/`Tier1Bracket`/`conjugate_at`/`risk_of`, `simplex::verify_lp_solution`, `scan::propose` post-grid checks, and `propose_treasury_transfer` bypasses `check_treasury_transfer`. | **IN PROGRESS (closes with C1)** |
| **B7** | **Worktree Sprawl, Throwaway Tools, Retired Tapes & Stale Local Docs** | `16` worktrees, `209` `.agents/tools/` scripts, `127` `docs/local/` files, ~40 superseded tapes (`4.7 GiB` free) | Single canonical checkout on `main`; 7 maintained tools; active tape + retained tie-out fixtures; canonical docs + 14 referenced evidence files. | Harvested active worktrees (`fe65d37`..`1a257fb`), retired 15 other worktrees & 52 stale branches, pruned 49 superseded tapes + stale target/bin artifacts, purged 194 scripts & 106 stale local drafts. | **DONE** — **`23 GiB` free** (`+18.3 GiB`), `1` worktree, `7` tools, `14` referenced local evidence files. |

---

## Track A — Storage Recovery, Worktree Convergence, Bloat Purge & Green Release Gate (DONE; Ongoing Standing Invariants)

*Completed on `main` (`fe65d37`..`6750c65`) and superseded by Foundation (`0/A`) standing invariants in [`ACCEPTANCE.md`](ACCEPTANCE.md).*

- [x] **A1. Immediate disk relief & clean recorder shutdown (`fe65d37`, `6750c65`)** — Raised free disk from `4.7 GiB` to `23 GiB`; added `StopSignal`, RAII `HandleGuard`, stop-interruptible `rustls` shutdown, and clean stop in `0.076s`. *(Follow-on hardening tracked under B1/B2/C3: fix `TapeWriter::recover` torn-tail truncation, guarantee zero burst-drop/backpressure stalls, and decouple permanent account/provenance logs from rolling market-data retention.)*
- [x] **A2. Converge valuable work onto one clean `main` & retire 15 worktrees (`fe65d37`, `3e61cfe`, `1a257fb`)**
- [x] **A3. Execute Track 0 architectural simplification (`B1`–`B5`, `6750c65`)**
- [x] **A4. Restore Aeneas extraction parity, pass deploy gate + Lean audit, and promote live production (`6750c65` → `483ee0f`)** — *(Follow-on gate upgrade: retarget lock check to [`docs/ACCEPTANCE.md`](ACCEPTANCE.md), add `.opaqueInfo` + filesystem module audit to [`Audit.lean`](../lean/Audit.lean), and add automated live-vs-replay equivalence check to [`xtask gate`](../rust/xtask/src/main.rs).)*

---

## Track B — Full-World Acquisition, Inception Conservation & Deterministic Low-Latency Infrastructure

*Target outcomes locked in [`ACCEPTANCE.md`](ACCEPTANCE.md) §Track B (`B1`–`B3`).*

- [ ] **B1. Declarative open-universe ingestion, complete governing-artifact closure & unrestricted observable-world feeds**
  - **Codegen & declarative onboarding:** Generate zero-`f64` typed wire codecs from archived specs (OpenAPI, AsyncAPI, `.proto`, SBE, FIX, CSV, RFC) plus a declarative adapter/source manifest so new venues, observable feeds, primary authorities, asset classes, fee/financing schedules, and clearing rules onboard as data without core code changes.
  - **Eliminate all pipeline-ignorance states:** Replace resting `Wanted`/`owed`/`unread`/`Unestablished`/`Unshown` states with immediate event-driven acquisition queues triggered on declaration, reference, or publication, binding every artifact (including immutable timestamped snapshots of mutable URLs) by SHA-256 content digest and ordered revision lineage.
  - **Full-universe venue floors (non-exhaustive):**
    - **Kalshi:** Complete paginated + streaming universe (zero page-1 keyholes), every governing artifact/rulebook/notice/amendment/fee/incentive schedule, dual-socket full L2 `orderbook_delta` union + `Operator::Maintenance` + `ticker` + `trade` + `cfbenchmarks_value` + `market_lifecycle_v2`/`event_lifecycle`/`event_finalized` + RFQ + full current live order/amend/cancel/batch/order-group/fill/error protocol (migrating off deprecated `/portfolio/orders`).
    - **Polymarket US (PMUS):** Complete universe across all straight, combo, and newly listed products, full governing terms, WS rollover slug-diffing (fixing duplicate-subscription errors), full L2 + trades + RFQ + v1/v2 live order/cancel/partial-fill/no-echo lifecycle, exact per-level buy/sell fees, caps, taker rebates, and cash activity.
    - **IBKR (TWS protobuf & FIX/DMA upgrade path):** Full contract specs, full market depth with exact mirror/synthetic deduplication, authoritative `whatIfOrder` funding/margin, accounts/positions/executions/commissions/financing/exercises/assignments, single-leg + atomic `BAG` multi-leg lifecycles (ForecastEx, CME Event Contracts, OPRA/XSP verticals as immediate floors).
    - **Coinbase:** Full reachable spot + US CFTC `CDE` futures/perps universe, funding/margin/liquidation surface, full L2 + authenticated user stream, valid current live order types (fixing invalid `limit_limit_ioc`), quote-/base-sized commissions, transfers, cash transactions, HTTP 403/nullable decoding, zero spot/FCM double-counting.
    - **Unrestricted observable global price-discovery feeds & dynamic primary authorities:** Ingest globally observable non-executable price-discovery books/feeds (international prediction markets, global spot/perp/options venues, equities/FX/rates, on-chain state, regulatory/judicial dockets) alongside dynamically onboarded primary authorities (BLS, SEC EDGAR, NWS, ForecastEx, CME, CF Benchmarks, Cloudflare NTP/PTP, USDC/Base rails as immediate floors).
- [ ] **B2. Permanent-inception real-time cash, position & order reconciliation with fail-closed halt**
  - **Architecture fix:** Split durable storage into (a) an **unpruned, append-only permanent account, custody, and governing-provenance ledger** (surviving restarts and all market-data pruning forever) and (b) rolling high-volume market-data segments.
  - **Exact single-fold reconciliation:** Fix PMUS `BUY_SHORT`/`SELL_SHORT` cash-flow math, Kalshi balance-basis/pair-netting accounting, and Coinbase commission/FCM/CDE accounting; cover all posting types (fills, dynamic rebates/arrears incentives, settlements, exercises/assignments, corporate actions, funding/carry/interest, liquidations/ADL, FX/asset conversions, deposits/withdrawals/transfers, adjustments).
  - **Fail-closed real-time guard:** Continuously verify every balance and position from account inception (`0` opening) at full native precision across every account, subaccount, wallet, collateral pool, and asset class; automatically halt risk-increasing orders on any unexplained residual $> 0$.
- [ ] **B3. Value-optimal rate-limit governor, bounded clock truth & deterministic microsecond hot-path runtime**
  - **Value-optimal quota scheduler:** Host-wide, per-account, per-venue rate governor populated dynamically from venue-published and live-header quotas (`Retry-After`, dynamic tier limits, endpoint costs, burst/pacing rules), allocating scarce quota by marginal expected log-growth / VoI per quota unit so cancels, hedges, and stale takes strictly preempt background traffic with zero self-inflicted breaches.
  - **Clock-uncertainty propagation:** Multi-source PTP/NTP + monotonic hardware clock discipline producing continuously updated offset bounds ($\pm \delta_t$) fed into race-window and execution-policy math.
  - **Hot-path isolation & deterministic speed engineering:** Pre-allocated, zero-allocation hot-path structs and ring buffers; strict thread/core isolation eliminating head-of-line blocking from slow paths (corpus fetching, neural inference, global solves, archival/WAL compaction); persistent multiplexed push/streaming sessions with pre-warmed TLS/TCP/UDP connections; full p50/p99/p99.9/max burst-load latency telemetry targeting **ns–single-digit µs** micro-transitions and **single-digit to tens of µs** compiled hot-path tick-to-wire.

---

## Track C — Pure `#![no_std]` Exact Kernel, Unified Whole-Universe Decision Engine & Live Funded Execution

*Target outcomes locked in [`ACCEPTANCE.md`](ACCEPTANCE.md) §Track C (`C1`–`C3`).*

The proof interfaces for this track are indexed in
[`MATHEMATICAL_FOUNDATIONS.md`](MATHEMATICAL_FOUNDATIONS.md). They include exact continuation and
maintenance reserves, attained and unattained payoff bounds, rational certificates for nonlinear
joint log growth, and conditioning. Runtime refinement and real-data acceptance remain separate
obligations; the index maps each theorem family to that boundary.

- [ ] **C1. Complete `#![no_std]` `exact::certificate` & path-wise multi-pool/multi-currency solvency admission (closes Track 0 B6)**
  - Fix all open Stage-0→A→C audit defects in [`rust/exact/src/certificate.rs`](../rust/exact/src/certificate.rs) (exact flat/rounded/dynamic/gas/non-convex fees never evaded by wash fills, downside-to-payoff coupling, payout-cap checks, coupled post-cancel relief, zero-clamped funded VoI).
  - Generalize `exact::payout` beyond `PiecewiseAffinePayoff` on $\mathbb{Q}_{\ge 0}$ to arbitrary continuous, piecewise-affine, binary, scalar, option, future, perpetual, combination, barrier/path-dependent, and 3-valued/graded cash completions over each underlying's full domain ($\mathbb{Q}_{\ge 0}$ or all of $\mathbb{Q}$).
  - Implement **path-wise solvency admission** across intermediate mark-to-market, funding-rate, variation-margin, and liquidation states, plus **multi-numeraire / multi-collateral-haircut / FX-bound conservation** across arbitrary dynamically declared pools and accounts (eliminating fixed 4-account limits).
  - Generalize clearing portfolio-margin admission (`mutually_exclusive`, `directional_ladder`, originating-event collateral return, atomic multi-leg debit/credit combinations, and declarative new clearing rules) and exact partial-fill prefix worst-case exposure (zero $2^M$ enumeration, zero fixed leg cutoff, incremental fast paths where separable, microsecond p99.9 hot-path budget).
  - Delete all duplicate `verify_*` checkers and redundant types from `rust/proposer` and move 100% of capital-/solvency-bearing logic into `#![no_std]` `exact`; verify all positive and adversarial controls at ns–µs p99.9.
- [ ] **C2. Unified event-driven whole-universe decision engine (`desk` + `proposer` + `reading` + `latent`)**
  - Wire `proposer`, `reading`, `latent`, and `judge` into `rust/desk`; delete closed venue branching, page-1 keyholes, hardcoded `1¢/ct` fees, `format_q_decimal_ceil` corruption, dead Tier-2 stubs, and hardcoded `3600s` / `0.8` constants.
  - **Lossless coupled scope assembly:** Decompose exact structural dependencies ($\Gamma$) while representing statistical/credal couplings ($K$) losslessly via factorized / hierarchical / low-rank-plus-sparse or joint structure (zero lossy edge pruning, zero arbitrary component-size caps).
  - **Exact-rational & joint-portfolio optimization backends:** Integrate exact-rational LP/MILP/convex backends (e.g., SoPlex + exact barrier/interior-point/cutting-plane CEGIS certified independently by `exact::certificate`) maximizing **exact joint-portfolio coupled compound bankroll log-growth rate** over $(\Gamma, K)$, endogenous capital lockup/release schedules $\tau$, market impact, and continuation value — replacing separable linear approximations.
  - **Full 100× act-kind competition:** Unify liquidity takes, two-sided market making & cross-venue inventory skewing, upstream-anchored passive `$0`-fee / maker-rebate quotes & cancel races, **optimal mid-life position unwinding / early exit**, market-impact-aware slicing & hidden-liquidity probing, RFQ/auction responses, cross-venue/cross-asset hedges & exercises/conversions, shadow-price-driven treasury transfers & **idle-collateral yield routing**, and funded VoI reads/computations/model updates.
  - Feed every `exact::certificate` `Refuted(kind, witness, violation)` directly back into CEGIS refinement and `latent` supervision.
- [ ] **C3. Realistic full-universe shadow valuation, comprehensive fault-injection/sandbox drills & authorized live launch**
  - **Shadow valuation:** Run read-only over the full converged live universe with realistic queue-position, measured-latency, impact, and adverse-selection simulation; persist machine-readable per-venue / per-act-kind / per-asset-class breakdowns on tape alongside [`docs/NORTH_STAR_AND_REALITY.md`](NORTH_STAR_AND_REALITY.md).
  - **Custody, wire-conformance & fail-closed drills:** Fix `TapeWriter::recover` torn-tail truncation and all `capture::orders` body-recomputation / duplicate-ID / ack-parsing / wire-protocol bugs; pass deterministic loopback fault-injection drills (multi-order, partial-fill, cancel, reject, disconnect, clock-drift, reconciliation-mismatch, unverified-amendment, crash-recovery) and live venue sandbox/paper drills (Kalshi demo, IBKR paper, and every other connected venue's validation surface) with zero reserve leakage and `$0.000000` residual.
  - **Authorized live launch (requires Owen's explicit authorization in that turn):** Launch persistent `--word` trading tape with unpruned custody/account history, automatic fail-closed halt on any bound or safety breach, compiled hot-path microsecond tick-to-wire execution, live-vs-shadow slippage/race auditing, and real-time reconciled PnL + capital recovery time $\tau$ written to tape and [`docs/NORTH_STAR_AND_REALITY.md`](NORTH_STAR_AND_REALITY.md).

---

## Track D — Native Accelerated Zero-Decode System One (Canonical Governing-Text Compiler & Credal E-Graph)

*Realizes [`SYSTEM_ONE.md`](SYSTEM_ONE.md) and `s1-lab`'s Gap #1–#5 mathematics in native Rust (zero `s1-lab` runtime code/weights). Target outcomes locked in [`ACCEPTANCE.md`](ACCEPTANCE.md) §Track D (`D1`–`D4`).*

- [ ] **D1. Transitive bidirectional pull–push corpus closure, multimodal ingestion & microsecond hierarchical routing**
  - Ingest all governing and transitively referenced artifacts across arbitrary reference depth, languages, and media (structured data, text, PDF, tables, scanned/OCR/visual, HTML with immutable timestamped capture, audio/video) via immediate push/event-driven acquisition with zero polling staleness.
  - Build lossless hierarchical semantic routing (tuning branching factor and index layout empirically rather than hardcoding $B=8$) delivering microsecond-scale p99.9 traversal over multi-million-token corpora, paired with DBSP $O(|\Delta D|)$ incremental invalidation and strict arrival-order invariance.
- [ ] **D2. Accelerated native single-pass compositional clause compiler**
  - Replace CPU-bound prototype execution and fixed 7-label/7-role/16-edge ceilings with hardware-accelerated (Metal/CUDA/SIMD/quantized native Burn or compiled tensor runtime) zero-decode span/structure extraction and compositional operator compilation covering every contract form (binary, scalar, multi-outcome, combination, option/exercise, future, perpetual, coupon/carry, barrier/path-dependent, fallback, review/discretion, void, pro-rata, and unseen future forms) in **microseconds to sub-ms per clause at p99.9** with zero autoregressive decoding, zero batching stalls, and all legacy phrase tables deleted.
- [ ] **D3. Permutation-equivariant zero-decode partitions, Provenance-Stratified Credal E-Graph & exact-core lowering**
  - **Local native judgment engine (zero hot-path third-party API dependency):** Build and distill local hardware-accelerated zero-decode partition heads directly from the strongest ownable decision weights (treating remote endpoints like Baseten strictly as an optional offline teacher/bootstrap scaffold, never a live hot-path dependency).
  - **Exact architectural permutation invariance/equivariance:** Design single-pass set-equivariant partition scoring over arbitrary-arity disjoint exhaustive positive-MECE partitions (eliminating $k!$ order-pooling blowup while guaranteeing exact presentation-order independence).
  - **Credal E-Graph $\mathcal{H} = (V, E, \mathcal{K})$:** Verbatim-span `CoordEClass` union-find (zero invented symbols), 5-stratum upward-only provenance non-interference, Catala `⊕_ev`/`⊕_norm` separation, lossless local-disagreement collapse, intact non-convexified competing interpretations, 3-valued/graded cash completions, incremental amendment propagation, strict determinism, and automatic lowering into `exact::payout` + joint $(\Gamma, K)$.
- [ ] **D4. 100%-universe settlement validation, empirical wall soundness & tick-zero semantic repricing**
  - Compile **100% of active, scheduled, closed, and reachable settled contracts** end-to-end purely from declarations and fetched corpora (zero sampling of reachable contracts; zero hand-written product rules; missing external archives reported explicitly as external unavailability).
  - Verify **100% exact settlement reproduction** across every deterministically governed settled contract; audit every discrepancy explicitly as either a verified world-discretion/erroneous-settlement event (admitted in the review/discretion completion) or a blocking compiler defect.
  - Measure empirical failure rates per inferred wall kind against settled outcomes and venue-certified structure; keep inferred walls strictly inside calibrated $K$ (never silently promoted into $\Gamma$); drive live text-as-events repricing to **microseconds–sub-ms per incremental clause update (low single-digit ms p99.9 for novel multi-clause listings)** with zero hot-path head-of-line blocking.

---

## Track E — Complete, Causally Isolated & Continuously Compounding $Z^*$ Latent Space (`rust/latent`)

*Target outcomes locked in [`ACCEPTANCE.md`](ACCEPTANCE.md) §Track E (`E1`–`E3`).*

- [ ] **E1. Stabilize accelerated joint training, enforce causal isolation & add out-of-support novelty detection**
  - Move `rust/latent` off pure-CPU Flex stub constraints onto hardware-accelerated training/inference backends while preserving exact deterministic cut parity with `view::View`.
  - Fix the `LatentState::universe` cash-leak bug cleanly: enforce strict causal isolation excluding private account cash balances and authorization bounds from predictive world/payout heads while feeding observable desk orders/fills into action-conditioned impact/dynamics heads.
  - Stabilize end-to-end joint training of `step` and all heads (variance-stabilized strictly proper losses, exact accumulation with zero universe-bank churn drift, behavioral value-equivalence supervision) and add explicit out-of-support epistemic novelty detection that automatically widens credal radii $K$ under unseen regimes.
- [ ] **E2. Complete unified $Z^*$ capability suite sharing one representation**
  - **Tick-zero native reading & valuation head:** Zero-shot pricing of newly listed claims and unseen asset classes within microseconds to low single-digit milliseconds of listing receipt.
  - **Action-conditioned dynamics, self-impact & cross-domain prediction head:** Calibrated multi-horizon successor distributions capturing global observable-world repricing, hidden/replenishing liquidity, and endogenous self-impact at 10×–100×+ scale.
  - **Policy-, latency-, and counterparty-conditioned execution & fill-law head:** Resting-quote fill probability, queue priority, adversarial counterparty toxicity, and $\operatorname{Cov}(\phi, Y)$ conditioned explicitly on desk quoting/cancel policy and measured end-to-end latency.
  - **Lossless full-universe cross-claim discovery head:** Bidirectional discovery across arbitrary universe scale and arbitrary arity with microsecond-scale query latency and zero lossy truncation.
  - **Iterative reasoning, continuation-value & funded VoI head:** Recurrent superposition refinement with optimal halting valuing trades, quotes, early exits, transfers, source inquiries, computation, and model updates in one continuation-value currency.
- [ ] **E3. Strictly prospective durable issuance, anytime-valid calibration & statistically verified continuous compounding**
  - Persist frozen forecasts durably (`Custody::Forecast`) with explicit `model_training_cut <= issued_cut < determination_cut` strictly prior to close/settlement; compute exact prequential proper scores and anytime-valid empirical calibration radii inside `exact`.
  - Run continuous online updates over live settlements, fills, adverse-selection realizations, live-vs-shadow slippage discrepancies, and `exact::certificate` `Refuted(ω*)` counterexamples.
  - Verify live superiority with **anytime-valid statistical significance** on realized after-fee, slippage-, impact-, carry-, and adverse-selection-adjusted L2-executable log-growth across unseen listings, categories, sources, newly onboarded venues/asset classes, and expanding liquidity tiers.

---

## Track F — Complete Formal Refinement Closure & Earned-Capital Physical-Floor Scaling

*Target outcomes locked in [`ACCEPTANCE.md`](ACCEPTANCE.md) §Track F (`F1`–`F2`).*

- [ ] **F1. 100% Lean 4 refinement closure over all capital- & state-bearing code + wire-boundary bijection**
  - Audit and minimize the `51` external Aeneas symbols to irreducible mathematical/language primitives; ensure 100% of capital-, solvency-, margin-, payoff-, fee-, financing-, conservation-, and canonical state-folding logic resides inside `#![no_std]` `exact` and is proved to refine its Lean 4 specification (`0 sorryAx`, standard axioms only).
  - Add exact wire-codec round-trip / bijection and exact-numeric-preservation verification at every raw-byte-to-kernel boundary.
  - Formally bind **every** exported theorem and pillar in `lean/SemArb/` to `SemArb/World/` in the machine-checked hypothesis register, and extend [`Audit.lean`](../lean/Audit.lean) to audit `.thmInfo`, `.defnInfo`, `.opaqueInfo`, and complete filesystem module inclusion automatically.
- [ ] **F2. Earned-capital physical-floor proximity, kernel-bypass execution & unbounded multi-scale co-training**
  - Deploy compiled execution with **per-matching-engine physical proximity** across every connected venue (co-located/cross-connected regional execution nodes matched to each venue's actual matching-engine location — never bottlenecked by a single `<5 ms` regional box), kernel-bypass/zero-copy networking, hardware/NIC nanosecond timestamping, and automated unattended HA failover with zero custody loss.
  - Fund burst and continuous dedicated GPU/accelerator co-training of the strongest continuously upgraded ownable foundation lineages for $Z^*$ and System One strictly from realized reconciled after-fee profits whenever incremental realized log-growth exceeds cost — compounding one reconciled bankroll **repeatably $\ge 100\times$ as an operational floor inside an unbounded multi-scale trajectory**.
