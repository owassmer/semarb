# SemArb North Star, Cross-Layer Meta-Mathematics & Live-Reality Ledger

> **Living Anchor Document — Baseline audited at `HEAD = 320067f` (2026-12-05).**
> **Purpose:** Break the "Red Queen" cycle of shipping new theorems and synthetic unit tests while live execution reality stays stuck at `0` completed trades, silent data truncations persist, unwired modules accumulate, and posture erodes after compaction. Every future milestone must visibly move the **Live-Reality Ledger** in Sections 3–5, not merely add new lemmas or mocks.

---

## 1. Diagnosis of the Red Queen Loop (Why We Felt Stuck Despite Huge Output)

Over the last 48 hours we built **14 Lean 4 modules (`9,721` lines, `253` zero-`sorry` theorems)** and **`326` passing Python tests**, and scaled ingestion from truncated `800/400` slices to a `~190,000`-market catalog. Yet looking directly at disk and live exchange state exposes why it has felt like running flat-out in place:

1. **Synthetic Verification Echo-Chamber (`0 / 29` real-tape tests, `0 / 29` live API tests):**
   Every test in `tests/` runs on hand-crafted synthetic fixtures (`11/29` with mocks). Because nothing in CI ran the compiler/controller/executor over real recorded rows in `data/tapes/universal_shadow_24h.sqlite`, a single hardcoded whitelist entry (`"TAC.pdf"` in `_PMUS_MUTUALLY_EXCLUSIVE_TERMS_CODES`) misclassified **51 live multi-winner Oscar/Golden-Globe nominee events and cumulative `>= k` ladders** (`sum_bid = 4.22..10.50`) as `k = 1` mutually exclusive — generating **12 of 13 paper events (`224/259` paper lots, `$131.44` fake certified floor)** while `326 passed` stayed green.
2. **The Unwired Cathedral (`17 / 41` modules unreachable, `37` Pillar 2–6 engines never called):**
   We kept deriving and implementing deep mathematical machinery (Wave 1–2C exact contextual/compiler stack, Wave 2B L-PDHG proposer/router, Wave 3A–3B dated filtration / separate-$(P, Q)$ / combinatorial MM, Pillars 2–6 Dinkelbach / Semi-Markov / Marshall–Olkin / sequence-form / tranche-recycling / reverse-KL allocation) without either wiring it into `universal_executor.py` or retiring dead modules. The repository *looks* 10× more capable than the narrow thread that actually executes.
3. **Reactive Counterexample Patching Instead of Full-Chain Realization:**
   External reviews found genuine bugs → we proved 3–15 theorems and fixed the cited path → but left adjacent bypasses, default CLI flags (`--max-standalone-drawdown-usd 0.0`), narrow filters (`len(signed_legs) != 2`), or dead-end sinks (`ACQUIRE_EXTERNAL_SIGNAL`) unclosed.
4. **Silent Universe Truncation Behind "100% Coverage":**
   The catalog sync hits 100% of event listings (`~190k` markets), while downstream stages silently drop:
   - `10 / 10` RFQ paginations (`rfqs_paginated_complete = False`; Pass 10 dropped to `0` RFQs on a single `429`),
   - `97.9%` of PMUS CFTC PDFs (frozen at `100 / 4,815` events because `[:100]` re-scans the same first 100 URLs),
   - `64.7%` of public `/v1/rfqs/trades` prints (`647 / 1,000` unmatched legs),
   - `91.7%–96.7%` of PMUS markets lacking real L2 depth (`758–1,989` of `~23k–24k`), and `99.9%` of Kalshi markets lacking batch L2 (`53–152` of `166k`).
5. **Post-Compaction Posture Decay:**
   Without a repo-resident `AGENTS.md` and reality ledger, each compaction eroded aggressive first-principles posture back toward defensive hedging, legacy retention, and micro-patching.

---

## 2. The Unified Cross-Layer Meta-Mathematical Architecture (`s1-lab` ↔ `semarb` ↔ Reality)

Our 100× ambition is **not** a collection of disconnected crypto/sports scripts. It is **one canonical mathematical stack** running continuously from governing legal/primary-source reality to funded sequence execution across every executable market and asset class:

```mermaid
flowchart TD
    L0["Layer 0: Observer-Free Meta-Law (s1-lab)\nTerminal Behavioral Quotient Z* = W / ~_{Q,T}\nFunctorial Equivariance | Orthogonal Factorization | Positive MECE"]
    L1["Layer 1: Upstream Semantic Meaning (s1-lab, 248 Lean Theorems)\nSystem One Typed Judgments | Pull U Push^T Closure\nNon-Convex Credal (Gamma, K) | Stratified Provenance | Cumulative Workspace"]
    SEAM["Layer 2: Polymorphic Translation Seam (semarb/growth/s1_seam.py)\nPre-Collapse Cash Completions C: Omega => R^n\nUnconvexified (Gamma, K) + priceLaws | 3-Axis ATMS (obs, rule, hyp)"]
    L3["Layer 3: Orthogonal Arbitrage & Funded Growth Core (semarb, 253 Lean Theorems)\nP1: Clash/Contextual/Dated/Separate-(P,Q) | P2: Non-Atomic Fill FTAP & Fragility\nP3: Collateral Network | P4: Shared-BP Renewal & Log-Growth Dual\nP5: Endogenous Semi-Markov, Common Shocks & Ville KL | P6: Capacity C*, Combos, Reverse-KL, VoI\nP7: Coverable Liability & O(M log M) Sub-Baskets | P8: Post-Action Sequence Financing"]
    L4["Layer 4: Live Market & Primary-Source Reality (ALL Markets)\nAll Executable Venues & Asset Classes (Currently Integrated: PMUS, Kalshi;\nExpandable to Options/COBs, Futures/Perps, Credit/Rates & New Venues)\nAll Authoritative Primary Sources (CFTC/Exchange Rulebooks, SEC EDGAR, Agencies, OPRA, PM_INTL signal-only)"]

    L0 --> L1
    L1 -->|"Semantic State & Revision Morphisms"| SEAM
    SEAM -->|"Exact World-Payout Graph & Credal Laws"| L3
    L3 -->|"Pillar 6 Funded VoI_C(Z) <= I(S; Z)\nPrice-Driven Break-Even Disagreement d"| L1
    L3 -->|"Single-Policy Funded Decisions\nPrefix-Feasible Execution"| L4
    L4 -->|"Exchange-Confirmed Fills, Real L2 Depth,\nSettled Cash & Action-Conditional E-Process"| L3
```

### Exact Mathematical Continuity Across Every Layer

| Layer | Formal Grounding | Non-Negotiable Structural Principle | What Breaks When Violated (Observed in Production) |
|---|---|---|---|
| **Layer 0 — Meta-Law** | `s1-lab`: [CanonicalRealization.lean](file:///Users/owenwassmer/dev/s1-lab/formal/lean/S1/CanonicalRealization.lean), [EffectMECE.lean](file:///Users/owenwassmer/dev/s1-lab/formal/lean/S1/EffectMECE.lean), [WorldConservativity.lean](file:///Users/owenwassmer/dev/s1-lab/formal/lean/S1/WorldConservativity.lean) | Strip only redundant gauge ($H(Z' \mid Z^*)$), preserve functorial equivariance under world updates, keep independent axes orthogonal, specify positively in MECE form, **never infer closure from missing evidence**. | Warm ATMS cache omitting world/payoff/book hashes; lot splitting `12A → 6A+6A` changing feasible quotes; inferring tie-free from absence of 5 keywords; hardcoding `TAC.pdf` as `k = 1`. |
| **Layer 1 — Upstream Meaning (`s1-lab`)** | `s1-lab`: `248` Lean theorems ([GAP1_CANONICAL_JUDGMENT.md](file:///Users/owenwassmer/dev/s1-lab/formal/lean/GAP1_CANONICAL_JUDGMENT.md)) across Gaps #1–#4 & Cumulative Workspace | **Zero slow-reader `UNEXAMINED` states.** Fast System One judgments preserve pre-collapse graded payouts (`pricingDistinguishesSameTag`), non-convex `(Γ, K)` (`singleProgramCollapseUnsound`), `losslessDisagreementCollapse`, bidirectional `Pull ∪ Pushᵀ` closure, 5-stratum non-interference, and read-trace certificates (including empty governance reads). | Premature `{0, 1}` collapse losing dispute/void payouts; regex PDF scraping collapsing parameterized `{participant}/{result}` award templates; treating `s1-lab` pipeline bugs as theoretical limits. |
| **Layer 2 — Translation Seam** | [s1_seam.py](file:///Users/owenwassmer/dev/semarb/semarb/growth/s1_seam.py) ↔ `s1-lab/S1/{Settlement,CredalPrices,WorkspaceDynamics}.lean` | Polymorphic `(Ω, C, (Γ, K), Δ)` + 3-axis ATMS `ProvenanceTag(obs_deps, rule_deps, hyp_deps)` + exact 1D KL cutting planes + **Funded `VoI_C(Z)` feedback** (`0 <= VoI_C(Z) = E[D_Γ(p_Z, p)] <= I(S; Z)`). | Currently one-way and disconnected: `ACQUIRE_EXTERNAL_SIGNAL` emits `116` ranked VoI items into a void with zero consumer; `external_signals` & `opra_surfaces` never bridge back into executable trading. |
| **Layer 3 — Orthogonal Arbitrage & Sequence Engine (`semarb`)** | [lean/SemArb/](file:///Users/owenwassmer/dev/semarb/lean/SemArb/) (`14` modules, `9,721` lines, `253` theorems, `0` code-level `sorry`); [docs/mathematics.md](file:///Users/owenwassmer/dev/semarb/docs/mathematics.md) | **Single-Policy Reconstruction** (`FundedPolicy`), **Post-Action Successor-Portfolio Certification** ($R(w) - qH(w) \ge U_{\text{unres}}$ over $[0,1]^V \cap \Omega_E$ via McCormick+AM-GM), **Prefix Cash Feasibility** (Phase 1 confirmed release funds Phase 2), **Endogenous Capital Rate $\rho^*$** & coupled cross-candidate allocation, **Exact $O(n)$ Partial-Fill & Fragility Ordering**, **Anytime-Valid Ville / Action-Conditional E-Process Learning**. | Only Pillars 7–8 (partially) and a fraction of Pillar 1/6 run in live Stage 1–3; `17/41` modules and `37` Pillar 2–6 engines sit unwired; `len(signed_legs) != 2` drops `80%` of RFQs; `p_est` heuristic still sits in `universal_executor.py:L2130-L2132`. |
| **Layer 4 — Live Market Reality (All Markets)** | Currently integrated US accounts (`2026-12-03..05`, flat: PMUS `$155.4499` + Kalshi `$22.6900` = `$178.1399`); architecture spans **all markets**, not just today's venues or taxonomy labels | Gross standalone PMUS collateral baseline (`collateral_return_enabled=False` until flipped live); shared per-instrument resting BP live across all PMUS instruments; arbitrary cross-market native combos (`POST /v1/combos`); exact fees (`0.0695` upfront / `0.02085` net post-70%-rebate, `0` straight maker, `0.03` combo maker); hard CFTC **Rule 5.3(n)(ii)–(viii)** barrier; `PM_INTL_SIGNAL` hard-locked `executable=False`. | Zero live Stage 3 fills; PMUS `/v1/rfqs/quotes` stub-bid collar and `30s`/`1s` confirm timing completely unverified against the live matching engine; live public combo prints are `99.5%` sports today (other markets currently require proactive creation/quoting, cross-venue/cross-asset replication, or additional broker rails such as US options/futures). |

---

## 3. Live-Reality Gap Ledger (Audited Directly on Disk @ `320067f`)

### A. Active P0 Live Blowups (Must Close Before ANY Live Capital)

1. **`TAC.pdf` Multi-Winner & Cumulative Ladder `k = 1` Catastrophe (`51` live events, `12/13` paper inventory events):**
   - [ingestor.py:L178-L191](file:///Users/owenwassmer/dev/semarb/semarb/universe/ingestor.py#L178-L191) hardcodes `"TAC.pdf"` inside `_PMUS_MUTUALLY_EXCLUSIVE_TERMS_CODES`.
   - `TAC.pdf` covers 5-to-10-winner Oscar/Golden-Globe **Nominees** (`oscars-nom-2027-01-31-bestpic` `sum_bid = 10.50`, `oscars-nom-bstdir` `6.25`, `oscars-nom-bstact` `5.18`, `globes-nom-picdra` `5.01`) AND **cumulative `>= k` nomination counts** (`oscars-nomcount-odysse-2027-01-21`: `gte2`, `gte4`, `gte6`).
   - [seam_compiler.py:L401](file:///Users/owenwassmer/dev/semarb/semarb/universe/seam_compiler.py#L401) + [controller.py:L977-L1022](file:///Users/owenwassmer/dev/semarb/semarb/latent/controller.py#L977-L1022) compile every `ev.mutually_exclusive` event straight into a `k = 1` `me_cluster` with **zero cardinality/tie guard**, AND even `_evaluate_variable_qty_subbaskets` (`controller.py:L313-L325`) checks `k + 1 = 2`, which `sum_bid = 5.18 > 2` trivially passes.
   - **Verified consequence:** `$131.44` reported paper `open_locked_floor_pnl_usd` and `sub_hits = 44..47` in recent CLI runs were almost entirely catastrophic fake arbs.
2. **Silent `10 / 10` Incomplete RFQ Paginations (Pass 10 Collapsed to `0` RFQs):**
   - [ingestor.py:L1064-L1077](file:///Users/owenwassmer/dev/semarb/semarb/universe/ingestor.py#L1064-L1077) retries HTTP `429` only once (`0.9s`), then breaks with `had_error = True`. All 10 full-coverage passes (`S1..S10`) logged `rfqs_paginated_complete = False`; Pass 10 returned `rfqs = 0, promoted = 0`.
3. **Frozen `100 / 4,815` (`2.1%`) PMUS Legal PDF Cache:**
   - [ingestor.py:L873](file:///Users/owenwassmer/dev/semarb/semarb/universe/ingestor.py#L873) iterates `seen_urls_ordered[:max_pdfs_per_pass]` every pass without prioritizing uncached URLs — permanently stalling DB coverage at `100` PDFs across 63 snapshots.

### B. Math-to-Code Narrowing & The Unwired Cathedral

- **`17 of 41` non-`__init__` modules in `semarb/` are unreachable from Stage 1–3** (`universal_executor.py` import closure):
  - `semarb.compiler.{ir, compile, disagreement, corpus, parser}`
  - `semarb.core.{contextual_sep, execution_guards}`
  - `semarb.cross_asset.separate_pq` (and `semarb.dynamic.dated_filtration` is imported **only** for `VenueKind`)
  - `semarb.dynamic.combinatorial_mm`
  - `semarb.latent.{proposer, refiner, router, datasets}`
  - `semarb.growth.shadow_benchmark`, `semarb.universe.shadow_runner`, `semarb.live.{tape, webapp}`
- **`97 of 152` exports in [semarb/growth/__init__.py](file:///Users/owenwassmer/dev/semarb/semarb/growth/__init__.py) are not directly referenced in Stage 1–3; `37` Pillar 2–6 engines/functions are completely dead code** (never called directly or transitively), including `solve_dinkelbach_optimal_quote_set`, `solve_semi_markov_log_growth`, `davis_norman_transfer_wedge`, `marshall_olkin_renewal_rate`, `evaluate_simultaneous_sweep_offset_maker`, `solve_sequence_form_robust_policy`, `solve_finite_capacity_fixed_point`, `simulate_whole_contract_round_robin`, `optimize_reverse_kl_allocation`, `evaluate_combo_partition_replication`, `adaptive_recourse_value`, `CanonicalTreasuryLedger`, and `UniversalModelMixture`.
- **Active code narrowings shrinking our proved math:**
  - [universal_executor.py:L3557](file:///Users/owenwassmer/dev/semarb/semarb/live/universal_executor.py#L3557): `estimate_successor_residual_bounds` hard-drops **`len(signed_legs) != 2`**, discarding **`80.0%` of open RFQs (`6,434 / 8,038`)** and **`82.7%` of matched public `rfq_trades` (`292 / 353`)**.
  - [universal_executor.py:L3662-L3667](file:///Users/owenwassmer/dev/semarb/semarb/live/universal_executor.py#L3662-L3667), [L3782-L3783](file:///Users/owenwassmer/dev/semarb/semarb/live/universal_executor.py#L3782-L3783): `--max-standalone-drawdown-usd` defaults to `0.0`, disabling Pillar 8.2 incremental successor pricing out of the box (`0 / 151` clearing prints in our `S1..S9` replay).
  - [coverable_policy.py:L2313-L2321](file:///Users/owenwassmer/dev/semarb/semarb/growth/coverable_policy.py#L2313-L2321): bounded-shortfall entailment (`delta > 0`) restricts to single-literal lots (`len(l_set) != 1`).
  - [ingestor.py:L942, L1534](file:///Users/owenwassmer/dev/semarb/semarb/universe/ingestor.py#L942): `exhaustive_verified` is never set `True` anywhere in production ingestion → 100% of long complete-set arbs excluded.
  - [controller.py:L1035-L1042](file:///Users/owenwassmer/dev/semarb/semarb/latent/controller.py#L1035-L1042), [L1887](file:///Users/owenwassmer/dev/semarb/semarb/latent/controller.py#L1887): `ACQUIRE_EXTERNAL_SIGNAL` is emitted in 12 places (`116` ranked VoI items) with **zero production consumer**; `external_signals` are only hashed (`[:30]`) and never drive pricing/trading (`world_model.link_external_signals` & `link_opra_surfaces` are never called); OPRA bounds always dead-end in `bridge_Q_to_P_or_hedge_opra`.
  - [universal_executor.py:L2130-L2132](file:///Users/owenwassmer/dev/semarb/semarb/live/universal_executor.py#L2130-L2132): invented fill-probability proxy `p_est = 1.0 - 0.5 * (qty / depth)` still feeds Pillar 2's `sort_by_fragility_index`.
  - `AnytimeFillTiltLearner` (`fill_tilt_learners_calibrated: 0`) and `ActionConditionalEProcess` (`eprocess_values: {}`) are unwired from any live fill stream.

### C. Arbitrary Data & Universe Constraints (`S1..S10` Live Measurements)

| Bottleneck | Live Measured Drop | Code Location |
|---|---|---|
| **PMUS real L2 depth** | Only `758–1,989` of `22,722–24,066` markets (`3.3%–8.3%`) have real L2 quantities; `> 10,000` two-sided PMUS markets have `has_l2 = False`. | [ingestor.py:L933-L985](file:///Users/owenwassmer/dev/semarb/semarb/universe/ingestor.py#L933-L985) (`enrich_l2_books_max=30`, `ev.markets[:4]`) |
| **Kalshi batch L2 & SQLite persistence** | Only `53–152` of `166,395` markets (`0.03%–0.09%`) get batch L2; `~73,407` unquoted markets dropped from SQLite by `> 20_000` filter. | [ingestor.py:L1517-L1559](file:///Users/owenwassmer/dev/semarb/semarb/universe/ingestor.py#L1517-L1559), [shadow_runner.py:L254-L262](file:///Users/owenwassmer/dev/semarb/semarb/universe/shadow_runner.py#L254-L262) |
| **Unmatched public `rfq_trades`** | `647 / 1,000` (`64.7%`) unique public prints have `0` matched legs (no pagination on `/v1/rfqs/trades`, no ingestion-time `/v1/market/slug/{combo_symbol}` hydration, `max_direct_hydrate=15`). | [ingestor.py:L1202-L1205](file:///Users/owenwassmer/dev/semarb/semarb/universe/ingestor.py#L1202-L1205), [universal_executor.py:L3734](file:///Users/owenwassmer/dev/semarb/semarb/live/universal_executor.py#L3734) |
| **Fake `PM_INTL_SIGNAL` clarifications** | Fetches 15 Gamma `/events` titles — **zero `/market-clarifications` texts and zero Polymarket Global orderbooks**. | [ingestor.py:L1593-L1629](file:///Users/owenwassmer/dev/semarb/semarb/universe/ingestor.py#L1593-L1629) |
| **Hardcoded external signals & OPRA** | Only 7 SEC tickers (`limit=3`), 6 FRED series, 6 NOAA stations, 13 OPRA underlyings at **1 single expiry each** (`digitals[:20]`), sliced to `external_signals[:30]`. | [ingestor.py:L1652-L1656](file:///Users/owenwassmer/dev/semarb/semarb/universe/ingestor.py#L1652-L1656), [rulebooks.py:L859](file:///Users/owenwassmer/dev/semarb/semarb/universe/rulebooks.py#L859), [controller.py:L1390](file:///Users/owenwassmer/dev/semarb/semarb/latent/controller.py#L1390) |
| **Hard truncation slices across pipeline** | `rules_text[:2000]/[:600]`, `sections[:2000]`, `ev.markets[:2/:4/:6]`, `max_stage1_event_pairs=300`, `top_matches_per_event=3`, `max_candidates=40`, `max_slugs=80`, `proposed_unlicensed_edges[:50]`. | [ingestor.py](file:///Users/owenwassmer/dev/semarb/semarb/universe/ingestor.py), [world_model.py](file:///Users/owenwassmer/dev/semarb/semarb/latent/world_model.py), [controller.py](file:///Users/owenwassmer/dev/semarb/semarb/latent/controller.py), [universal_executor.py](file:///Users/owenwassmer/dev/semarb/semarb/live/universal_executor.py) |

### D. Verification Reality Audit

- **Python (`29` test files, `288` `test_*` functions, `326` assertions passing):**
  - `0 / 29` touch real recorded SQLite tape; `0 / 29` touch live/sandbox exchange APIs; `11 / 29` use mocks/fakes.
  - **Completely unverified exchange physics:** PMUS `/v1/rfqs/quotes` `$0.0001` stub-bid collar; `30s`/`1s` Accelerated `PUT .../confirm` timing (a 30s poll loop misses every `1s` Accelerated window); `15s`/`1s` crossing-timer races; real customer RFQ acceptance & competing MM quotes; live Stage 3 PMUS `/v2/orders` decimal partials & Kalshi V2 multi-leg partials; multi-hour daemon resilience under `429` bursts.
- **Lean 4 (`14` modules, `9,721` lines, `253` theorems/lemmas, `0` code-level `sorry`/`admit`):**
  - Core duality, fragility, Semi-Markov, finite-capacity, fractional-cube, and top-$k$ CVaR proofs are mathematically rock-solid (2 minor unused-var warnings remain in [CapacityComboVoI.lean](file:///Users/owenwassmer/dev/semarb/lean/SemArb/CapacityComboVoI.lean)).
  - **What Lean does NOT verify:** (1) whether Python's ingested inputs actually satisfy theorem hypotheses (e.g., `TAC.pdf` falsely tagged `k = 1`), (2) Lean-to-Python runtime equivalence outside `Epistemic.lean` ([test_lean_sync.py](file:///Users/owenwassmer/dev/semarb/tests/test_lean_sync.py)), and (3) asynchronous exchange race latency / private competing quotes.

---

## 4. Breaking the Red Queen Loop — Ordered Exit Milestones (Real-World Gates Only)

No milestone below is "done" until its **Real-World Exit Gate** passes on real data or real exchange responses.

| Milestone | Concrete Work | Real-World Exit Gate (Non-Negotiable) |
|---|---|---|
| **M1 — Soundness & Complete Data Floor (P0)** | 1. Delete hardcoded `_PMUS_MUTUALLY_EXCLUSIVE_TERMS_CODES` `k = 1` assumption (`TAC.pdf` & friends); block unverified `me_cluster` bypasses in `seam_compiler.py` / `controller.py` so only governing-verified or exchange-cleared `k` bounds certify `ACT_STRUCTURAL_ARB`.<br>2. Fix `/v1/rfqs` `429` exponential backoff, uncached-first PDF rotation, and `/v1/rfqs/trades` `combo_symbol` hydration.<br>3. Add a **real-tape CI regression gate** running against a frozen slice of `universal_shadow_24h.sqlite` (explicitly verifying `0` fake `k = 1` arbs on all `51` Oscar/Globe nominee & `nomcount` events!). | `rfqs_paginated_complete = True` across consecutive passes; PDF coverage growing cleanly past `100`; public print leg-match rate `> 85%` (up from `35.3%`); **`0` fake arbs** on all recorded multi-winner/cumulative events in CI. |
| **M2 — Close the Commercial Loop & Prune the Unwired Cathedral (P1)** | 1. Generalize `estimate_successor_residual_bounds` from `len == 2` to general $k \ge 2$ (recovering the dropped `80%` of open RFQs & `83%` of public prints).<br>2. Wire passive `0%`-maker cover acquisition (eliminating upfront taker drag) + real consumer for `ACQUIRE_EXTERNAL_SIGNAL` / `s1-lab` compilation.<br>3. Remove `p_est` heuristic; make an explicit **wire-or-retire decision** on every one of the `17` unreachable modules and `37` unwired Pillar 2–6 engines so the repo contains **only** active canonical code + cleanly isolated formal/research artifacts. | Zero-lookahead replay on `S1..S10+` actual public prints achieves positive net realized floor across **all** acquired lots (full-denominator accounting) across $k \ge 2$ combos; zero silent dead-end sinks or unwired illusions in `semarb/live/` & `semarb/latent/`. |
| **M3 — Empirical Exchange Physics Proof (P1, Explicit User Authorization)** | Tiny bounded live micro-probe on PMUS after M1 passes: test (a) `/v1/rfqs/quotes` stub-bid collar acceptance, (b) live WS/fast-poll `PUT .../confirm` latency on `30s` and `1s` Accelerated RFQs, (c) `/v2/orders` decimal (`0.01`) passive fills & cancels, and (d) real customer RFQ acceptance rate. | Direct empirical receipts answering all 4 unknowns (collar floor, confirm latency, passive fill rate, acceptance rate) with `$0.00` cash reconciliation drift. |
| **M4 — First Reconciled Multi-Customer Compounding Cycle & All-Markets Expansion (100× Proof)** | Execute and reconcile one full cycle on real flow: independently acquire cover → fill Customer 1 → carry exact post-action residual → fill Customer 2 (or cash-releasing exit) → redeploy freed cash into the next opportunity. Then connect `s1-lab`'s compiled semantic programs + real `/market-clarifications` + full external primary sources & additional executable asset-class rails (options/COBs, futures/perps, new venues) so any market enters through its meaning and economics without special-casing. | `completed_trades_count >= 1`, `real_exchange_fills_count >= 2`, `$0.00` unattributed cash drift, positive settled net cash after fees & rebates, and verified generalization across genuinely distinct market/asset families. |

---

## 5. Ledger Update Log

| Date (UTC) | Commit | Milestone / Reality Delta |
|---|---|---|
| 2026-12-05 | `320067f` | **Initial baseline established.** Caught P0 `TAC.pdf` `k = 1` / `me_cluster` blowup (`51` live events), `10/10` incomplete RFQ paginations, `100/4,815` frozen PDF cache, `64.7%` unmatched public prints, `len == 2` dropping `80%` of RFQs, `17/41` unwired modules, `37` unwired Pillar 2–6 engines, and `0/29` real-tape tests. Live accounts flat at `$178.1399` (`PAPER_ONLY`). |
