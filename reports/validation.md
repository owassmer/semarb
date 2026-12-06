# Wave 1 – Wave 5 Validation Report

This report records the verified implementation, Lean 4 formal proofs, Python test results, benchmark measurements, and live multi-venue execution-readiness verification for the exact semantic arbitrage core through Wave 5.

## 1. Formal Verification (Lean 4.12.0 + Mathlib v4.12.0)

- **Build command:** `lake build` in `lean/` — **0 errors, 0 warnings, 0 `sorry`s**.
- **Axiom audit** (`reports/lean_duality_verification.txt`): Every core theorem across all seven modules (33 theorems total) depends solely on `[propext, Classical.choice, Quot.sound]` with **zero `sorryAx`**:
  - **Normative Clash (`lean/SemArb/NormativeClash.lean`):**
    - `SemArb.theorem_10_5_weak_duality`
    - `SemArb.theorem_10_5_clash_superhedging_duality` — **unconditional general Fenchel strong duality in `EReal`**
    - `SemArb.primal_dual_bracket_sound` — **simultaneous `PrimalDualBracket` soundness (`L ≤ V_arb ≤ C*(p)` for any simplex world-box mixture)**
    - `SemArb.theorem_10_6_lower_facet_fractional_hedge`, `SemArb.theorem_10_6_upper_facet_fractional_hedge`, `SemArb.theorem_10_8_anytime_soundness`
  - **Contextual Separation & Local Polytope (`lean/SemArb/ContextualArb.lean`):**
    - `SemArb.theorem_9_2_weak_duality`, `SemArb.contextual_weak_duality_ereal`, `SemArb.contextual_farkas_ray_value`
    - `SemArb.theorem_9_2_strong_duality_ereal` — **unconditional general signed-extension LP strong duality in `EReal`**
    - `SemArb.pricing_bound_reparam_exact`, `SemArb.pricing_bound_sound` — **exact separator-message cancellation & `PricingBound` soundness**
    - `SemArb.corollary_9_4_anytime_soundness`
  - **Execution Guards, Escrow, LR E-Values & BSS Duality (`lean/SemArb/ExecutionGuards.lean`):**
    - `SemArb.theorem_5_3_nested_update_preserves_floor`, `SemArb.theorem_5_3_shock_reserve_bound`, `SemArb.theorem_6_2_settled_supermartingale_step`
    - `SemArb.esr_escrow_open_preserves_potential`, `SemArb.esr_escrow_outcome_potential_change`, `SemArb.esr_escrow_conditional_drift_nonpositive`
    - `SemArb.likelihood_ratio_evalue_valid` — **nonnegativity and null expectation `≤ 1` for shrunk likelihood-ratio e-values**
    - `SemArb.info_relaxation_weak_duality` — **Brown–Smith–Sun information-relaxation weak duality**
  - **Compiler Soundness, Amendment Widening & Phantom-Profit Bounds (`lean/SemArb/CompilerSoundness.lean`):**
    - `SemArb.equivalent_programs_equal_arb` — **semantic payoff equivalence implies equal `P_N`, primal, and dual arbitrage values**
    - `SemArb.payoff_widening_monotone` — **widening world payoff boxes enlarges `P_N` and lowers primal/dual arbitrage values**
    - `SemArb.world_widening_monotone` — **retracting factual constraints (`Ω₁ ↪ Ω₂`) enlarges `P_N` and lowers primal/dual arbitrage values**
    - `SemArb.cross_eval_phantom_profit_bound` — **single distinguishing witness world under true spec bounds every certified surplus and exposes phantom-profit traps**
  - **Dated Calendar Funding, Executable Restrictions & Dynamic Filtration Duality (`lean/SemArb/DynamicFiltration.lean`):**
    - `SemArb.dated_calendar_funded_npv_sound` — **exact 100%-collateral calendar arbitrage (`n = 1/R_min`, `y = 1` over `E₂ = false`) guarantees payoff `≥ 1` and strictly positive funded NPV**
    - `SemArb.executable_subset_monotone` — **enforcing `w_i = 0` on non-executable venues (`PM_INTL_SIGNAL`) preserves soundness and monotonicity**
    - `SemArb.dynamic_filtration_weak_duality` — **Dynamic Credal FTAP weak duality bounding adapted filtration profit by root + `Q`-weighted atom conjugates**
    - `SemArb.dynamic_dominates_static` — **dynamic filtration arbitrage value in `EReal` dominates static buy-and-hold whenever `C₁ a 0 = 0`**
  - **Cross-Asset Separate-`(P, Q)` Risk Transfer (`lean/SemArb/CrossAssetRisk.lean`):**
    - `SemArb.model_free_option_es_bound` — **nonparametric put-strip ES upper bound under Radon–Nikodym ceiling `P ω ≤ Λ_bar * Q ω` (zero parametric assumptions)**
    - `SemArb.finite_depth_conjugate_hedge_upper` — **finite-depth conjugate dual upper certificate bounding ES improvement by `es0 - u^T X + U_C`**
    - `SemArb.adapted_snell_le_clairvoyant` — **nonanticipative pre-revelation American exercise `max e₀ (∑ Q ω * V₁ ω) ≤ ∑ Q ω * max e₀ (V₁ ω)`**
    - `SemArb.pqd_submodular_step_inequality` — **exact submodularity kernel of the hinge tail excess `max 0 (x + c - h * y - t)` grounding PQD conservative floors**
- **Finite algebra table sync:** `lean/tools/export_tables.py` matches `tests/fixtures/lean_tables.json` on all 648+ operator entries (verified by `tests/test_lean_sync.py`).

## 2. Python Test Suite

- **Environment:** Python 3.12.13, HiGHS 1.16.1, python-flint 0.9.0, z3-solver 5.4.1, pytest 9.2.0.
- **Command:** `python -m pytest -q`
- **Result:** **260 passed, 0 failed** (211 base + 7 Wave 1 + 7 Wave 2A + 4 Wave 2B + 5 Wave 2C + 5 Wave 3A + 7 Wave 3B + 6 Wave 4A + 3 Wave 4B + 2 Wave 4C + 3 Wave 5 tests in `tests/test_wave5.py`).

## 3. Measured Benchmarks

### 3.1 Cold Odd-Torus Contextual Separation (`reports/graph_benchmark.json`)

| Instance | Worlds | Cliques | Master | Total (s) | LP (s) | Oracle (s) | Independent Verify (s) | Exact Negativity |
|---|---:|---:|---|---:|---:|---:|---:|---|
| 3×3 torus | 512 | 18 | Rebuilt | 0.158 | 0.066 | 0.008 | 0.0010 | `1/2` |
| 3×3 torus | 512 | 18 | Persistent | **0.067** | 0.047 | 0.008 | 0.0009 | `1/2` |
| 5×5 torus | 33,554,432 | 50 | Rebuilt | 21.329 | 9.174 | 0.844 | 0.0089 | `1/4` |
| 5×5 torus | 33,554,432 | 50 | Persistent | **9.769** | 8.609 | 0.881 | 0.0089 | `1/4` |

### 3.2 Streaming Quote Updates, Clique Merging & Dual Pruning (`reports/streaming_quotes_benchmark.json`)

- **3×3 torus 12-quote stream (`PersistentContextualSession` vs. cold `separate`):**
  - Total stream: **`0.120 s`** vs. **`0.725 s`** cold (**6.05× faster**), 6 basis-region hits (mean **`0.51 ms`**, 0 oracle / 0 LP solves), 1 structural Farkas hit (`0.08 ms`).
- **5×5 torus (33.5M worlds) 12-quote stream (`PersistentContextualSession`):**
  - Cold step 0: `9.257 s` (`314` master solves, `728` oracle calls).
  - **All 11 subsequent quote updates combined: `0.853 s`** (`4` basis-region hits at **`1.07–9.82 ms`**, mean **`4.67 ms`**, 0 oracle / 0 LP solves; `6` warm-started CG solves at **`127–149 ms`** with `0–2` oracle calls and `1` master solve; `1` structural Farkas hit at **`0.17 ms`**). Every certificate passed independent `verify_certificate`.
- **Frustrated Odd-Cycle Clique-Merge Refinement (`propose_merges`):**
  - 3-cycle: pairwise `0` → exact `1` in **`0.46 ms`** (`merged_table_size = 8`).
  - 5-cycle: pairwise `0` → exact `1` in **`0.95 ms`** (`merged_table_size = 32`).
- **Zero-Oracle Dual-Upper Pruning (`DualUpperCertificate` / `PrimalDualBracket` on 5×5, 10 instruments):**
  - Verified `U(p) == 0` (`decision = "pruned"`) in **`10.75 ms`** with **`0` oracle calls** (vs. `16.36 ms` full `solve_clash`).

### 3.3 Incremental Exact LP (`reports/lp_benchmark.json`)

| Workload | Persistent (s) | Rebuilt (s) | Speedup | Persistent `basis_inversions` | Persistent `basis_solves` |
|---|---:|---:|---:|---:|---:|
| `compatible_columns` | 0.067 | 0.287 | 4.31× | 0 | 1 |
| `improving_columns` | 0.113 | 0.320 | 2.83× | 0 | 64 |
| `exact_repairs` | 0.107 | 0.526 | 4.94× | 1 | 1 |
| `extreme_scaling` | 0.157 | 1.649 | **10.51×** | 1 | 33 |

### 3.4 Persistent Multi-Order Hidden-Regime FIFO POMDP & Brown–Smith–Sun Bound (`reports/queue_benchmark.json`)

150 dev sessions → frozen detector parameters (quiet-horizon guards satisfied on both E-SR arms) → 400 held-out sessions (160 steps/session; 4,338 stationary, 2,786 changed order windows). Exact paired counterfactual identity `pnl_vs_funded_hold == toxic_loss_avoided - spread_forfeited` verified on every arm.

| Arm | Net P&L | vs. Hold | Uninformed Fills | Informed Fills | Good Fills Forfeited | Toxic Fills Avoided | Spread Forfeited | Toxic Loss Avoided |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `funded_hold` | -6.71 | 0.00 | 2,473 | 786 | 0 | 0 | 0.00 | 0.00 |
| `queue_policy` | +6.42 | +13.13 | 2,062 | 355 | 411 | 431 | 4.11 | 17.24 |
| `queue_and_detector` (depletion E-SR) | +6.51 | +13.22 | 1,843 | 298 | 630 | 488 | 6.30 | 19.52 |
| `queue_and_lr_esr` (generic 2×/4×/6× LR mixture E-SR) | **+7.02** | **+13.73** | 1,726 | **256** | 747 | 530 | 7.47 | 21.20 |
| `belief_pomdp` (exact parametric Bayesian comparator) | +9.38 | +16.09 | 1,706 | 192 | 767 | 594 | 7.67 | 23.76 |

- **Brown–Smith–Sun Information-Relaxation Upper Bound** (exact per-step causal conditional expectation penalty from the 21-point belief table):
  - True continuous-belief POMDP ceiling: **`8.992 ± 0.180`**
  - Control-variate `belief_pomdp` expected value (`R - Z`, unbiased): **`8.942 ± 0.180`**
  - Pathwise duality gap (`U - (R - Z) ≥ 0` on every order): **`+0.0499 ± 0.0095`** (certifying that `belief_pomdp` attains **99.45%** of the theoretical continuous-belief optimum, and quantifying the exact remaining gap for Wave 2B adaptive policies).

### 3.5 Wave 2B Learned Primal–Dual Proposer, Structural Refiner & Basis Router (`reports/latent_proposer_benchmark.json`)

Strictly separated train → held-out test splits; **100%** of neural outputs independently verified by exact rational certificate checkers (`verify_primal_dual_bracket`, `verify_pricing_bound`, `verify_certificate`).

- **Value-Trained `RecurrentBracketProposer` (80 train → 60 held-out markets: 19 arb, 41 no-arb; mean exact $V^* = 0.12116$; zero teacher labels):**
  | Arm | Verified | Mean $L$ | Mean $U$ | Mean Gap $U - L$ | Arb Detected | No-Arb Pruned ($U=0$) | Mean Steps | Mean ms |
  |---|---:|---:|---:|---:|---:|---:|---:|---:|
  | `zero_uniform_baseline` | 60/60 | 0.0000 | 4.3411 | 4.3411 | 0.0% | 0.0% | 0.0 | 1.32 |
  | `untrained_proposer` | 60/60 | 0.0058 | 0.5510 | 0.5451 | 5.3% | 29.3% | 10.0 | 5.39 |
  | `trained_proposer_pure` (0 LP, 0 oracle) | 60/60 | **0.0332** | **0.1711** | **0.1379** | **31.6%** | **51.2%** | 10.0 | 5.43 |
  | `trained_proposer_halting` (early halt) | 60/60 | 0.0295 | 0.2008 | 0.1712 | 31.6% | 34.2% | **7.43** | **4.64** |
  | `trained_proposer + polish + pool dual` | 60/60 | 0.0301 | **0.1212** | **0.0911** | 31.6% | **100.0%** | 7.43 | 5.99 |
- **`LearnedRefinementSelector` (30 train → 25 held-out multi-cycle graphs, 32 candidate regions/graph):**
  - `smallest_table_heuristic (top-1)`: `27.1%` capture; `random_candidate (top-1)`: `54.9%` capture.
  - **`learned_top1`**: **`73.6%`** exact gap closure in **`4.56 ms`** vs. `215.2 ms` exhaustive (**`47.2×` speedup**, `1` vs `32` regions evaluated).
  - **`learned_top2`**: **`78.0%`** exact gap closure in **`8.41 ms`** (**`25.6×` speedup**, `2` vs `32` regions evaluated).
- **Hybrid `LearnedBasisRouter` (alternating 4-cone quote streams, 20 held-out queries):**
  - **3×3 torus:** **`100.0%` top-1 hit rate (`20/20`)**, cutting exact FLINT checks from `45 → 20` (`2.25 → 1.00` checks/hit).
  - **5×5 torus (33.5M worlds):** **`100.0%` top-1 hit rate (`15/15` hits on probe #1)**, cutting exact FLINT checks from `103 → 45` (`6.87 → 3.00` checks/hit including all 5 cone misses).

### 3.6 Wave 2C Universal Cross-Domain Rulebook Transfer, Active Disagreement & Governance Invalidation (`reports/rulebook_transfer_benchmark.json`)

5-seed evaluation (`seeds = 2026..2030`) on 36 completely unseen novel event markets (strictly disjoint domain vocabularies AND strictly held-out phrasing templates never present in any training set; exact oracle arbitrage ceiling `37.200`):

| Arm | Training Data | Exact `N4` Equiv | Phantom-Profit Traps | Inquiries Escalated | True Certified Surplus | % Oracle Ceiling |
|---|---|---:|---:|---:|---:|---:|
| `pm_only_small` | Historical PM only (`n=29`) | 28.9% | 10.0 | 0.0% | **-7.600** | -20.4% |
| `pm_plus_active_disagreement` | Historical PM + credible-set guard | 69.5% | 2.2 | 43.9% | +29.280 | 78.7% |
| `external_rulebook_pretrained` | External rulebooks ONLY (`n=192`, 0 PM) | 69.4% | 2.0 | 0.0% | **+20.400** | 54.8% |
| `external_plus_active_disagreement` | External rulebooks + credible-set guard | **82.8%** | **0.0** | **19.4%** | **+33.840** | **91.0%** |

- **Leave-One-External-Domain-Out Zero-Shot Transfer:** Training on any 3 external domains (ISDA, SEC/M&A, Exchange/Macro, Statutory/CFR) and evaluating zero-shot on the held-out 4th achieves **`100.0%`** exact `N4` equivalence across all 4 domains (`invariant_vocab_size = 512`).
- **`GovernanceWorkspace` Incremental Amendment Invalidation (`200` contracts, `20` governance patches):** **`95.0%`** cache hit rate (`3,800` reused / `200` invalidated), **`10.90×`** speedup (`0.0943 s` incremental vs. `1.0281 s` cold recompile), and **`0`** verdict or payoff mismatches vs. cold recomputation.

### 3.7 Wave 3A Dated Calendar Funding, Dynamic Filtration, 3-Venue Bridge & Execution Control (`reports/wave3a_benchmark.json`)

- **Dated Calendar-Arbitrage Funding (`40` staggered Kalshi deadline ladders, 100% zero-yield collateral + state-contingent reinvestment):**
  - Equal-unit naive trader: `5` trades, `+$0.1833` funded NPV.
  - **Exact `DatedClashMarket` solver:** **`22` trades**, **`+$3.0900` funded NPV (`16.86×` multiplier)**, **`40/40` exact zero-gap certificates** at **`1.174 ms`/ladder**.
- **Dynamic Fact-Collapse Filtration (`30` staggered CPI → FOMC catalyst chains):**
  - Static buy-and-hold: **`$0.000`**; single-leg naive dynamic unwind: `+$16.200`.
  - **Exact $\mathcal{F}$-adapted `FactCollapseFiltration` solver:** **`+$24.234`** (**`+49.59%` cross-instrument equalizer lift**), **`30/30` exact zero-gap Martingale duals** at **`3.093 ms`/chain**.
- **3-Venue 7-Way Discovery Bridge (`60` `KALSHI` × `PMUS` × `PM_INTL_SIGNAL` pairs):**
  - Raw `KNEE` auto-trader: **`-$101.00`** (`15` residual tail traps, `10` illegal US `PM_INTL` fill attempts).
  - **Wave 3A Credible-Set + Venue Policy Guard:** **`+$28.00`** (**`0` phantom traps**, **`0` illegal `PM_INTL` fills**, `20/20` clean arbs certified, `15/15` subtle 9.5% tail traps isolated as `SourceInquiryTicket`s, `10/10` `PM_INTL` pairs cleanly routed to `signal_only`).
- **Execution Control (`50` partial-fill legging episodes + `20` passive MM cycles + early-unwind capital allocator):**
  - `SequentialLegger`: lifts worst-case P&L from **`-$39.78`** (simultaneous naive taker) to **`+$10.82`** (`6` emergency unwinds, **`0` equity-floor breaches**).
  - `CombinatorialMarketMaker`: assembles **`+$0.80`** zero-taker-fee passive synthetic arbs across `20` cycles (`0` floor breaches).
  - `CapitalVelocityAllocator`: early-unwind recycling lifts net wealth **`$236.50 → $1,083.50` (`+358.14%`)**.

### 3.8 Wave 3B Separate-`(P, Q)` Cross-Asset Risk Transfer & Live 45k-Event 3-Venue Catalog Scan (`reports/wave3b_benchmark.json`)

- **Model-Free Option-Chain ES Upper Bound (`beta = 0.05`, `S_0 = 100`, 9-strike put strip `K in [70..110]`):**
  - Across all three Radon–Nikodym regimes (`lambda_bar in {1.00, 1.25, 1.50}`), the nonparametric OTM put bound at `K* = 80.0` achieves **`1.0000×` exact tightness** (`27.20`, `29.00`, `30.80`/share vs. `66.20–99.30` at ATM `K = 100` and `186.20–284.30` at ITM `K = 110`).
- **Separated-`(P, Q)` vs. Naive Diagonal `Q = P` Finite-Depth Hedge Sizing (`$100,000` portfolio, 4-world credal set):**
  - **Deep books (`solve_separated_pq_hedge`):** exact **`0` duality gap** (`$4,464.2857` primal = `$4,464.2857` conjugate upper bound, **`25.43 ms`**).
  - **Naive diagonal `Q = P` overstatement:** over-sizes hedge (`11,484.35` vs. `9,920.63`), claims `$5,167.96`, but drops to `$4,229.73` on the off-diagonal `(P=l_drift, Q=l_barbell)` (**`+$938.23` / `+22.18%` overstatement**); separated sizing delivers **`+$234.56` higher true worst-case ES reduction** while spending **`$547.30` less cash**.
  - **Truncated finite-depth cap (`5,000` units/instrument):** cleanly allocates `[5000, 5000]` at `$2,500.00` cost, certifying `$3,166.6667` with exact **`0` duality gap**.
- **Floor-Free Binomial, Adapted Dated American Snell & PQD Continuous-Mark Jensen Lift:**
  - `forward_centered_binomial_put` calibrates monotonically from `sigma = 0.0` through `1e-6, 0.001, 0.003871` with zero CRR volatility floor failures.
  - `adapted_snell_american_put` quantifies exact **`+50.0%` clairvoyant per-world overstatement** (`1.0 vs. 1.5` up through `8.0 vs. 12.0`).
  - Exact `O(n_M log n_X)` PQD product-profile integration (`8,000` draws/regime, **`4.93 ms`**) achieves a **`4.7741×` Jensen lift** (`$18,306.82` continuous pre-settlement mark ES reduction vs. `$3,834.59` binary expiry settlement at identical conditional means).
- **Live Read-Only 3-Venue 45,249-Event Catalog Discovery Scan (`scenario-ledger/observations/catalog.sqlite`, `?mode=ro`):**
  - Scanned all **`45,249` live open events** (`28,344` US-executable Kalshi + PMUS, `16,905` PM Intl `signal_only`) in **`2.1521 s`** with **`0` `PM_INTL` executable violations**.
  - Discovered **`12` PMUS Range-vs-Above structural ladders** (up to `243` legs on `btc-{range|above}-hr`, `175` weekly BTC, `155` ETH, `143` SOL), **`25` top staggered-deadline Kalshi macro/rates/FX calendar ladders** (`KX10YRRATEEVENT` 19 expiries / `1,199` markets, `KX2YRRATEEVENT` 19 / `1,148`, `KX30YRRATEEVENT` 18 / `1,097`), **`25` US-executable `PMUS × KALSHI` pairs** (top Jaccard `1.0000`), and **`25` `KALSHI × PM_INTL_SIGNAL` read-only pairs** (all strictly `executable=False`).

### 3.9 Wave 4A Live Multi-Venue Authenticated Read-Only Burn-In & Paper Harness (`reports/wave4a_live_burnin.json`)

- **Authenticated Live Connectivity (strict `PAPER_ONLY` read-only — zero real orders placed):**
  - **Polymarket US (`Ed25519`):** authenticated REST `/v1/account/balances` + `wss://api.polymarket.us/v1/ws/markets` batch L2 snapshots (`36` live books/cluster in one WS round trip).
  - **Kalshi (`Ed25519`):** authenticated REST `/trade-api/v2/portfolio/balance` + batch 100-ticker orderbooks + **`cfbenchmarks_value_5hz` live WebSocket** (`12` ticks captured: `BRTI = $56,112.86` at `-3.74 bps` vs. Coinbase live `BTC-USD = $56,133.86`).
  - **Coinbase CDP (`EdDSA` JWT):** authenticated `/api/v3/brokerage/accounts` + live discovery of US-regulated CFM perpetual/futures (`BIP-20DEC30-CDE`, `ETP-20DEC30-CDE`, `BIT-24DEC26-CDE`, `GOL-27JAN27-CDE`).
- **Live Exact Rational Certification & Shadow-Quote MM Discovery (`9.798 s` total, `182` live L2 books + `14` index ticks recorded to replayable SQLite WAL tape):**
  - **PMUS hourly `btc-{range|above}-hr-2026-12-03-0900z` (`36` legs, `19` exact cent-partition worlds):** certified exact `0.0` taker arb in **`30.93–48.30 ms`** and surfaced **`5` live passive MM spreads (`6.0–7.0¢`)** straddling exact dual shadow prices $p^* \in P_N$ (`bid 0.80 / ask 0.87` at `$55,900`, `bid 0.05 / ask 0.11` at `$56,500`).
  - **Unified Cross-Venue `PMUS × Kalshi` daily `btc-{range|above}-day-2026-12-03` (`22:00Z`, `BRTI` — `36` PMUS + `16` Kalshi `KXBTC` = `52` legs, `34` worlds):** certified exact `0.0` taker arb in **`1.20 s`** with `verify_certificate` and surfaced **`4.0¢` passive MM spreads** around exact dual shadow prices.
  - **Live 6-Expiry Kalshi 10Y Treasury Calendar Ladder (`KX10YRRATEEVENT_strike_5.1`):** certified via Wave 3A `DatedClashMarket` (`3.50% APY` carry) in **`3.125 ms`** with **`exact_zero_gap: true`**.
- **Graduation Gate 1 Safety Invariants:** **`passed_all_safety_gates: true`** (`pm_intl_violations = 0`, `equity_floor_breaches = 0`, `stale_rejections = 0`, `kill_switch_tripped = false`).

### 3.10 Wave 4B Live Continuous Multi-WS Capture Across `2026-12-03T09:00:00Z` Hourly `BRTI` Expiry (`reports/wave4b_live_stream.json`)

- **Continuous Live Multi-WS Telemetry (`260.62 s` spanning `08:55:46Z → 09:00:07Z`, strict `PAPER_ONLY`):**
  - **`10,930` live events streamed concurrently** (`3,866` Kalshi 5Hz CF Benchmarks ticks, `3,100` PMUS WS L2 book updates + `4` live PMUS trades, `3,952` Coinbase WS `BTC-USD` + `BIP-20DEC30-CDE` ticks, `12` Kalshi WS book updates, **`492` exact `ClashMarket` certification cycles**), recording a replayable SQLite WAL tape with **`0` crashes, `0` stale fills, and `0` `PM_INTL` violations**.
  - **Live Final-Minute 60s `BRTI` Fact-Collapse Filtration (`08:59:00Z → 09:00:00Z`):** `109` exact certifications across all `60/60` seconds collapsed **`35` of `36` strikes deterministically** down to `$55,810.49` vs. Kalshi's official REST 60-second settlement average **`$55,810.996`** (`0.9 bps` alignment).
  - **Automated Post-Expiry Settlement Reconciliation & Live Paper Lessons Learned:**
    - Caught **`1` real live PMUS FIFO passive fill** (`$0.48` cost → `$1.00` winning payout = **`+$0.52` settled event profit**, `$1,000.00 → $1,000.52`, all collateral unlocked to `$0.00`).
    - Surfaced two critical real-world execution bugs *before risking live capital* (both immediately fixed & regression-tested in `tests/test_wave4b.py`):
      1. **Pin-gamma perp churn:** ATM digital delta near $T \to 0$ triggered `24` nano BTC perp trades (`-$8.05` fees) hedging a `$1` binary → fixed via `min_binary_exposure_usd = $250`, exposure-capped contract ceiling, and `min_tau_seconds_to_hedge = 600 s` pin-gamma cutoff.
      2. **LP-vertex fair distortion:** blending an arbitrary non-unique dual vertex `p*` (`0.2678`) 50/50 with live `BRTI` digital fair (`0.8201`) distorted quotes in wide spreads → fixed to anchor passive quotes directly to the live 5Hz `BRTI` digital surface clamped inside live no-arb book spreads.

### 3.11 Wave 4C Autonomous Multi-Expiry Rollover Supervisor & Live OPRA/FRED Option-Chain ES Monitor (`reports/wave4c_supervisor_smoke.json`)

- **Live FRED + Massive US OPRA Nonparametric Option-Chain ES Certification (zero Black–Scholes):**
  - Live FRED `DGS3MO` yield: **`4.32%`**.
  - **Live `IBIT` (`2026-12-07`, `62` OPRA put quotes, spot `$31.53`):** exact rational 95% ES upper bound **`8.98%`** (`$2.8309`/share, binding strike `$30.50`) at $\bar{\Lambda}=1.0$, rising monotonically to **`10.41%`** ($\bar{\Lambda}=1.25$) and **`11.52%`** ($\bar{\Lambda}=1.50$).
  - **Live `SPY` (`2026-12-07`, `161` OPRA put quotes, spot `$737.16`):** exact rational 95% ES upper bound **`3.82%`** (`$28.1643`/share, binding strike `$718.00`) at $\bar{\Lambda}=1.0$, rising monotonically to **`4.13%`** ($\bar{\Lambda}=1.25$) and **`4.37%`** ($\bar{\Lambda}=1.50$).
- **Autonomous Multi-Expiry Rollover Supervisor Smoke Cycle (`20 s` live session, `PAPER_ONLY`):**
  - Ingested **`1,474` live events**, ran **`35` exact `ClashMarket` cert cycles**, executed **`0` churn perp hedges** (confirming Wave 4B's anti-churn fix), wrote persistent `data/paper_ledger.sqlite` + live `reports/live_paper_scorecard.{md,json}`, with **`gate1_safety_clean: true`** (`0` crashes, `0` `PM_INTL` violations, `0` equity-floor breaches).

### 3.12 Wave 5 Unified 10-Initiative Multi-Alpha Engine & Live Dry-Run Execution Verification (`reports/wave5_unified_readiness.json`, `reports/wave5_8h_projection.json`)

- **Live Multi-Venue Account & Schema Verification (`5.95 s`, `PAPER_ONLY` dry-run — zero real orders submitted):**
  - Synced live balances across all 3 accounts (`$35.00` PMUS + `$24.85` Kalshi + `$20.16` Coinbase = **`$80.01`** aggregate capital).
  - Verified live Coinbase CDP `POST /api/v3/brokerage/orders/preview` returned **`HTTP 200 OK`** (`41` preview fields, zero-risk order auth & payload proof), alongside offline mocked-HTTP verification of Kalshi V2 `POST /trade-api/v2/portfolio/events/orders` (`post_only=True`) and PMUS `POST /v1/orders`.
  - **0-Oracle Dual-Upper Pruning Speedup (`fast_dual_upper_prune`):** Pruned **`4/6`** live clusters (`btc-{range|above}-hr`, `eth-range-hr`, `sol-range-hr`, `kalshi-KXBTC+KXBTCD`) in **`0.022–0.235 ms`** with **`0` LP solves**, invoking exact FLINT rational `ClashMarket` only on `kalshi-KXETH+KXETHD` (`6.86 ms`).
  - Surfaced live velocity-ranked opportunities across `5Hz BRTI` (`cpc-btc-updown-1h`, `+4.3¢` net edge) and zero-fee Kalshi maker MM (`KXETHD`, `49¢` spread), with **`0` `PM_INTL_SIGNAL` violations**.
- **Honest 20,000-Path 8-Hour Compounding Reality Analysis (`$80.01` starting capital, `reports/wave5_8h_projection.json`):**
  - `conservative` (`75%` reserve floor = `$60.01`): mean `$88.09`, median `$87.97`, `P(>= 2x) = 0.0%`, `P(>= 10x) = 0.0%`, `P(hit floor) = 0.0%`.
  - `aggressive` (`40%` reserve floor = `$32.00`): mean `$150.53`, median `$85.70`, `p90 = $334.10`, `P(>= 2x) = 28.43%`, `P(>= 5x) = 7.44%`, `P(>= 10x) = 1.59%`, `P(hit floor) = 28.71%`.
  - `moonshot_10x` (`25%` reserve floor = `$20.00`): mean `$972.67`, median `$20.00`, `p90 = $213.33`, `p99 = $8,439.61`, `P(>= 5x) = 7.51%`, `P(>= 10x) = 5.32%`, `P(hit floor) = 81.34%`.
