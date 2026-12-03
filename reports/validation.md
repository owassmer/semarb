# Wave 1 + Wave 2A Validation Report

This report records the verified implementation, Lean 4 formal proofs, Python test results, and benchmark measurements for the exact semantic arbitrage core through Wave 2A.

## 1. Formal Verification (Lean 4.12.0 + Mathlib v4.12.0)

- **Build command:** `lake build` in `lean/` — **0 errors, 0 warnings, 0 `sorry`s**.
- **Axiom audit** (`reports/lean_duality_verification.txt`): Every core theorem across all four modules depends solely on `[propext, Classical.choice, Quot.sound]` with **zero `sorryAx`**:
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
- **Finite algebra table sync:** `lean/tools/export_tables.py` matches `tests/fixtures/lean_tables.json` on all 648+ operator entries (verified by `tests/test_lean_sync.py`).

## 2. Python Test Suite

- **Environment:** Python 3.12.13, HiGHS 1.16.1, python-flint 0.9.0, z3-solver 5.4.1, pytest 9.2.0.
- **Command:** `python -m pytest -q`
- **Result:** **225 passed, 0 failed** (211 base + 7 Wave 1 reconciled tests in `tests/test_wave1_reconciled.py` + 7 Wave 2A tests in `tests/test_wave2a.py`).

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
