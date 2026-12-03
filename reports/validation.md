# Reconciled Wave 1 Validation Report

This report records the verified implementation, Lean 4 formal proofs, Python test results, and benchmark measurements for the reconciled Wave 1 exact semantic arbitrage core.

## 1. Formal Verification (Lean 4.12.0 + Mathlib v4.12.0)

- **Build command:** `lake build` in `lean/` — **0 errors, 0 warnings, 0 `sorry`s**.
- **Axiom audit** (`reports/lean_duality_verification.txt`): Every core theorem across all four modules depends solely on `[propext, Classical.choice, Quot.sound]` with **zero `sorryAx`**:
  - `SemArb.theorem_10_5_weak_duality` (`lean/SemArb/NormativeClash.lean`)
  - `SemArb.theorem_10_5_clash_superhedging_duality` — **unconditional general Fenchel strong duality in `EReal`** (`lean/SemArb/NormativeClash.lean`), proved via `geometric_hahn_banach_open`, positive homogeneity, finite-corner closedness of `normativeCredalPolytope`, and `geometric_hahn_banach_point_closed`
  - `SemArb.theorem_10_6_lower_facet_fractional_hedge`, `SemArb.theorem_10_6_upper_facet_fractional_hedge`, `SemArb.theorem_10_8_anytime_soundness`
  - `SemArb.theorem_9_2_weak_duality`, `SemArb.contextual_weak_duality_ereal`, `SemArb.contextual_farkas_ray_value`
  - `SemArb.theorem_9_2_strong_duality_ereal` — **unconditional general signed-extension LP strong duality in `EReal`** (`lean/SemArb/ContextualArb.lean`), proved via direct finite-dimensional cone closedness (Bolzano–Weierstrass), `geometric_hahn_banach_point_closed`, and `contextual_farkas_ray_value`
  - `SemArb.pricing_bound_reparam_exact`, `SemArb.pricing_bound_sound` — **exact separator-message cancellation and local-polytope `PricingBound` soundness** (`lean/SemArb/ContextualArb.lean`)
  - `SemArb.corollary_9_4_anytime_soundness`
  - `SemArb.theorem_5_3_nested_update_preserves_floor`, `SemArb.theorem_5_3_shock_reserve_bound`, `SemArb.theorem_6_2_settled_supermartingale_step`
  - `SemArb.esr_escrow_open_preserves_potential`, `SemArb.esr_escrow_outcome_potential_change`, `SemArb.esr_escrow_conditional_drift_nonpositive` — **opening-time ticket escrow accounting matching `FundedTicketLedger`** (`lean/SemArb/ExecutionGuards.lean`)
- **Finite algebra table sync:** `lean/tools/export_tables.py` matches `tests/fixtures/lean_tables.json` on all 648+ operator entries (verified by `tests/test_lean_sync.py`).

## 2. Python Test Suite

- **Environment:** Python 3.12.13, HiGHS 1.16.1, python-flint 0.9.0, z3-solver 5.4.1, pytest 9.2.0.
- **Command:** `python -m pytest -q`
- **Result:** **218 passed, 0 failed** (including 7 reconciled Wave 1 paired soundness/completeness regression tests in `tests/test_wave1_reconciled.py`).

## 3. Measured Benchmarks

### 3.1 Odd-Torus Contextual Separation (`reports/graph_benchmark.json`)

Combines structural row reduction ($R A = 0$, reducing 5×5 master from 201 rows to 76 rows), precompiled exact integer-scaled Min-Sum Variable Elimination, and lazy `B.inv()` exact basis verification.

| Instance | Worlds | Cliques | Master | Total (s) | LP (s) | Oracle (s) | Independent Verify (s) | Exact Negativity |
|---|---:|---:|---|---:|---:|---:|---:|---|
| 3×3 torus | 512 | 18 | Rebuilt | 0.158 | 0.066 | 0.008 | 0.0010 | `1/2` |
| 3×3 torus | 512 | 18 | Persistent | **0.067** | 0.047 | 0.008 | 0.0009 | `1/2` |
| 5×5 torus | 33,554,432 | 50 | Rebuilt | 21.329 | 9.174 | 0.844 | 0.0089 | `1/4` |
| 5×5 torus | 33,554,432 | 50 | Persistent | **9.769** | 8.609 | 0.881 | 0.0089 | `1/4` |

### 3.2 Incremental Exact LP (`reports/lp_benchmark.json`)

32 rows, 120 sequential column appends, 3 repeats.

| Workload | Persistent (s) | Rebuilt (s) | Speedup | Persistent `basis_inversions` | Persistent `basis_solves` |
|---|---:|---:|---:|---:|---:|
| `compatible_columns` | 0.067 | 0.287 | 4.31× | 0 | 1 |
| `improving_columns` | 0.113 | 0.320 | 2.83× | 0 | 64 |
| `exact_repairs` | 0.107 | 0.526 | 4.94× | 1 | 1 |
| `extreme_scaling` | 0.157 | 1.649 | **10.51×** | 1 | 33 |

### 3.3 Persistent Multi-Order Hidden-Regime FIFO Execution (`reports/queue_benchmark.json`)

150 dev sessions → frozen detector parameters (`bet = 2.0`, `threshold = 160.0`, `cooldown = 8` steps; quiet-session bound $R_{160} = 27.26 < 160.0$ satisfied) → evaluated out-of-sample on 400 held-out sessions (160 steps/session; 4,338 stationary and 2,786 regime-changed order windows). Exact paired identity `pnl_vs_funded_hold == toxic_loss_avoided - spread_forfeited` verified on every arm.

| Arm | Net P&L | vs. Hold | Uninformed Fills | Informed Fills | Good Fills Forfeited | Toxic Fills Avoided | Spread Forfeited | Toxic Loss Avoided |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `funded_hold` | -6.71 | 0.00 | 2,473 | 786 | 0 | 0 | 0.00 | 0.00 |
| `queue_policy` | +6.42 | +13.13 | 2,062 | 355 | 411 | 431 | 4.11 | 17.24 |
| `queue_and_detector` | **+6.51** | +13.22 | 1,843 | 298 | 630 | 488 | 6.30 | 19.52 |
| `belief_pomdp` (oracle comparator) | +9.38 | +16.09 | 1,706 | 192 | 767 | 594 | 7.67 | 23.76 |

The distribution-free persistent E-SR detector improves out-of-sample net P&L over stationary `queue_policy` (`+6.51` vs. `+6.42`, cutting toxic fills by 16.1% from 355 to 298) while respecting the quiet-horizon guard; the exact parametric `belief_pomdp` comparator (`+9.38`) quantifies the remaining headroom for adaptive likelihood-ratio e-processes in Wave 2.
