import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Quote Control, Adverse Selection, Inventory Netting, and E-Process Mixture Power

This module formalizes the exact economic and statistical conditions that break the
**Midpoint Survivor Trap** (where surviving market-midpoint laws force zero-inventory taking
to have strictly negative worst-case expected log growth), together with the exact
adverse-selection, cancel-shield, inventory-netting, and predictable e-process mixture
theorems required across Track C (C2 continuing policies), Track E (fill/calibration laws),
and Track B (maker/RFQ/latency instrumentation).

**Scope boundary:** All theorems are exact finite-state decision-theoretic and probabilistic
identities over declared outcome spaces and surviving hypothesis sets `K`. They neither
modify hard solvency `Γ`, claim live fill rates, nor confer execution authority.

Five core components are proved:

1. **The Midpoint Survivor Trap (`midpoint_survivor_blocks_flat_take` &
   `interior_survivor_blocks_flat_portfolio`):**
   Whenever a surviving law `h_mid ∈ K` prices an instrument strictly inside its displayed
   bid-ask spread (`bid < 𝔼[Y] < ask`), EVERY nonzero zero-inventory liquidity take held to
   settlement has strictly negative expected cash profit and strictly negative expected
   log-growth under `h_mid` (hence `inf_{P ∈ K} g ≤ 0`).

2. **Passive Quoting, Adverse-Selection Covariance, and Small-Size Positive Growth:**
   - `passive_ev_adverse_selection_decomp`: exact identity
     `𝔼[𝟙_φ · (Y - p_q)] = P(φ) · (𝔼[Y] - p_q) + Cov(𝟙_φ, Y)`.
   - `ignoring_adverse_selection_falsely_certifies_quote`: concrete 2-state counterexample
     where naive spread capture is `+1.2¢` yet true EV is `-18.8¢` under toxic fills.
   - `log_one_add_ge_sub_two_sq`: elementary exact bound `u - 2 u² ≤ log (1 + u)` for all
     `u ≥ -1/2`.
   - `small_size_positive_robust_log_growth`: constructive sizing proving that ANY act
     (passive quote + rebate/LIP subsidy, RFQ quote, or coupled trade) whose expected cash
     edge is strictly positive under every surviving law `h ∈ K` (including `h_mid`!) achieves
     strictly positive worst-case log growth `inf_{h ∈ K} 𝔼_h[log(1 + α ΔW / W)] > 0`.
   - `passive_quote_positive_growth_under_midpoint`: explicit threshold combining spread
     capture, maker rebate/LIP subsidy, and adverse selection.

3. **Exact Net Cancel-Shield Counterfactual (`cancel_shield_net_value_decomp` &
   `late_cancel_shield_negative_value_control`):**
   Decomposes `ΔW_shielded - ΔW_unshielded` into avoided toxic sweeps (`Y < p_q`), forfeited
   benign fills (`Y ≥ p_q`), and queue-priority reset cost, with an explicit counterexample
   showing a cancel shield that only cancels slow benign fills destroys value.

4. **Inventory-Netting & Mid-Life Unwind Advantage (`inventory_netting_strictly_improves_log_growth`):**
   Using strict concavity of `log`, proves that shrinking non-degenerate zero-mean warehouse
   inventory `W₀ + X → W₀ + (1 - α) X` strictly increases expected log growth even at zero
   expected cash profit (and even while paying a strictly positive crossing cost up to the
   exact log-concavity gap) — breaking the standalone RFQ Trilemma under `h_mid`.

5. **Predictable E-Process Mixture Power vs. Self-Averaging Zero Power:**
   - `self_averaging_blend_zero_power_control`: testing a 50:50 blend against the per-step
     average of its two rivals produces e-factors identically `1` on every path (zero power).
   - `mixture_eprocess_valid` & `mixture_eprocess_log_growth_dominance`: fixing initial capital
     weights `w_k ≥ 0, ∑ w_k = 1` over cumulative rival e-processes preserves anytime-validity
     (`𝔼_P[E_mix] ≤ 1`) while losing at most the constant `log(1 / w_k)` nats relative to the
     best rival (`log E_mix ≥ log E_k + log w_k`).
   - `mixture_strictly_beats_self_averaging_control`: concrete 2-step binary control giving
     `E_mix = 5/4 > 1` vs. per-step average `1`.
   - `correlated_duplicate_multiplication_violates_eprocess`: multiplying two identical copies
     of a valid e-factor yields `𝔼[E²] = 2 > 1`, refuting ungrouped multiplication across
     correlated legs.
-/

set_option autoImplicit false

namespace SemArb.World.QuoteControl

open scoped BigOperators

/-! ## 1. Finite probability laws and the Midpoint Survivor Trap -/

/-- A finite probability law over outcome space `Ω`. -/
structure ProbLaw (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_one : (∑ ω : Ω, prob ω) = 1

/-- Expectation of `X : Ω → ℝ` under finite probability law `P`. -/
def expect {Ω : Type*} [Fintype Ω] (P : ProbLaw Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P.prob ω * X ω

/-- Covariance `𝔼[X Y] - 𝔼[X] 𝔼[Y]` under finite probability law `P`. -/
def cov {Ω : Type*} [Fintype Ω] (P : ProbLaw Ω) (X Y : Ω → ℝ) : ℝ :=
  expect P (fun ω => X ω * Y ω) - expect P X * expect P Y

theorem expect_const {Ω : Type*} [Fintype Ω] (P : ProbLaw Ω) (c : ℝ) :
    expect P (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, P.sum_one, one_mul]

theorem expect_add {Ω : Type*} [Fintype Ω] (P : ProbLaw Ω) (X Y : Ω → ℝ) :
    expect P (fun ω => X ω + Y ω) = expect P X + expect P Y := by
  unfold expect
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

theorem expect_sub {Ω : Type*} [Fintype Ω] (P : ProbLaw Ω) (X Y : Ω → ℝ) :
    expect P (fun ω => X ω - Y ω) = expect P X - expect P Y := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem expect_const_mul {Ω : Type*} [Fintype Ω] (P : ProbLaw Ω) (c : ℝ) (X : Ω → ℝ) :
    expect P (fun ω => c * X ω) = c * expect P X := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ω _; ring

theorem expect_mono {Ω : Type*} [Fintype Ω] (P : ProbLaw Ω) {X Y : Ω → ℝ}
    (hle : ∀ ω, X ω ≤ Y ω) :
    expect P X ≤ expect P Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (P.nonneg ω)

theorem expect_nonneg {Ω : Type*} [Fintype Ω] (P : ProbLaw Ω) {X : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ X ω) :
    0 ≤ expect P X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (P.nonneg ω) (hnn ω)

/-- Elementary Jensen upper bound on expected log wealth change:
for `W > 0` and any solvent cash change (`W + ΔW ω > 0`), `𝔼[log((W + ΔW) / W)] ≤ 𝔼[ΔW] / W`. -/
theorem expect_log_growth_le_ev_div {Ω : Type*} [Fintype Ω] (P : ProbLaw Ω)
    (W : ℝ) (hW : 0 < W) (dW : Ω → ℝ) (hsolv : ∀ ω, 0 < W + dW ω) :
    expect P (fun ω => Real.log ((W + dW ω) / W)) ≤ expect P dW / W := by
  have hpoint : ∀ ω, Real.log ((W + dW ω) / W) ≤ dW ω / W := by
    intro ω
    have hpos : 0 < (W + dW ω) / W := div_pos (hsolv ω) hW
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hsub : (W + dW ω) / W - 1 = dW ω / W := by
      have hWne : W ≠ 0 := ne_of_gt hW
      field_simp [hWne]
      ring
    linarith
  have hle := expect_mono P hpoint
  have hrhs : expect P (fun ω => dW ω / W) = expect P dW / W := by
    unfold expect
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro ω _; ring
  linarith

/-- Cash PnL of a flat zero-inventory liquidity take of signed size `q` crossing a touch
`[bid, ask]` with nonnegative fees `feeBuy, feeSell`. -/
noncomputable def flatTakePnl (bid ask feeBuy feeSell q : ℝ) (Y : ℝ) : ℝ :=
  if 0 ≤ q then q * (Y - ask) - feeBuy else (-q) * (bid - Y) - feeSell

/-- **The Midpoint Survivor Trap (`midpoint_survivor_blocks_flat_take`):**
If a surviving law `P_mid` has `bid < 𝔼[Y] < ask` (in particular `𝔼[Y] = (bid + ask) / 2`
with `bid < ask`), then EVERY nonzero `Γ`-solvent flat zero-inventory liquidity take `q ≠ 0`
has strictly negative expected cash profit AND strictly negative expected log growth under
`P_mid` (before or after nonnegative fees). -/
theorem midpoint_survivor_blocks_flat_take {Ω : Type*} [Fintype Ω]
    (P_mid : ProbLaw Ω) (Y : Ω → ℝ)
    (bid ask feeBuy feeSell W q : ℝ)
    (hW : 0 < W) (hfb : 0 ≤ feeBuy) (hfs : 0 ≤ feeSell)
    (hbid_lt : bid < expect P_mid Y) (hlt_ask : expect P_mid Y < ask)
    (hq_ne : q ≠ 0)
    (hsolv : ∀ ω, 0 < W + flatTakePnl bid ask feeBuy feeSell q (Y ω)) :
    expect P_mid (fun ω => flatTakePnl bid ask feeBuy feeSell q (Y ω)) < 0 ∧
      expect P_mid (fun ω => Real.log ((W + flatTakePnl bid ask feeBuy feeSell q (Y ω)) / W)) < 0 := by
  have hev_neg : expect P_mid (fun ω => flatTakePnl bid ask feeBuy feeSell q (Y ω)) < 0 := by
    by_cases hq_nn : 0 ≤ q
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq_ne)
      have hfn : (fun ω => flatTakePnl bid ask feeBuy feeSell q (Y ω)) =
          fun ω => q * (Y ω - ask) - feeBuy := by
        funext ω; simp [flatTakePnl, hq_nn]
      rw [hfn, expect_sub, expect_const_mul, expect_sub, expect_const, expect_const]
      nlinarith
    · have hq_neg : q < 0 := lt_of_not_ge hq_nn
      have hfn : (fun ω => flatTakePnl bid ask feeBuy feeSell q (Y ω)) =
          fun ω => (-q) * (bid - Y ω) - feeSell := by
        funext ω; simp [flatTakePnl, hq_nn]
      rw [hfn, expect_sub, expect_const_mul, expect_sub, expect_const, expect_const]
      nlinarith
  have hlog_le := expect_log_growth_le_ev_div P_mid W hW
    (fun ω => flatTakePnl bid ask feeBuy feeSell q (Y ω)) hsolv
  have hdiv_neg : expect P_mid (fun ω => flatTakePnl bid ask feeBuy feeSell q (Y ω)) / W < 0 :=
    div_neg_of_neg_of_pos hev_neg hW
  exact ⟨hev_neg, lt_of_le_of_lt hlog_le hdiv_neg⟩

/-- **Multi-instrument Midpoint Survivor Trap (`interior_survivor_blocks_flat_portfolio`):**
Across an arbitrary finite universe of instruments `I`, if a surviving law `P₀` prices every
instrument strictly inside its touch (`bid i < 𝔼_{P₀}[Y i] < ask i`), then EVERY nonzero
`Γ`-solvent flat liquidity-taking portfolio `q : I → ℝ` has strictly negative expected log
growth under `P₀`. -/
theorem interior_survivor_blocks_flat_portfolio {Ω I : Type*} [Fintype Ω] [Fintype I]
    (P₀ : ProbLaw Ω) (Y : I → Ω → ℝ)
    (bid ask feeBuy feeSell q : I → ℝ) (W : ℝ)
    (hW : 0 < W)
    (hfb : ∀ i, 0 ≤ feeBuy i) (hfs : ∀ i, 0 ≤ feeSell i)
    (hbid : ∀ i, bid i < expect P₀ (Y i))
    (hask : ∀ i, expect P₀ (Y i) < ask i)
    (hactive : ∃ i₀ : I, q i₀ ≠ 0)
    (hsolv : ∀ ω, 0 < W + ∑ i : I, flatTakePnl (bid i) (ask i) (feeBuy i) (feeSell i) (q i) (Y i ω)) :
    expect P₀ (fun ω =>
      Real.log ((W + ∑ i : I, flatTakePnl (bid i) (ask i) (feeBuy i) (feeSell i) (q i) (Y i ω)) / W)) < 0 := by
  classical
  let totalPnl : Ω → ℝ := fun ω =>
    ∑ i : I, flatTakePnl (bid i) (ask i) (feeBuy i) (feeSell i) (q i) (Y i ω)
  have hswap : expect P₀ totalPnl =
      ∑ i : I, expect P₀ (fun ω => flatTakePnl (bid i) (ask i) (feeBuy i) (feeSell i) (q i) (Y i ω)) := by
    unfold expect totalPnl
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hle_zero : ∀ i : I,
      expect P₀ (fun ω => flatTakePnl (bid i) (ask i) (feeBuy i) (feeSell i) (q i) (Y i ω)) ≤ 0 := by
    intro i
    by_cases hqi : 0 ≤ q i
    · have hfn : (fun ω => flatTakePnl (bid i) (ask i) (feeBuy i) (feeSell i) (q i) (Y i ω)) =
          fun ω => q i * (Y i ω - ask i) - feeBuy i := by
        funext ω; simp [flatTakePnl, hqi]
      rw [hfn, expect_sub, expect_const_mul, expect_sub, expect_const, expect_const]
      nlinarith [hask i, hfb i]
    · have hfn : (fun ω => flatTakePnl (bid i) (ask i) (feeBuy i) (feeSell i) (q i) (Y i ω)) =
          fun ω => (-q i) * (bid i - Y i ω) - feeSell i := by
        funext ω; simp [flatTakePnl, hqi]
      rw [hfn, expect_sub, expect_const_mul, expect_sub, expect_const, expect_const]
      nlinarith [hbid i, hfs i]
  obtain ⟨i₀, hq₀⟩ := hactive
  have hlt_zero : expect P₀ (fun ω =>
      flatTakePnl (bid i₀) (ask i₀) (feeBuy i₀) (feeSell i₀) (q i₀) (Y i₀ ω)) < 0 := by
    by_cases hqi : 0 ≤ q i₀
    · have hqpos : 0 < q i₀ := lt_of_le_of_ne hqi (Ne.symm hq₀)
      have hfn : (fun ω => flatTakePnl (bid i₀) (ask i₀) (feeBuy i₀) (feeSell i₀) (q i₀) (Y i₀ ω)) =
          fun ω => q i₀ * (Y i₀ ω - ask i₀) - feeBuy i₀ := by
        funext ω; simp [flatTakePnl, hqi]
      rw [hfn, expect_sub, expect_const_mul, expect_sub, expect_const, expect_const]
      nlinarith [hask i₀, hfb i₀]
    · have hqneg : q i₀ < 0 := lt_of_not_ge hqi
      have hfn : (fun ω => flatTakePnl (bid i₀) (ask i₀) (feeBuy i₀) (feeSell i₀) (q i₀) (Y i₀ ω)) =
          fun ω => (-q i₀) * (bid i₀ - Y i₀ ω) - feeSell i₀ := by
        funext ω; simp [flatTakePnl, hqi]
      rw [hfn, expect_sub, expect_const_mul, expect_sub, expect_const, expect_const]
      nlinarith [hbid i₀, hfs i₀]
  have hsum_neg : expect P₀ totalPnl < 0 := by
    rw [hswap]
    have hsplit : (∑ i : I, expect P₀ (fun ω =>
        flatTakePnl (bid i) (ask i) (feeBuy i) (feeSell i) (q i) (Y i ω))) =
        expect P₀ (fun ω => flatTakePnl (bid i₀) (ask i₀) (feeBuy i₀) (feeSell i₀) (q i₀) (Y i₀ ω)) +
        ∑ i ∈ Finset.univ.erase i₀, expect P₀ (fun ω =>
          flatTakePnl (bid i) (ask i) (feeBuy i) (feeSell i) (q i) (Y i ω)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    rw [hsplit]
    have hrest : (∑ i ∈ Finset.univ.erase i₀, expect P₀ (fun ω =>
        flatTakePnl (bid i) (ask i) (feeBuy i) (feeSell i) (q i) (Y i ω))) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hle_zero i
    linarith
  have hlog := expect_log_growth_le_ev_div P₀ W hW totalPnl hsolv
  exact lt_of_le_of_lt hlog (div_neg_of_neg_of_pos hsum_neg hW)

/-! ## 2. Passive quoting, adverse-selection covariance, and constructive positive growth -/

/-- Indicator function `1` if `b = true`, `0` otherwise. -/
def indBool (b : Bool) : ℝ := if b then 1 else 0

/-- **Exact Adverse-Selection Covariance Decomposition (`passive_ev_adverse_selection_decomp`):**
For ANY passive buy quote at price `p_q` with fill event `filled : Ω → Bool` and terminal/mark
payoff `Y : Ω → ℝ`:
  `𝔼[𝟙_filled · (Y - p_q)] = P(filled) · (𝔼[Y] - p_q) + Cov(𝟙_filled, Y)`.
Negative `Cov(𝟙_filled, Y)` is the exact toxic adverse-selection drag. -/
theorem passive_ev_adverse_selection_decomp {Ω : Type*} [Fintype Ω]
    (P : ProbLaw Ω) (filled : Ω → Bool) (Y : Ω → ℝ) (p_q : ℝ) :
    expect P (fun ω => indBool (filled ω) * (Y ω - p_q)) =
      expect P (fun ω => indBool (filled ω)) * (expect P Y - p_q) +
        cov P (fun ω => indBool (filled ω)) Y := by
  unfold cov
  have hsplit : (fun ω => indBool (filled ω) * (Y ω - p_q)) =
      fun ω => indBool (filled ω) * Y ω - p_q * indBool (filled ω) := by
    funext ω; ring
  rw [hsplit, expect_sub, expect_const_mul]
  ring

/-- **Symmetric passive sell quote adverse-selection decomposition:**
For a passive ask at price `p_q`:
  `𝔼[𝟙_filled · (p_q - Y)] = P(filled) · (p_q - 𝔼[Y]) - Cov(𝟙_filled, Y)`.
Positive `Cov(𝟙_filled, Y)` (getting lifted when `Y` is high) is toxic adverse selection. -/
theorem passive_sell_ev_adverse_selection_decomp {Ω : Type*} [Fintype Ω]
    (P : ProbLaw Ω) (filled : Ω → Bool) (Y : Ω → ℝ) (p_q : ℝ) :
    expect P (fun ω => indBool (filled ω) * (p_q - Y ω)) =
      expect P (fun ω => indBool (filled ω)) * (p_q - expect P Y) -
        cov P (fun ω => indBool (filled ω)) Y := by
  have hneg : (fun ω => indBool (filled ω) * (p_q - Y ω)) =
      fun ω => -(indBool (filled ω) * (Y ω - p_q)) := by
    funext ω; ring
  have hlin : expect P (fun ω => -(indBool (filled ω) * (Y ω - p_q))) =
      -expect P (fun ω => indBool (filled ω) * (Y ω - p_q)) := by
    have h1 : (fun ω => -(indBool (filled ω) * (Y ω - p_q))) =
        fun ω => (-1 : ℝ) * (indBool (filled ω) * (Y ω - p_q)) := by
      funext ω; ring
    rw [h1, expect_const_mul]; ring
  rw [hneg, hlin, passive_ev_adverse_selection_decomp]
  ring

/-- **Adverse-selection necessity counterexample (`ignoring_adverse_selection_falsely_certifies_quote`):**
Under `mid = 1/2` (`P(Y = 1) = P(Y = 0) = 1/2`), a passive buy quote at `p_q = 48/100`
(`+2¢` half-spread capture!) filled with probability `1` when `Y = 0` and `1/5` when `Y = 1`:
- Naive unconditional spread capture `P(fill) · (𝔼[Y] - p_q) = (3/5) · (2/100) = +12/1000 > 0`.
- Exact covariance `Cov(𝟙_fill, Y) = -1/5 = -200/1000`.
- True expected PnL = `-188/1000 < 0`! -/
theorem ignoring_adverse_selection_falsely_certifies_quote :
    let P : ProbLaw (Fin 4) :=
      { prob := fun ω => match ω.val with
          | 0 => (1 : ℝ) / 2       -- Y = 0, filled = true
          | 1 => 0                  -- Y = 0, filled = false
          | 2 => (1 : ℝ) / 10      -- Y = 1, filled = true
          | _ => (2 : ℝ) / 5       -- Y = 1, filled = false
        nonneg := fun ω => by fin_cases ω <;> norm_num
        sum_one := by simp [Fin.sum_univ_four]; norm_num }
    let Y : Fin 4 → ℝ := fun ω => if ω.val < 2 then 0 else 1
    let filled : Fin 4 → Bool := fun ω => decide (ω.val = 0 ∨ ω.val = 2)
    let p_q : ℝ := (48 : ℝ) / 100
    expect P Y = (1 : ℝ) / 2 ∧
      expect P (fun ω => indBool (filled ω)) * (expect P Y - p_q) = (12 : ℝ) / 1000 ∧
      cov P (fun ω => indBool (filled ω)) Y = -(200 : ℝ) / 1000 ∧
      expect P (fun ω => indBool (filled ω) * (Y ω - p_q)) = -(188 : ℝ) / 1000 := by
  intro P Y filled p_q
  have hEY : expect P Y = (1 : ℝ) / 2 := by
    unfold expect; simp [Fin.sum_univ_four, P, Y]; norm_num
  have hEF : expect P (fun ω => indBool (filled ω)) = (3 : ℝ) / 5 := by
    unfold expect; simp [Fin.sum_univ_four, P, filled, indBool]; norm_num
  have hEFY : expect P (fun ω => indBool (filled ω) * Y ω) = (1 : ℝ) / 10 := by
    unfold expect; simp [Fin.sum_univ_four, P, filled, Y, indBool]
  have hcov : cov P (fun ω => indBool (filled ω)) Y = -(200 : ℝ) / 1000 := by
    unfold cov; rw [hEFY, hEF, hEY]; norm_num
  have hpnl : expect P (fun ω => indBool (filled ω) * (Y ω - p_q)) = -(188 : ℝ) / 1000 := by
    rw [passive_ev_adverse_selection_decomp, hEF, hEY, hcov]; dsimp only [p_q]; norm_num
  refine ⟨hEY, ?_, hcov, hpnl⟩
  rw [hEF, hEY]; dsimp only [p_q]; norm_num

/-- **Elementary quadratic log lower bound (`log_one_add_ge_sub_two_sq`):**
For EVERY `u ≥ -1/2`, `u - 2 * u² ≤ log (1 + u)`. Proved in 4 lines from
`Real.log_le_sub_one_of_pos`. -/
theorem log_one_add_ge_sub_two_sq {u : ℝ} (hu : -(1 : ℝ) / 2 ≤ u) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hinv_pos : 0 < (1 + u)⁻¹ := inv_pos.mpr h1u
  have hlog_inv := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog_inv
  have hlow : u / (1 + u) ≤ Real.log (1 + u) := by
    have hEq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      have hne : 1 + u ≠ 0 := ne_of_gt h1u
      field_simp [hne]; ring
    linarith
  have hquad : u - 2 * u ^ 2 ≤ u / (1 + u) := by
    rw [le_div_iff₀ h1u]
    have hfactor : u - (u - 2 * u ^ 2) * (1 + u) = u ^ 2 * (1 + 2 * u) := by ring
    have hnn : 0 ≤ u ^ 2 * (1 + 2 * u) := mul_nonneg (sq_nonneg u) (by linarith)
    linarith
  exact le_trans hquad hlow

/-- **Constructive Positive Robust Log-Growth Sizing (`small_size_positive_robust_log_growth`):**
For ANY surviving law family `K : Fin H → ProbLaw Ω` and ANY bounded unit-scale act `dW : Ω → ℝ`
(`|dW ω| ≤ M`, `M > 0`) whose expected PnL is bounded below by `μ_min > 0` under EVERY surviving
law `h ∈ K`, choosing size `α = min (W / (2 * M)) (W * μ_min / (4 * M²))` guarantees:
1. `0 < α` and hard solvency `W / 2 ≤ W + α * dW ω` in EVERY world `ω : Ω` (including zero-mass
   worlds in `Γ`);
2. strictly positive expected log growth under EVERY surviving law `h ∈ K`:
   `α * μ_min / (2 * W) ≤ 𝔼_h[log((W + α * dW) / W)]` (strictly `> 0`)! -/
theorem small_size_positive_robust_log_growth {Ω : Type*} [Fintype Ω] {H : ℕ}
    (K : Fin H → ProbLaw Ω) (W M μ_min : ℝ) (dW : Ω → ℝ)
    (hW : 0 < W) (hM : 0 < M) (hμ : 0 < μ_min)
    (hbound : ∀ ω, |dW ω| ≤ M)
    (hev : ∀ h : Fin H, μ_min ≤ expect (K h) dW) :
    let α : ℝ := min (W / (2 * M)) (W * μ_min / (4 * M ^ 2))
    0 < α ∧
      (∀ ω, W / 2 ≤ W + α * dW ω) ∧
      (∀ h : Fin H, 0 < expect (K h) (fun ω => Real.log ((W + α * dW ω) / W))) := by
  intro α
  have hα_pos : 0 < α := lt_min (div_pos hW (by linarith)) (div_pos (mul_pos hW hμ) (by positivity))
  have hα_le1 : α ≤ W / (2 * M) := min_le_left _ _
  have hα_le2 : α ≤ W * μ_min / (4 * M ^ 2) := min_le_right _ _
  have hsolv : ∀ ω, W / 2 ≤ W + α * dW ω := by
    intro ω
    have hneg : -M ≤ dW ω := neg_le_of_abs_le (hbound ω)
    have hprod : α * M ≤ W / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hα_le1 (le_of_lt hM)
      have hMne : M ≠ 0 := ne_of_gt hM
      have hEq : W / (2 * M) * M = W / 2 := by field_simp [hMne]
      linarith
    have hmul : α * (-M) ≤ α * dW ω := mul_le_mul_of_nonneg_left hneg (le_of_lt hα_pos)
    linarith
  refine ⟨hα_pos, hsolv, ?_⟩
  intro h
  have hpoint : ∀ ω,
      α * dW ω / W - 2 * (α * M / W) ^ 2 ≤ Real.log ((W + α * dW ω) / W) := by
    intro ω
    let u : ℝ := α * dW ω / W
    have hu_ge : -(1 : ℝ) / 2 ≤ u := by
      dsimp only [u]
      rw [le_div_iff₀ hW]
      have hs := hsolv ω
      linarith
    have hlog := log_one_add_ge_sub_two_sq hu_ge
    have h1u : 1 + u = (W + α * dW ω) / W := by
      dsimp only [u]
      have hWne : W ≠ 0 := ne_of_gt hW
      field_simp [hWne]
    rw [h1u] at hlog
    have hsq_le : u ^ 2 ≤ (α * M / W) ^ 2 := by
      have habs : |u| ≤ α * M / W := by
        dsimp only [u]
        rw [abs_div, abs_mul, abs_of_pos hα_pos, abs_of_pos hW]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound ω) (le_of_lt hα_pos))
          (le_of_lt hW)
      have hnn : 0 ≤ α * M / W := div_nonneg (mul_nonneg (le_of_lt hα_pos) (le_of_lt hM)) (le_of_lt hW)
      nlinarith [sq_abs u, abs_nonneg u]
    linarith
  have hexp_le := expect_mono (K h) hpoint
  have hlhs_eq : expect (K h) (fun ω => α * dW ω / W - 2 * (α * M / W) ^ 2) =
      α * expect (K h) dW / W - 2 * (α * M / W) ^ 2 := by
    rw [expect_sub, expect_const]
    have hlin : (fun ω => α * dW ω / W) = fun ω => (α / W) * dW ω := by
      funext ω; ring
    rw [hlin, expect_const_mul]; ring
  rw [hlhs_eq] at hexp_le
  have hterm1 : α * μ_min / W ≤ α * expect (K h) dW / W :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hev h) (le_of_lt hα_pos)) (le_of_lt hW)
  have hterm2 : 2 * (α * M / W) ^ 2 ≤ α * μ_min / (2 * W) := by
    have hWne : W ≠ 0 := ne_of_gt hW
    have hMne : M ≠ 0 := ne_of_gt hM
    have h4 : α * (4 * M ^ 2) ≤ W * μ_min := by
      have hmul := mul_le_mul_of_nonneg_right hα_le2 (by positivity : (0 : ℝ) ≤ 4 * M ^ 2)
      have hEq : W * μ_min / (4 * M ^ 2) * (4 * M ^ 2) = W * μ_min := by field_simp [hMne]
      linarith
    have hscale := mul_le_mul_of_nonneg_left h4 (le_of_lt hα_pos)
    have hdiv := div_le_div_of_nonneg_right hscale (by positivity : (0 : ℝ) ≤ 2 * W ^ 2)
    have hL : α * (α * (4 * M ^ 2)) / (2 * W ^ 2) = 2 * (α * M / W) ^ 2 := by
      field_simp [hWne]; ring
    have hR : α * (W * μ_min) / (2 * W ^ 2) = α * μ_min / (2 * W) := by
      field_simp [hWne]
    linarith
  have hhalf : α * μ_min / W - α * μ_min / (2 * W) = α * μ_min / (2 * W) := by ring
  have hpos_margin : 0 < α * μ_min / (2 * W) := div_pos (mul_pos hα_pos hμ) (by linarith)
  linarith

/-- **Passive Quote + Subsidy Clears the Midpoint Survivor Trap
(`passive_quote_positive_growth_under_midpoint`):**
Even when `h_mid` is inside the surviving set `K`, a passive buy quote at price `p_q` with
resting/maker subsidy `sub ω` (`dW ω = 𝟙_filled · (Y ω - p_q) + sub ω`, bounded `|dW ω| ≤ M`)
achieves strictly positive worst-case expected log growth across ALL `h ∈ K` whenever for
every surviving law `h ∈ K`:
  `P_h(filled) · (𝔼_h[Y] - p_q) + Cov_h(𝟙_filled, Y) + 𝔼_h[sub] ≥ μ_min > 0`. -/
theorem passive_quote_positive_growth_under_midpoint {Ω : Type*} [Fintype Ω] {H : ℕ}
    (K : Fin H → ProbLaw Ω) (filled : Ω → Bool) (Y sub : Ω → ℝ)
    (p_q W M μ_min : ℝ)
    (hW : 0 < W) (hM : 0 < M) (hμ : 0 < μ_min)
    (hbound : ∀ ω, |indBool (filled ω) * (Y ω - p_q) + sub ω| ≤ M)
    (hedge : ∀ h : Fin H,
      μ_min ≤ expect (K h) (fun ω => indBool (filled ω)) * (expect (K h) Y - p_q) +
        cov (K h) (fun ω => indBool (filled ω)) Y + expect (K h) sub) :
    let dW : Ω → ℝ := fun ω => indBool (filled ω) * (Y ω - p_q) + sub ω
    let α : ℝ := min (W / (2 * M)) (W * μ_min / (4 * M ^ 2))
    0 < α ∧
      (∀ ω, W / 2 ≤ W + α * dW ω) ∧
      (∀ h : Fin H, 0 < expect (K h) (fun ω => Real.log ((W + α * dW ω) / W))) := by
  intro dW
  have hev : ∀ h : Fin H, μ_min ≤ expect (K h) dW := by
    intro h
    dsimp only [dW]
    rw [expect_add, passive_ev_adverse_selection_decomp]
    exact hedge h
  exact small_size_positive_robust_log_growth K W M μ_min dW hW hM hμ hbound hev

/-! ## 3. Exact Net Cancel-Shield Counterfactual -/

/-- **Exact Net Cancel-Shield Decomposition (`cancel_shield_net_value_decomp`):**
Comparing a shielded passive buy quote (`filled_sh = filled₀ ∧ ¬ canceled`) with queue-priority
reset cost `resetCost : Ω → ℝ` against the unshielded resting quote `filled₀`:
  `𝔼[ΔW_sh - ΔW_unsh] = 𝔼[avoidedToxic] - 𝔼[forfeitedBenign] - 𝔼[resetCost]`,
where avoided toxic fills have `Y < p_q` (saving `p_q - Y > 0`) and forfeited benign fills have
`Y ≥ p_q` (giving up `Y - p_q ≥ 0`). -/
theorem cancel_shield_net_value_decomp {Ω : Type*} [Fintype Ω]
    (P : ProbLaw Ω) (filled₀ canceled : Ω → Bool) (Y resetCost : Ω → ℝ) (p_q : ℝ) :
    let unsh : Ω → ℝ := fun ω => indBool (filled₀ ω) * (Y ω - p_q)
    let sh : Ω → ℝ := fun ω => indBool (filled₀ ω && !canceled ω) * (Y ω - p_q) - resetCost ω
    let avoidedToxic : Ω → ℝ := fun ω =>
      if filled₀ ω = true ∧ canceled ω = true ∧ Y ω < p_q then p_q - Y ω else 0
    let forfeitedBenign : Ω → ℝ := fun ω =>
      if filled₀ ω = true ∧ canceled ω = true ∧ p_q ≤ Y ω then Y ω - p_q else 0
    expect P (fun ω => sh ω - unsh ω) =
      expect P avoidedToxic - expect P forfeitedBenign - expect P resetCost := by
  intro unsh sh avoidedToxic forfeitedBenign
  have hpt : ∀ ω : Ω, sh ω - unsh ω = avoidedToxic ω - forfeitedBenign ω - resetCost ω := by
    intro ω
    dsimp only [unsh, sh, avoidedToxic, forfeitedBenign, indBool]
    cases hf : filled₀ ω <;> cases hc : canceled ω <;> simp
    by_cases hlt : Y ω < p_q
    · have hnot : ¬ p_q ≤ Y ω := not_le_of_gt hlt
      simp [hlt, hnot]; ring
    · have hge : p_q ≤ Y ω := le_of_not_gt hlt
      simp [hlt, hge]; ring
  have hfun : (fun ω => sh ω - unsh ω) = fun ω => avoidedToxic ω - forfeitedBenign ω - resetCost ω :=
    funext hpt
  rw [hfun, expect_sub, expect_sub]

/-- **Cancel-latency erosion counterexample (`late_cancel_shield_negative_value_control`):**
If cancel latency is too slow to beat toxic sweeps (`canceled = false` when `Y = 0`) while still
canceling benign uninformed fills (`canceled = true` when `Y = 1`), the cancel shield has
strictly negative net value (`-26/100 < 0` on `p_q = 48/100`) — proving that raw post-shock
price move alone cannot certify cancel-shield value without latency-conditioned race outcomes. -/
theorem late_cancel_shield_negative_value_control :
    let P : ProbLaw (Fin 2) :=
      { prob := fun _ => (1 : ℝ) / 2
        nonneg := fun _ => by norm_num
        sum_one := by simp }
    let Y : Fin 2 → ℝ := fun ω => if ω.val = 0 then 0 else 1
    let filled₀ : Fin 2 → Bool := fun _ => true
    let canceled : Fin 2 → Bool := fun ω => decide (ω.val = 1)
    let p_q : ℝ := (48 : ℝ) / 100
    let unsh : Fin 2 → ℝ := fun ω => indBool (filled₀ ω) * (Y ω - p_q)
    let sh : Fin 2 → ℝ := fun ω => indBool (filled₀ ω && !canceled ω) * (Y ω - p_q)
    expect P (fun ω => sh ω - unsh ω) = -(26 : ℝ) / 100 := by
  intro P Y filled₀ canceled p_q unsh sh
  unfold expect
  simp [Fin.sum_univ_two, P, Y, filled₀, canceled, p_q, unsh, sh, indBool]
  norm_num

/-! ## 4. Inventory-netting & mid-life unwind advantage under surviving midpoint -/

/-- Strict log upper bound: for `x > 0` and `x ≠ 1`, `log x < x - 1`. -/
theorem log_lt_sub_one_of_pos_of_ne_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    Real.log x < x - 1 := by
  have hlt := Real.add_one_lt_exp (show Real.log x ≠ 0 by
    intro h0
    exact hne (by rw [← Real.exp_log hx, h0, Real.exp_zero]))
  rw [Real.exp_log hx] at hlt
  linarith

/-- **Inventory-Netting Strictly Improves Log Growth Even at Zero Expected Edge
(`inventory_netting_strictly_improves_log_growth`):**
Suppose the desk holds non-degenerate zero-mean warehouse inventory `X : Ω → ℝ`
(`𝔼_P[X] = 0`, `∃ ω₀, P ω₀ > 0 ∧ X ω₀ ≠ 0`, solvent `W₀ + X ω > 0`).
Shrinking inventory by any fraction `0 < α < 1` (`W₀ + X ↦ W₀ + (1 - α) X`) strictly increases
expected log wealth:
  `𝔼_P[log(W₀ + X)] < 𝔼_P[log(W₀ + (1 - α) X)]`,
and therefore tolerates a strictly positive crossing/concession cost `c > 0` while STILL
achieving strictly positive log growth relative to holding `X` — breaking the standalone RFQ
Trilemma even under `h_mid`. -/
theorem inventory_netting_strictly_improves_log_growth {Ω : Type*} [Fintype Ω]
    (P : ProbLaw Ω) (W₀ α : ℝ) (X : Ω → ℝ)
    (hW₀ : 0 < W₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hsolv : ∀ ω, 0 < W₀ + X ω)
    (hmean : expect P X = 0)
    (hnondeg : ∃ ω₀ : Ω, 0 < P.prob ω₀ ∧ X ω₀ ≠ 0) :
    expect P (fun ω => Real.log (W₀ + X ω)) <
      expect P (fun ω => Real.log (W₀ + (1 - α) * X ω)) := by
  -- Step 1: By strict log-inequality, `𝔼[log((W₀ + X) / W₀)] < 0`, so `𝔼[log(W₀ + X)] < log W₀`.
  have hstrict_jensen : expect P (fun ω => Real.log (W₀ + X ω)) < Real.log W₀ := by
    have hle : ∀ ω : Ω, P.prob ω * Real.log ((W₀ + X ω) / W₀) ≤ P.prob ω * (X ω / W₀) := by
      intro ω
      have hpos : 0 < (W₀ + X ω) / W₀ := div_pos (hsolv ω) hW₀
      have h1 := Real.log_le_sub_one_of_pos hpos
      have hEq : (W₀ + X ω) / W₀ - 1 = X ω / W₀ := by
        have hne : W₀ ≠ 0 := ne_of_gt hW₀
        field_simp [hne]; ring
      exact mul_le_mul_of_nonneg_left (by linarith) (P.nonneg ω)
    obtain ⟨ω₀, hP₀, hX₀⟩ := hnondeg
    have hlt_pt : P.prob ω₀ * Real.log ((W₀ + X ω₀) / W₀) < P.prob ω₀ * (X ω₀ / W₀) := by
      have hpos : 0 < (W₀ + X ω₀) / W₀ := div_pos (hsolv ω₀) hW₀
      have hne1 : (W₀ + X ω₀) / W₀ ≠ 1 := by
        intro h1
        have hWne : W₀ ≠ 0 := ne_of_gt hW₀
        have hEq : W₀ + X ω₀ = W₀ := by
          have := (div_eq_one_iff_eq hWne).mp h1
          exact this
        exact hX₀ (by linarith)
      have h1 := log_lt_sub_one_of_pos_of_ne_one hpos hne1
      have hEq : (W₀ + X ω₀) / W₀ - 1 = X ω₀ / W₀ := by
        have hne : W₀ ≠ 0 := ne_of_gt hW₀
        field_simp [hne]; ring
      exact mul_lt_mul_of_pos_left (by linarith) hP₀
    have hsum_lt : expect P (fun ω => Real.log ((W₀ + X ω) / W₀)) < expect P (fun ω => X ω / W₀) :=
      Finset.sum_lt_sum (fun ω _ => hle ω) ⟨ω₀, Finset.mem_univ ω₀, hlt_pt⟩
    have hzero : expect P (fun ω => X ω / W₀) = 0 := by
      have h1 : (fun ω => X ω / W₀) = fun ω => (1 / W₀) * X ω := by funext ω; ring
      rw [h1, expect_const_mul, hmean, mul_zero]
    have hdiff : expect P (fun ω => Real.log ((W₀ + X ω) / W₀)) =
        expect P (fun ω => Real.log (W₀ + X ω)) - Real.log W₀ := by
      have hpt : (fun ω => Real.log ((W₀ + X ω) / W₀)) =
          fun ω => Real.log (W₀ + X ω) - Real.log W₀ := by
        funext ω; exact Real.log_div (ne_of_gt (hsolv ω)) (ne_of_gt hW₀)
      rw [hpt, expect_sub, expect_const]
    linarith
  -- Step 2: Pointwise concavity of `log`: `(1 - α) log(W₀ + X) + α log W₀ ≤ log(W₀ + (1 - α) X)`.
  have hconc : ∀ ω : Ω,
      (1 - α) * Real.log (W₀ + X ω) + α * Real.log W₀ ≤ Real.log (W₀ + (1 - α) * X ω) := by
    intro ω
    have hmix_pos : 0 < W₀ + (1 - α) * X ω := by
      have hEq : W₀ + (1 - α) * X ω = (1 - α) * (W₀ + X ω) + α * W₀ := by ring
      rw [hEq]
      have h1 : 0 < (1 - α) * (W₀ + X ω) := mul_pos (by linarith) (hsolv ω)
      have h2 : 0 < α * W₀ := mul_pos hα0 hW₀
      linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hsolv ω) hmix_pos)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hW₀ hmix_pos)
    rw [Real.log_div (ne_of_gt (hsolv ω)) (ne_of_gt hmix_pos)] at h1
    rw [Real.log_div (ne_of_gt hW₀) (ne_of_gt hmix_pos)] at h2
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - α))
      (mul_le_mul_of_nonneg_left h2 (le_of_lt hα0))
    have hsum_one :
        (1 - α) * ((W₀ + X ω) / (W₀ + (1 - α) * X ω) - 1) +
        α * (W₀ / (W₀ + (1 - α) * X ω) - 1) = 0 := by
      have hne : W₀ + (1 - α) * X ω ≠ 0 := ne_of_gt hmix_pos
      field_simp [hne]; ring
    linarith
  have hexp_conc : (1 - α) * expect P (fun ω => Real.log (W₀ + X ω)) + α * Real.log W₀ ≤
      expect P (fun ω => Real.log (W₀ + (1 - α) * X ω)) := by
    have hle := expect_mono P hconc
    rw [expect_add, expect_const_mul, expect_const] at hle
    exact hle
  nlinarith

/-- **Constructive positive concession room for inventory netting
(`exists_positive_concession_for_inventory_netting`):**
Given non-degenerate zero-mean warehouse inventory `X` (`𝔼[X] = 0`) and shrink fraction
`0 < α < 1` with positive wealth floor `0 < m_min ≤ W₀ + (1 - α) X ω`, there exists an
explicit **strictly positive** crossing/concession cost `c > 0` (`c = m_min * (1 - exp(-gap / 2))`)
such that shrinking inventory while PAYING `c > 0` remains solvent in every world AND still
strictly improves expected log wealth over holding `X`! -/
theorem exists_positive_concession_for_inventory_netting {Ω : Type*} [Fintype Ω]
    (P : ProbLaw Ω) (W₀ α m_min : ℝ) (X : Ω → ℝ)
    (hW₀ : 0 < W₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hsolv : ∀ ω, 0 < W₀ + X ω)
    (hmean : expect P X = 0)
    (hnondeg : ∃ ω₀ : Ω, 0 < P.prob ω₀ ∧ X ω₀ ≠ 0)
    (hm_pos : 0 < m_min) (hm_le : ∀ ω, m_min ≤ W₀ + (1 - α) * X ω) :
    ∃ c : ℝ, 0 < c ∧
      (∀ ω, 0 < W₀ + (1 - α) * X ω - c) ∧
      expect P (fun ω => Real.log (W₀ + X ω)) <
        expect P (fun ω => Real.log (W₀ + (1 - α) * X ω - c)) := by
  have hgain := inventory_netting_strictly_improves_log_growth P W₀ α X
    hW₀ hα0 hα1 hsolv hmean hnondeg
  let gap : ℝ := expect P (fun ω => Real.log (W₀ + (1 - α) * X ω)) -
    expect P (fun ω => Real.log (W₀ + X ω))
  have hgap_pos : 0 < gap := sub_pos.mpr hgain
  let e : ℝ := Real.exp (-gap / 2)
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt1 : e < 1 := by
    dsimp only [e]
    rw [Real.exp_lt_one_iff]
    linarith
  let c : ℝ := m_min * (1 - e)
  have hc_pos : 0 < c := mul_pos hm_pos (sub_pos.mpr he_lt1)
  have hc_lt_m : c < m_min := by
    dsimp only [c]; nlinarith
  have hsolv_c : ∀ ω, 0 < W₀ + (1 - α) * X ω - c := fun ω => by linarith [hm_le ω]
  refine ⟨c, hc_pos, hsolv_c, ?_⟩
  have hpt : ∀ ω : Ω,
      Real.log (W₀ + (1 - α) * X ω) + (-gap / 2) ≤
        Real.log (W₀ + (1 - α) * X ω - c) := by
    intro ω
    have hmw_pos : 0 < W₀ + (1 - α) * X ω := lt_of_lt_of_le hm_pos (hm_le ω)
    have hlog_e : Real.log e = -gap / 2 := Real.log_exp (-gap / 2)
    rw [← hlog_e, ← Real.log_mul (ne_of_gt hmw_pos) (ne_of_gt he_pos)]
    apply Real.log_le_log (mul_pos hmw_pos he_pos)
    have hmul : (W₀ + (1 - α) * X ω) * (1 - e) ≥ m_min * (1 - e) :=
      mul_le_mul_of_nonneg_right (hm_le ω) (sub_nonneg.mpr (le_of_lt he_lt1))
    dsimp only [c]
    linarith
  have hle := expect_mono P hpt
  rw [expect_add, expect_const] at hle
  dsimp only [gap] at hle
  linarith

/-! ## 5. Predictable E-Process Mixture Power vs. Self-Averaging Zero Power -/

/-- **Self-averaging zero-power control (`self_averaging_blend_zero_power_control`):**
Testing a 50:50 blend `p_blend = (p₁ + p₂) / 2` against the per-step average of its two rivals
produces an e-factor identically equal to `1` on EVERY outcome (zero rejection power forever,
reproducing `delta` `#435`). -/
theorem self_averaging_blend_zero_power_control {Ω : Type*}
    (p₁ p₂ : Ω → ℝ) (hpos : ∀ ω, 0 < (p₁ ω + p₂ ω) / 2) (ω : Ω) :
    ((p₁ ω + p₂ ω) / 2) / ((p₁ ω + p₂ ω) / 2) = 1 :=
  div_self (ne_of_gt (hpos ω))

/-- **Predictable Convex Mixture of Cumulative E-Processes (`mixture_eprocess_valid_and_dominant`):**
Given `K` valid e-processes `E k : Ω → ℝ` under null `P` (`E k ω ≥ 0`, `𝔼_P[E k] ≤ 1`) and
fixed initial capital weights `w : Fin K → ℝ` (`w k ≥ 0`, `∑ k, w k = 1`), the wealth mixture
`E_mix ω = ∑ k, w k * E k ω`:
1. Is nonnegative (`0 ≤ E_mix ω`) and satisfies the anytime-valid expectation bound
   `𝔼_P[E_mix] ≤ 1`;
2. Pathwise dominates EVERY constituent rival up to the fixed constant additive log-regret
   `log (w k)`: for every `k` with `w k > 0` and every outcome `ω` with `E k ω > 0`,
   `log (E k ω) + log (w k) ≤ log (E_mix ω)`. -/
theorem mixture_eprocess_valid_and_dominant {Ω : Type*} [Fintype Ω] {K : ℕ}
    (P : ProbLaw Ω) (w : Fin K → ℝ) (E : Fin K → Ω → ℝ)
    (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : (∑ k : Fin K, w k) = 1)
    (hE_nn : ∀ k ω, 0 ≤ E k ω)
    (hE_valid : ∀ k, expect P (E k) ≤ 1) :
    let E_mix : Ω → ℝ := fun ω => ∑ k : Fin K, w k * E k ω
    (∀ ω, 0 ≤ E_mix ω) ∧
      expect P E_mix ≤ 1 ∧
      (∀ (k : Fin K) (ω : Ω), 0 < w k → 0 < E k ω →
        Real.log (E k ω) + Real.log (w k) ≤ Real.log (E_mix ω)) := by
  intro E_mix
  have hnn : ∀ ω, 0 ≤ E_mix ω := fun ω =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hw_nn k) (hE_nn k ω)
  have hvalid : expect P E_mix ≤ 1 := by
    have hswap : expect P E_mix = ∑ k : Fin K, w k * expect P (E k) := by
      unfold expect E_mix
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro ω _; ring
    rw [hswap]
    calc
      ∑ k : Fin K, w k * expect P (E k)
          ≤ ∑ k : Fin K, w k * 1 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hE_valid k) (hw_nn k)
      _ = 1 := by simp [hw_sum]
  refine ⟨hnn, hvalid, ?_⟩
  intro k ω hwk hEk
  have hterm_pos : 0 < w k * E k ω := mul_pos hwk hEk
  have hle : w k * E k ω ≤ E_mix ω := by
    dsimp only [E_mix]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hw_nn j) (hE_nn j ω)) (Finset.mem_univ k)
  have hlog := Real.log_le_log hterm_pos hle
  rw [Real.log_mul (ne_of_gt hwk) (ne_of_gt hEk), add_comm] at hlog
  exact hlog

/-- **Concrete mixture-vs-self-averaging power control
(`mixture_strictly_beats_self_averaging_control`):**
On 2 independent Bernoulli draws under the 50:50 blend null `p_blend = 1/2` (`p₁ = 3/4`,
`p₂ = 1/4`):
- The fixed-weight wealth mixture `E_mix = (1/2) E₁ + (1/2) E₂` is valid (`𝔼[E_mix] = 1`),
- On outcome `(1, 1)`, per-step rival averaging gives `1`, whereas `E_mix = 5/4 > 1`! -/
theorem mixture_strictly_beats_self_averaging_control :
    let P_blend : ProbLaw (Fin 4) :=
      { prob := fun _ => (1 : ℝ) / 4
        nonneg := fun _ => by norm_num
        sum_one := by simp }
    -- Four 2-step binary paths: (0,0), (0,1), (1,0), (1,1).
    let E₁ : Fin 4 → ℝ := fun ω => match ω.val with
      | 0 => (1 : ℝ) / 4   -- (1/2)^2
      | 1 => (3 : ℝ) / 4   -- (1/2)*(3/2)
      | 2 => (3 : ℝ) / 4   -- (3/2)*(1/2)
      | _ => (9 : ℝ) / 4   -- (3/2)^2
    let E₂ : Fin 4 → ℝ := fun ω => match ω.val with
      | 0 => (9 : ℝ) / 4   -- (3/2)^2
      | 1 => (3 : ℝ) / 4
      | 2 => (3 : ℝ) / 4
      | _ => (1 : ℝ) / 4   -- (1/2)^2
    let E_mix : Fin 4 → ℝ := fun ω => ((1 : ℝ) / 2) * E₁ ω + ((1 : ℝ) / 2) * E₂ ω
    expect P_blend E₁ = 1 ∧ expect P_blend E₂ = 1 ∧ expect P_blend E_mix = 1 ∧
      E_mix ⟨3, by omega⟩ = (5 : ℝ) / 4 ∧ (1 : ℝ) < E_mix ⟨3, by omega⟩ := by
  intro P_blend E₁ E₂ E_mix
  have h1 : expect P_blend E₁ = 1 := by
    unfold expect; simp [Fin.sum_univ_four, P_blend, E₁]; norm_num
  have h2 : expect P_blend E₂ = 1 := by
    unfold expect; simp [Fin.sum_univ_four, P_blend, E₂]; norm_num
  have hm : expect P_blend E_mix = 1 := by
    dsimp only [E_mix]
    rw [expect_add, expect_const_mul, expect_const_mul, h1, h2]; norm_num
  have h3 : E_mix ⟨3, by omega⟩ = (5 : ℝ) / 4 := by
    dsimp only [E_mix, E₁, E₂]; norm_num
  exact ⟨h1, h2, hm, h3, by rw [h3]; norm_num⟩

/-- **Correlated cluster overcounting counterexample
(`correlated_duplicate_multiplication_violates_eprocess`):**
Multiplying two identical (perfectly correlated) copies of a valid e-factor `E` (`𝔼_P[E] = 1`)
produces `𝔼_P[E²] = 2 > 1`, refuting naive cross-role multiplication without conditioning or
clustering. -/
theorem correlated_duplicate_multiplication_violates_eprocess :
    let P : ProbLaw (Fin 2) :=
      { prob := fun _ => (1 : ℝ) / 2
        nonneg := fun _ => by norm_num
        sum_one := by simp }
    let E : Fin 2 → ℝ := fun ω => if ω.val = 0 then 0 else 2
    expect P E = 1 ∧ (1 : ℝ) < expect P (fun ω => E ω * E ω) := by
  intro P E
  constructor
  · unfold expect; simp [Fin.sum_univ_two, P, E]
  · unfold expect; simp [Fin.sum_univ_two, P, E]

end SemArb.World.QuoteControl
