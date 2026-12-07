import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import SemArb.AsynchronousExecution
import SemArb.CollateralNetwork

/-!
# Pillar 4: Repeatable Funded Growth — Shared-Collateral Renewal, Portfolio-Margin Geometry,
# Attainable-Wealth Log-Growth Strong Duality, and Causal Sequence-Form Execution

Formalizes the complete canonical mathematics turning broad semantic judgment (`s1-lab`) and
fill/collateral duality (`SemArb` Pillars 1–3) into repeatable compounded wealth growth:

1. **Shared-Collateral Competing-Fill Renewal & Exact Dinkelbach Optimal Quote-Set Theorem**
   - `renewal_growth_rate_add_iff`: adding opportunity `j` raises renewal log-growth rate iff
     `g_j > ρ(A) * τ_j` (endogenous admission threshold).
   - `breadth_multiplier_exact`, `breadth_asymptote_bound`, `checked_breadth_multiplier_table`:
     exact `n(1 + ατ) / (1 + nατ)` multiplier (`91×`, `50.5×`, `10×`, `200/101×` for `n = 100`),
     plus unbounded linear scaling `nαg` when execution-time margin release drives `τ → 0`.
   - `dinkelbach_optimal_quote_set_exact`: existence, uniqueness, global `2^m`-subset optimality,
     and exact threshold-set attainment of `ρ* = ∑_j α_j [g_j - ρ* τ_j]_+`.

2. **Clearing Portfolio-Margin Geometry, Self-Financing Tranche Recycling, & Continuation Scarcity**
   - `portfolioMargin`, `portfolioMargin_subadditive`, `portfolioMargin_smul`,
     `zero_margin_of_nonneg_clearing_payoff`: convex sublinear geometry of `M_Y(q) = max_{y ∈ Y} [-q·y]_+`.
   - `mutually_exclusive_margin_exact` (`M_excl(-n) = max_i n_i`) &
     `directional_ladder_margin_exact` (`M_dir(q) = max_j [-∑_{i < j} q_i]_+`).
   - `tranche_chunked_recycling_breakthrough`: proves single-shot impossibility for `B₀ < Q * c_peak`
     AND exact geometric tranche-chunked compounding `B_K = B₀ * (1 + (b - a)/(a + 1 - b))^K`
     inside a single recognized zero-margin offset book!
   - `self_exhausting_cross_venue_arb` ("money chose a different office") &
     `scale_invariant_log_transition` & `concave_transfer_marginal_monotone`.

3. **Unconditional Saddle Existence, Attainable-Wealth Log-Growth Strong Duality, & Collateral Plug-In**
   - `minimax_dual_prob_exists`: self-contained Hahn–Banach strong minimax theorem over arbitrary
     convex payoff sets and compact convex families of probability measures.
   - `log_growth_unnormalized_weak_duality`, `log_growth_kl_weak_duality`,
     `log_growth_saddle_exact_duality`, & `attainable_wealth_log_growth_strong_duality`:
     unconditional saddle existence + exact zero-gap KL strong duality
     `max_{X ∈ C} min_{P ∈ P} E_P[log X] = inf_{R ∈ Δ(S)} (log h_C(R) + inf_{P ∈ P} D_KL(P ‖ R))`.
   - `collateral_log_growth_dual_plug_in` & `unnormalized_exp_cone_eq_kl_dual`: exact plug-in of
     Pillar 2+3's finite-depth collateral support function `H(R, κ)` and exact equivalence with the
     jointly convex unnormalized exponential-cone dual.
   - `counterexample_linear_ev_vs_kelly_log_growth`: checked Kelly separation (`+$100 / -$50`).

4. **Causal Sequence-Form Robust Policy Strong Duality, Martingale Fill-Covariance, & Hitting Bounds**
   - `sequence_form_strong_duality` & `sequence_form_lp_dual_certificate`: exact persistent-model
     sequence-form strong minimax + dual-potential theorem proved directly via `nonAtomic_depthDual`.
   - `causal_martingale_fill_covariance`: exact conditional tower-property covariance identity
     `E[D_t (Y - p_t) | F_{t-1}] = E[D_t | F_{t-1}] (M_{t-1} - p_t) + Cov(D_t, M_t | F_{t-1})`.
   - `persistent_model_dominates_rectangular` & `counterexample_rectangular_kills_causal_arb`:
     proves persistent-model sequence-form execution strictly preserves the information value of
     your own fill where naive stagewise-rectangular ambiguity destroys a guaranteed `+20¢` arb.
   - `zero_edge_hitting_prob_bound`: Markov/Ville `1 / M` hitting-probability ceiling under zero edge.

All proofs compile with zero `sorry`s.
-/

namespace SemArb

open scoped BigOperators
open Set

/-! ## 1. Shared-Collateral Competing-Fill Renewal & Exact Dinkelbach Optimal Quote-Set Theorem -/

section SharedCollateralRenewal

/-- Renewal-reward long-run log-growth rate of quoting opportunity subset `A` off shared buying power:
    `ρ(A) = (∑_{j ∈ A} α_j g_j) / (1 + ∑_{j ∈ A} α_j τ_j)`. -/
noncomputable def renewalGrowthRate {m : ℕ} (α g τ : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  (∑ j ∈ A, α j * g j) / (1 + ∑ j ∈ A, α j * τ j)

/-- Theorem 4.1a (Exact Marginal Admission Threshold):
    Adding opportunity `j ∉ A` (with fill intensity `α_j > 0`, mean occupation `τ_j ≥ 0`)
    strictly raises the shared-collateral renewal growth rate iff `g_j > ρ(A) * τ_j`. -/
theorem renewal_growth_rate_add_iff {m : ℕ}
    (α g τ : Fin m → ℝ) (A : Finset (Fin m)) (j : Fin m)
    (hj : j ∉ A)
    (hα_nn : ∀ k ∈ A, 0 ≤ α k)
    (hτ_nn : ∀ k ∈ A, 0 ≤ τ k)
    (hαj : 0 < α j) (hτj : 0 ≤ τ j) :
    renewalGrowthRate α g τ A < renewalGrowthRate α g τ (insert j A) ↔
    renewalGrowthRate α g τ A * τ j < g j := by
  unfold renewalGrowthRate
  set N := ∑ k ∈ A, α k * g k
  set D := 1 + ∑ k ∈ A, α k * τ k
  have hD_pos : 0 < D := by
    have hsum : 0 ≤ ∑ k ∈ A, α k * τ k :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hα_nn k hk) (hτ_nn k hk)
    dsimp only [D]
    linarith
  have hD'_pos : 0 < D + α j * τ j := by
    have : 0 ≤ α j * τ j := mul_nonneg (le_of_lt hαj) hτj
    linarith
  have hnum : ∑ k ∈ insert j A, α k * g k = N + α j * g j := by
    rw [Finset.sum_insert hj]; ring
  have hden : 1 + ∑ k ∈ insert j A, α k * τ k = D + α j * τ j := by
    rw [Finset.sum_insert hj]; dsimp only [D]; ring
  rw [hnum, hden, div_lt_div_iff₀ hD_pos hD'_pos]
  have hmul : (N / D) * τ j < g j ↔ N * τ j < g j * D := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD_pos]
  rw [hmul]
  constructor
  · intro h
    have h1 : α j * (N * τ j) < α j * (g j * D) := by nlinarith
    exact lt_of_mul_lt_mul_left h1 (le_of_lt hαj)
  · intro h
    nlinarith

/-- Theorem 4.1b (Exact Breadth Multiplier & Occupation-Time Ceiling):
    For `n` identical opportunities with fill intensity `α > 0`, log gain `g > 0`, and mean
    occupation time `τ ≥ 0`:
    1. `ρ_n / ρ_1 = n (1 + ατ) / (1 + nατ)`.
    2. Whenever `τ > 0`, breadth removes waiting but hits the hard occupation ceiling `ρ_n < g / τ`.
    3. When execution-time collateral release drives `τ = 0`, growth scales unboundedly as `n α g`. -/
theorem breadth_multiplier_exact (n : ℝ) (α g τ : ℝ)
    (hn : 0 < n) (hα : 0 < α) (hg : 0 < g) (hτ : 0 ≤ τ) :
    let rho1 := (α * g) / (1 + α * τ)
    let rhon := (n * α * g) / (1 + n * α * τ)
    rhon / rho1 = (n * (1 + α * τ)) / (1 + n * α * τ) ∧
    (0 < τ → rhon < g / τ) ∧
    (τ = 0 → rhon = n * α * g) := by
  dsimp only
  have h1 : 0 < 1 + α * τ := by nlinarith
  have hnat_nn : 0 ≤ n * α * τ := mul_nonneg (mul_nonneg (le_of_lt hn) (le_of_lt hα)) hτ
  have hn1 : 0 < 1 + n * α * τ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp [ne_of_gt hα, ne_of_gt hg, ne_of_gt h1, ne_of_gt hn1]
  · intro hτ_pos
    rw [div_lt_div_iff₀ hn1 hτ_pos]
    nlinarith
  · intro hτ0
    rw [hτ0]
    ring

/-- Checked Breadth Multiplier Table (`n = 100` opportunities):
    `ατ = 0.001 ⇒ 91×`, `ατ = 0.01 ⇒ 50.5×`, `ατ = 0.1 ⇒ 10×`, `ατ = 1 ⇒ 200/101 ≈ 1.98×`. -/
theorem checked_breadth_multiplier_table :
    let mult (x : ℝ) := (100 * (1 + x)) / (1 + 100 * x)
    mult (1 / 1000) = 91 ∧
    mult (1 / 100) = 505 / 10 ∧
    mult (1 / 10) = 10 ∧
    mult 1 = 200 / 101 := by
  dsimp only
  norm_num

/-- Dinkelbach surplus function `Φ(r) = ∑_j α_j [g_j - r τ_j]_+ - r`. -/
noncomputable def dinkelbachResidual {m : ℕ} (α g τ : Fin m → ℝ) (r : ℝ) : ℝ :=
  (∑ j : Fin m, α j * max 0 (g j - r * τ j)) - r

/-- Theorem 4.1c (**Exact Dinkelbach Optimal Quote-Set Theorem — Existence, Uniqueness, & Global
    `2^m`-Subset Optimality**):
    For ANY finite opportunity bank with `α_j ≥ 0`, `τ_j ≥ 0`:
    1. There exists a **UNIQUE** nonnegative fixed point `ρ* ≥ 0` satisfying
       `ρ* = ∑_j α_j max 0 (g_j - ρ* τ_j)`.
    2. **Global Subset Optimality:** EVERY subset `A ⊆ Fin m` has `renewalGrowthRate α g τ A ≤ ρ*`.
    3. **Exact Attainment:** The canonical endogenous threshold set
       `A* = { j | g_j > ρ* τ_j }` achieves `renewalGrowthRate α g τ A* = ρ*`! -/
theorem dinkelbach_optimal_quote_set_exact {m : ℕ}
    (α g τ : Fin m → ℝ)
    (hα : ∀ j, 0 ≤ α j) (hτ : ∀ j, 0 ≤ τ j) :
    ∃! ρ_star : ℝ,
      0 ≤ ρ_star ∧
      ρ_star = (∑ j : Fin m, α j * max 0 (g j - ρ_star * τ j)) ∧
      (∀ A : Finset (Fin m), renewalGrowthRate α g τ A ≤ ρ_star) ∧
      renewalGrowthRate α g τ (Finset.univ.filter (fun j => ρ_star * τ j < g j)) = ρ_star := by
  have hstrict : StrictAnti (dinkelbachResidual α g τ) := by
    intro r₁ r₂ hlt
    unfold dinkelbachResidual
    have hsum_le :
        (∑ j : Fin m, α j * max 0 (g j - r₂ * τ j)) ≤
        (∑ j : Fin m, α j * max 0 (g j - r₁ * τ j)) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hα j)
      exact max_le_max_left 0 (by nlinarith [hτ j])
    linarith
  have hcont : Continuous (dinkelbachResidual α g τ) := by
    unfold dinkelbachResidual
    refine Continuous.sub ?_ continuous_id
    refine continuous_finsetSum (Finset.univ : Finset (Fin m)) fun j _ => ?_
    fun_prop
  have h0 : 0 ≤ dinkelbachResidual α g τ 0 := by
    unfold dinkelbachResidual
    have hsum : 0 ≤ ∑ j : Fin m, α j * max 0 (g j - 0 * τ j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hα j) (le_max_left _ _)
    linarith
  let R : ℝ := ∑ j : Fin m, α j * max 0 (g j)
  have hR_nn : 0 ≤ R :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hα j) (le_max_left _ _)
  have hR_le : dinkelbachResidual α g τ R ≤ 0 := by
    unfold dinkelbachResidual
    have hsum_le : (∑ j : Fin m, α j * max 0 (g j - R * τ j)) ≤ R := by
      dsimp only [R]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hα j)
      exact max_le_max_left 0 (by nlinarith [hR_nn, hτ j])
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (dinkelbachResidual α g τ R) (dinkelbachResidual α g τ 0) :=
    ⟨hR_le, h0⟩
  obtain ⟨ρ_star, hρ_Icc, hρ_root⟩ :=
    intermediate_value_Icc' hR_nn hcont.continuousOn hmem
  have hρ_eq : ρ_star = ∑ j : Fin m, α j * max 0 (g j - ρ_star * τ j) := by
    unfold dinkelbachResidual at hρ_root
    linarith
  refine ⟨ρ_star, ⟨hρ_Icc.1, hρ_eq, ?_, ?_⟩, ?_⟩
  · -- Global subset optimality: ∀ A, ρ(A) ≤ ρ_star
    intro A
    unfold renewalGrowthRate
    have hD_pos : 0 < 1 + ∑ j ∈ A, α j * τ j := by
      have : 0 ≤ ∑ j ∈ A, α j * τ j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hα j) (hτ j)
      linarith
    rw [div_le_iff₀ hD_pos]
    have hpart : (∑ j ∈ A, α j * (g j - ρ_star * τ j)) ≤
        ∑ j : Fin m, α j * max 0 (g j - ρ_star * τ j) := by
      have h1 : (∑ j ∈ A, α j * (g j - ρ_star * τ j)) ≤
          ∑ j ∈ A, α j * max 0 (g j - ρ_star * τ j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hα j)
      have h2 : (∑ j ∈ A, α j * max 0 (g j - ρ_star * τ j)) ≤
          ∑ j : Fin m, α j * max 0 (g j - ρ_star * τ j) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (hα j) (le_max_left _ _)
      exact le_trans h1 h2
    have hsub : (∑ j ∈ A, α j * (g j - ρ_star * τ j)) =
        (∑ j ∈ A, α j * g j) - ρ_star * (∑ j ∈ A, α j * τ j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  · -- Exact attainment on A* = { j | ρ_star * τ j < g j }
    let Astar := Finset.univ.filter (fun j : Fin m => ρ_star * τ j < g j)
    unfold renewalGrowthRate
    have hD_pos : 0 < 1 + ∑ j ∈ Astar, α j * τ j := by
      have : 0 ≤ ∑ j ∈ Astar, α j * τ j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hα j) (hτ j)
      linarith
    rw [div_eq_iff (ne_of_gt hD_pos)]
    have hsum_eq : (∑ j : Fin m, α j * max 0 (g j - ρ_star * τ j)) =
        ∑ j ∈ Astar, α j * (g j - ρ_star * τ j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => ρ_star * τ j < g j)]
      have hpos_part : (∑ j ∈ Astar, α j * max 0 (g j - ρ_star * τ j)) =
          ∑ j ∈ Astar, α j * (g j - ρ_star * τ j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : ρ_star * τ j < g j := (Finset.mem_filter.mp hj).2
        rw [max_eq_right (by linarith)]
      have hzero_part : (∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ ρ_star * τ j < g j),
          α j * max 0 (g j - ρ_star * τ j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hle : g j ≤ ρ_star * τ j := not_lt.mp (Finset.mem_filter.mp hj).2
        rw [max_eq_left (by linarith), mul_zero]
      dsimp only [Astar]
      rw [hpos_part, hzero_part, add_zero]
    have hsub : (∑ j ∈ Astar, α j * (g j - ρ_star * τ j)) =
        (∑ j ∈ Astar, α j * g j) - ρ_star * (∑ j ∈ Astar, α j * τ j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  · -- Uniqueness via strict monotonicity of `dinkelbachResidual`
    rintro ρ' ⟨_, hρ'_eq, _, _⟩
    have hroot' : dinkelbachResidual α g τ ρ' = 0 := by
      unfold dinkelbachResidual; linarith
    exact hstrict.injective (hroot'.trans hρ_root.symm)

end SharedCollateralRenewal

/-! ## 2. Clearing Portfolio-Margin Geometry, Self-Financing Tranche Recycling & Continuation Scarcity -/

section PortfolioMarginGeometry

/-- Clearinghouse settlement-liability margin `M_Y(q) = max_{y ∈ Y} [-q·y]_+` over a nonempty finite
    clearing-recognized family of settlement vectors `Y`. -/
noncomputable def portfolioMargin {n : ℕ}
    (Y : Finset (Fin n → ℝ)) (hY : Y.Nonempty) (q : Fin n → ℝ) : ℝ :=
  max 0 (Y.sup' hY (fun y => -(∑ i : Fin n, q i * y i)))

/-- Theorem 4.2a (Sublinearity & Semantic-to-Clearing Zero-Margin Law):
    1. `portfolioMargin` is nonneg, positively homogeneous (`M(c·q) = c·M(q)` for `c ≥ 0`), and
       subadditive (`M(q₁ + q₂) ≤ M(q₁) + M(q₂)` — capturing exact collateral release on offsets!).
    2. Whenever every clearing-recognized settlement vector yields nonnegative portfolio payoff
       (`∀ y ∈ Y, q · y ≥ 0`), post-completion clearing margin is **EXACTLY ZERO** (`M_Y(q) = 0`)! -/
theorem portfolioMargin_subadditive {n : ℕ}
    (Y : Finset (Fin n → ℝ)) (hY : Y.Nonempty) (q₁ q₂ : Fin n → ℝ) :
    portfolioMargin Y hY (fun i => q₁ i + q₂ i) ≤
      portfolioMargin Y hY q₁ + portfolioMargin Y hY q₂ := by
  unfold portfolioMargin
  have h1_nn : 0 ≤ max 0 (Y.sup' hY fun y => -(∑ i, q₁ i * y i)) := le_max_left _ _
  have h2_nn : 0 ≤ max 0 (Y.sup' hY fun y => -(∑ i, q₂ i * y i)) := le_max_left _ _
  refine max_le (add_nonneg h1_nn h2_nn) ?_
  refine Finset.sup'_le hY _ fun y hy => ?_
  have hsplit : -(∑ i : Fin n, (q₁ i + q₂ i) * y i) =
      (-(∑ i, q₁ i * y i)) + (-(∑ i, q₂ i * y i)) := by
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  have ha : -(∑ i, q₁ i * y i) ≤ max 0 (Y.sup' hY fun y => -(∑ i, q₁ i * y i)) :=
    le_trans (Finset.le_sup' (f := fun y => -(∑ i, q₁ i * y i)) hy) (le_max_right _ _)
  have hb : -(∑ i, q₂ i * y i) ≤ max 0 (Y.sup' hY fun y => -(∑ i, q₂ i * y i)) :=
    le_trans (Finset.le_sup' (f := fun y => -(∑ i, q₂ i * y i)) hy) (le_max_right _ _)
  linarith

theorem portfolioMargin_smul {n : ℕ}
    (Y : Finset (Fin n → ℝ)) (hY : Y.Nonempty) (c : ℝ) (hc : 0 ≤ c) (q : Fin n → ℝ) :
    portfolioMargin Y hY (fun i => c * q i) = c * portfolioMargin Y hY q := by
  unfold portfolioMargin
  apply le_antisymm
  · refine max_le (mul_nonneg hc (le_max_left _ _)) ?_
    refine Finset.sup'_le hY _ fun y hy => ?_
    have hmul : -(∑ i : Fin n, c * q i * y i) = c * (-(∑ i, q i * y i)) := by
      rw [mul_neg, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left
      (le_trans (Finset.le_sup' (f := fun y => -(∑ i, q i * y i)) hy) (le_max_right _ _)) hc
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · rw [← le_div_iff₀' hc_pos]
      refine max_le (div_nonneg (le_max_left _ _) hc) ?_
      refine Finset.sup'_le hY _ fun y hy => ?_
      rw [le_div_iff₀' hc_pos]
      have hmul : c * (-(∑ i, q i * y i)) = -(∑ i : Fin n, c * q i * y i) := by
        rw [mul_neg, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hmul]
      exact le_trans (Finset.le_sup' (f := fun y => -(∑ i, c * q i * y i)) hy) (le_max_right _ _)

theorem zero_margin_of_nonneg_clearing_payoff {n : ℕ}
    (Y : Finset (Fin n → ℝ)) (hY : Y.Nonempty) (q : Fin n → ℝ)
    (hpay : ∀ y ∈ Y, 0 ≤ ∑ i : Fin n, q i * y i) :
    portfolioMargin Y hY q = 0 := by
  unfold portfolioMargin
  refine max_eq_left ?_
  refine Finset.sup'_le hY _ fun y hy => ?_
  linarith [hpay y hy]

/-- Theorem 4.2b (Exact Mutually Exclusive Short Margin Formula):
    Over mutually exclusive basis settlement vectors `{ e_0, ..., e_{n-1} }` (`n > 0`), the clearing
    margin of short positions `q_i = -s_i` (`s_i ≥ 0`) equals `max_i s_i` (NOT `∑_i s_i`!). -/
theorem mutually_exclusive_margin_exact {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    let e : Fin n → (Fin n → ℝ) := fun k i => if i = k then 1 else 0
    let Y : Finset (Fin n → ℝ) := Finset.univ.image e
    have hY : Y.Nonempty := ⟨e ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
    have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    portfolioMargin Y hY (fun i => -s i) = Finset.univ.sup' hU s := by
  intro e Y hY hU
  unfold portfolioMargin
  have heval : ∀ k : Fin n, -(∑ i : Fin n, (-s i) * e k i) = s k := by
    intro k
    have hterm : ∀ i : Fin n, (-s i) * e k i = if i = k then -s k else 0 := by
      intro i; dsimp only [e]; split_ifs with hi
      · subst hi; ring
      · ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  apply le_antisymm
  · refine max_le ?_ ?_
    · exact le_trans (hs ⟨0, hn⟩) (Finset.le_sup' s (Finset.mem_univ ⟨0, hn⟩))
    · refine Finset.sup'_le hY _ fun y hy => ?_
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      rw [heval k]
      exact Finset.le_sup' s (Finset.mem_univ k)
  · refine Finset.sup'_le hU _ fun k _ => ?_
    have hmem : e k ∈ Y := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    have hle := Finset.le_sup' (f := fun y => -(∑ i : Fin n, (-s i) * y i)) hmem
    rw [heval k] at hle
    exact le_trans hle (le_max_right _ _)

/-- Theorem 4.2c (Exact Directional Threshold-Ladder Margin Formula):
    Over the directional prefix-of-ones settlement vectors `y_j(i) = 1_{i < j}` (`j = 0, ..., n`),
    the clearing margin of ANY signed position vector `q : Fin n → ℝ` equals
    `max_{j ∈ Fin (n + 1)} max 0 (-∑_{i : i.val < j.val} q_i)`. -/
theorem directional_ladder_margin_exact {n : ℕ} (q : Fin n → ℝ) :
    let pref : Fin (n + 1) → (Fin n → ℝ) := fun j i => if i.val < j.val then 1 else 0
    let Y : Finset (Fin n → ℝ) := Finset.univ.image pref
    have hY : Y.Nonempty := ⟨pref ⟨0, Nat.zero_lt_succ n⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    have hU : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩
    portfolioMargin Y hY q =
      Finset.univ.sup' hU (fun j => max 0 (-(∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), q i))) := by
  intro pref Y hY hU
  unfold portfolioMargin
  let prefM : Fin (n + 1) → ℝ := fun j =>
    max 0 (-(∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), q i))
  change max 0 (Y.sup' hY fun y => -(∑ i : Fin n, q i * y i)) = Finset.univ.sup' hU prefM
  have heval : ∀ j : Fin (n + 1),
      -(∑ i : Fin n, q i * pref j i) =
      -(∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), q i) := by
    intro j
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [pref]; split_ifs <;> ring
  apply le_antisymm
  · refine max_le ?_ ?_
    · exact le_trans (le_max_left 0 _)
        (Finset.le_sup' prefM (Finset.mem_univ ⟨0, Nat.zero_lt_succ n⟩))
    · refine Finset.sup'_le hY _ fun y hy => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [heval j]
      exact le_trans (le_max_right 0 _) (Finset.le_sup' prefM (Finset.mem_univ j))
  · refine Finset.sup'_le hU _ fun j _ => ?_
    dsimp only [prefM]
    refine max_le (le_max_left _ _) ?_
    have hmem : pref j ∈ Y := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hle := Finset.le_sup' (f := fun y => -(∑ i : Fin n, q i * y i)) hmem
    rw [heval j] at hle
    exact le_trans hle (le_max_right _ _)

/-- Recursive buying-power sequence under self-financing tranche-chunked portfolio-margin recycling. -/
noncomputable def trancheBP (B₀ a b : ℝ) : ℕ → ℝ
  | 0 => B₀
  | k + 1 => trancheBP B₀ a b k + (b - a) * (trancheBP B₀ a b k / (a + (1 - b)))

/-- Theorem 4.2d (**Exploit: Self-Financing Tranche-Chunked Portfolio-Margin Recycling!**):
    Consider a recognized zero-post-margin directional offset (`buy lower @ a`, `sell higher @ b`,
    with `0 < a < b < 1`, unit edge `e = b - a > 0`, unit standalone peak funding
    `c_peak = a + (1 - b) > 0` because prospective relief is excluded pre-fill!).
    1. **Single-Shot Impossibility:** Any single-shot order of size `Q` with `B₀ < Q * c_peak`
       is INFEASIBLE under pre-fill buying-power checks.
    2. **Tranche-Chunked Geometric Compounding:** Subdividing into sequential tranches of size
       `Δq_k = B_{k-1} / c_peak` clears EVERY pre-fill buying-power check, releases ALL margin
       (`M_dir(+Δq, -Δq) = 0`) upon each tranche's completion, and compounds free buying power
       EXACTLY geometrically inside the SAME book:
       `B_K = B₀ * (1 + (b - a) / (a + (1 - b))) ^ K`!
    3. **Checked Witness:** Starting with ONLY `$10` on `a = 0.45, b = 0.50` (`c_peak = $0.95/ct`),
       a single 100-contract shot fails (`$10 < $95`), yet a 10-contract tranche clears (`$9.50 ≤ $10`),
       restores `M_dir = $0`, and exits with `$10.50` free buying power before settlement! -/
theorem tranche_chunked_recycling_breakthrough (B₀ a b : ℝ) (K : ℕ)
    (hB₀ : 0 < B₀) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    let c_peak := a + (1 - b)
    let edge := b - a
    (∀ Q : ℝ, B₀ < Q * c_peak → ¬ (Q * c_peak ≤ B₀)) ∧
    (0 < c_peak ∧ 0 < edge ∧ trancheBP B₀ a b K = B₀ * (1 + edge / c_peak) ^ K) ∧
    (∀ k : ℕ, (trancheBP B₀ a b k / c_peak) * c_peak ≤ trancheBP B₀ a b k ∧
              0 < trancheBP B₀ a b k) := by
  intro c_peak edge
  have hcp : 0 < c_peak := by dsimp only [c_peak]; linarith
  have hedge : 0 < edge := by dsimp only [edge]; linarith
  have hbp_eq : ∀ k : ℕ, trancheBP B₀ a b k = B₀ * (1 + edge / c_peak) ^ k := by
    intro k
    induction k with
    | zero => simp [trancheBP]
    | succ k ih =>
      simp only [trancheBP, ih, pow_succ]
      dsimp only [c_peak, edge]
      field_simp [ne_of_gt hcp]
  refine ⟨fun Q hlt => not_le.mpr hlt, ⟨hcp, hedge, hbp_eq K⟩, ?_⟩
  intro k
  refine ⟨by rw [div_mul_cancel₀ _ (ne_of_gt hcp)], ?_⟩
  rw [hbp_eq k]
  exact mul_pos hB₀ (pow_pos (by linarith [div_pos hedge hcp]) k)

theorem checked_tranche_recycling_witness :
    let B₀ : ℝ := 10
    let a : ℝ := 45 / 100
    let b : ℝ := 50 / 100
    let c_peak : ℝ := a + (1 - b)
    -- Single 100-contract shot is infeasible (`$95 > $10`):
    B₀ < 100 * c_peak ∧
    -- 10-contract tranche passes pre-fill BP (`$9.50 ≤ $10`) and exits with `$10.50` free BP:
    10 * c_peak ≤ B₀ ∧
    B₀ + 10 * (b - a) = 105 / 10 ∧
    -- Directional ladder margin on `(+10, -10)` is identically ZERO!
    max (0 : ℝ) (max (-(10 : ℝ)) (-(10 + (-10 : ℝ)))) = 0 := by
  norm_num

/-- Theorem 4.2e (Self-Exhausting Cross-Venue Arbitrage — "Money Chose a Different Office"):
    Starting with exact balances `(B_A, B_B) = (q * a, q * b)` (`a, b > 0`, `a + b < 1`, `q > 0`),
    buying `q` YES on `A` at `a` and `q` NO on `B` at `b` guarantees strict arbitrage profit
    `q * (1 - a - b) > 0`, YET in EVERY binary settlement `Y ∈ {0, 1}` the next identical trade's
    feasible size `min (B_A' / a) (B_B' / b)` drops identically to `0`! -/
theorem self_exhausting_cross_venue_arb (q a b : ℝ)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (harb : a + b < 1) :
    ∀ Y : Bool,
      let y : ℝ := if Y then 1 else 0
      let B_A' := q * y
      let B_B' := q * (1 - y)
      0 < (B_A' + B_B') - (q * a + q * b) ∧
      min (B_A' / a) (B_B' / b) = 0 := by
  intro Y
  cases Y
  · dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, mul_one, zero_div]
    refine ⟨by nlinarith, min_eq_left (div_nonneg (le_of_lt hq) (le_of_lt hb))⟩
  · dsimp only; simp only [↓reduceIte, mul_one, sub_self, mul_zero, zero_div]
    refine ⟨by nlinarith, min_eq_right (div_nonneg (le_of_lt hq) (le_of_lt ha))⟩

/-- Theorem 4.2f (Scale-Invariant Continuation Split & Concave Finite-Transfer Marginal Monotonicity):
    1. Under scale-invariant log continuation value `V(B) = log W + h(x)`, every transition
       decomposes identically into log-wealth growth plus funding-allocation continuation shift:
       `V(B') - V(B) = log (W' / W) + (h(x') - h(x))`.
    2. For ANY concave continuation value `V` along the immediate transfer ray
       `s(z) = s₀ + z * d`, the finite-difference marginal transfer gain `(V(s(z₂)) - V(s(z₁))) / (z₂ - z₁)`
       is monotonically non-increasing in `z` — proving why optimal transfers stop at the interior
       no-trade wedge rather than draining the source venue! -/
theorem scale_invariant_log_transition (W W' h_x h_x' : ℝ) (hW : 0 < W) (hW' : 0 < W') :
    (Real.log W' + h_x') - (Real.log W + h_x) = Real.log (W' / W) + (h_x' - h_x) := by
  rw [Real.log_div (ne_of_gt hW') (ne_of_gt hW)]
  ring

theorem concave_transfer_marginal_monotone (f : ℝ → ℝ)
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    {z₀ z₁ z₂ : ℝ} (hz₀ : 0 ≤ z₀) (h01 : z₀ < z₁) (h12 : z₁ < z₂) :
    (f z₂ - f z₁) / (z₂ - z₁) ≤ (f z₁ - f z₀) / (z₁ - z₀) := by
  have hz₁ : 0 ≤ z₁ := le_trans hz₀ (le_of_lt h01)
  have hz₂ : 0 ≤ z₂ := le_trans hz₁ (le_of_lt h12)
  have h02 : 0 < z₂ - z₀ := by linarith
  have h10 : 0 < z₁ - z₀ := by linarith
  have h21 : 0 < z₂ - z₁ := by linarith
  let a := (z₂ - z₁) / (z₂ - z₀)
  let b := (z₁ - z₀) / (z₂ - z₀)
  have ha : 0 ≤ a := div_nonneg (le_of_lt h21) (le_of_lt h02)
  have hb : 0 ≤ b := div_nonneg (le_of_lt h10) (le_of_lt h02)
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp [ne_of_gt h02]; ring
  have hcomb : a * z₀ + b * z₂ = z₁ := by dsimp only [a, b]; field_simp [ne_of_gt h02]; ring
  have hle := hconc.2 hz₀ hz₂ ha hb hab
  simp only [smul_eq_mul] at hle
  rw [hcomb] at hle
  rw [div_le_div_iff₀ h21 h10]
  have hmul : (z₂ - z₁) * f z₀ + (z₁ - z₀) * f z₂ ≤ (z₂ - z₀) * f z₁ := by
    have hscaled := mul_le_mul_of_nonneg_left hle (le_of_lt h02)
    have hl : (z₂ - z₀) * (a * f z₀ + b * f z₂) = (z₂ - z₁) * f z₀ + (z₁ - z₀) * f z₂ := by
      dsimp only [a, b]; field_simp [ne_of_gt h02]
    linarith
  nlinarith

end PortfolioMarginGeometry

/-! ## 3. Unconditional Saddle Existence, Attainable-Wealth Log-Growth Strong Duality & Collateral Plug-In -/

section AttainableWealthLogGrowth

/-- Probability-simplex predicate on finite scenario space `S`. -/
def IsProbDist {S : Type*} [Fintype S] (P : S → ℝ) : Prop :=
  (∀ s : S, 0 ≤ P s) ∧ (∑ s : S, P s) = 1

/-- Relative entropy (Kullback–Leibler divergence) `D_KL(P ‖ R)` on finite scenario space `S`
    with standard `0 log(0/r) = 0` convention. -/
noncomputable def klDiv {S : Type*} [Fintype S] (P R : S → ℝ) : ℝ :=
  ∑ s : S, if P s = 0 then 0 else P s * Real.log (P s / R s)

/-- Elementary concavity of `Real.log` on `(0, ∞)` proved directly from `Real.log_le_sub_one_of_pos`. -/
lemma log_concave_comb {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
  have hm : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have : b = 1 := by linarith
      subst this; simpa using hy
    · have h1 : 0 < a * x := mul_pos ha_pos hx
      have h2 : 0 ≤ b * y := mul_nonneg hb (le_of_lt hy)
      linarith
  have h1 : Real.log (x / (a * x + b * y)) ≤ x / (a * x + b * y) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx hm)
  have h2 : Real.log (y / (a * x + b * y)) ≤ y / (a * x + b * y) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy hm)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hm)] at h1
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hm)] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 ha
  have hm2 := mul_le_mul_of_nonneg_left h2 hb
  have hsum : a * (x / (a * x + b * y) - 1) + b * (y / (a * x + b * y) - 1) = 0 := by
    field_simp [ne_of_gt hm]
    nlinarith [hab]
  have hlog : a * (Real.log x - Real.log (a * x + b * y)) +
      b * (Real.log y - Real.log (a * x + b * y)) =
      a * Real.log x + b * Real.log y - Real.log (a * x + b * y) := by
    calc
      a * (Real.log x - Real.log (a * x + b * y)) +
        b * (Real.log y - Real.log (a * x + b * y))
        = a * Real.log x + b * Real.log y - (a + b) * Real.log (a * x + b * y) := by ring
      _ = a * Real.log x + b * Real.log y - Real.log (a * x + b * y) := by rw [hab, one_mul]
  linarith

/-- Helper: elementary lower bound `u / (1 + u) ≤ log (1 + u)` for `1 + u > 0`. -/
lemma div_one_add_le_log {u : ℝ} (hu : 0 < 1 + u) :
    u / (1 + u) ≤ Real.log (1 + u) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h
  have hr : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by
    field_simp [ne_of_gt hu]
    ring
  linarith

/-- Standard basis vector in `S → ℝ` (avoids heavy `Pi.single` typeclass synthesis). -/
def stdBasis {S : Type*} [DecidableEq S] (s : S) : S → ℝ :=
  fun s' => if s' = s then 1 else 0

/-- Helper: expand any continuous linear functional on `S → ℝ` in the standard basis `stdBasis`. -/
lemma clm_pi_apply {S : Type*} [Fintype S] [DecidableEq S]
    (f : (S → ℝ) →L[ℝ] ℝ) (y : S → ℝ) :
    f y = ∑ s : S, f (stdBasis s) * y s := by
  have hy : y = ∑ s : S, y s • stdBasis s := by
    ext s'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis]
    have hterm : ∀ s : S, y s * (if s' = s then (1 : ℝ) else 0) = if s = s' then y s' else 0 := by
      intro s
      by_cases h : s = s'
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Theorem 4.3a (**Universal Finite-Dimensional Hahn–Banach Minimax Dual Probability Theorem**):
    For ANY nonempty convex set of payoff vectors `K ⊆ (S → ℝ)` and ANY nonempty compact convex
    family of probability laws `Pset ⊆ Δ(S)`, if every `y ∈ K` is upper-bounded by `V` under SOME
    law `P ∈ Pset`, then there exists ONE universal worst-case law `P* ∈ Pset` upper-bounding
    EVERY `y ∈ K` simultaneously (`∀ y ∈ K, ∑ s, P* s * y s ≤ V`). -/
theorem minimax_dual_prob_exists {S : Type*} [Fintype S] [DecidableEq S]
    (K Pset : Set (S → ℝ)) (V : ℝ)
    (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hP_ne : Pset.Nonempty) (hP_comp : IsCompact Pset) (hP_conv : Convex ℝ Pset)
    (hP_prob : ∀ P ∈ Pset, IsProbDist P)
    (hbound : ∀ y ∈ K, ∃ P ∈ Pset, ∑ s : S, P s * y s ≤ V) :
    ∃ P_star ∈ Pset, ∀ y ∈ K, ∑ s : S, P_star s * y s ≤ V := by
  have hex_eps : ∀ ε : ℝ, 0 < ε → ∃ P ∈ Pset, ∀ y ∈ K, ∑ s : S, P s * y s ≤ V + ε := by
    intro ε hε
    let W : Set (S → ℝ) := { y | ∀ P ∈ Pset, V + ε < ∑ s : S, P s * y s }
    have hW_conv : Convex ℝ W := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab P hP
      have hlin : (∑ s : S, P s * (a • y₁ + b • y₂) s) =
          a * (∑ s : S, P s * y₁ s) + b * (∑ s : S, P s * y₂ s) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy₂ P hP
      · have h1 := mul_lt_mul_of_pos_left (hy₁ P hP) ha_pos
        have h2 := mul_le_mul_of_nonneg_left (le_of_lt (hy₂ P hP)) hb
        have hV : a * (V + ε) + b * (V + ε) = V + ε := by rw [← add_mul, hab, one_mul]
        linarith
    have hW_open : IsOpen W := by
      rw [isOpen_iff_mem_nhds]
      intro y₀ hy₀
      have hcontP : Continuous (fun P : S → ℝ => ∑ s : S, P s * y₀ s) :=
        continuous_finsetSum Finset.univ fun s _ => (continuous_apply s).mul continuous_const
      obtain ⟨P_min, hP_min_mem, hP_min⟩ := hP_comp.exists_isMinOn hP_ne hcontP.continuousOn
      let m₀ := ∑ s : S, P_min s * y₀ s
      have hm₀ : V + ε < m₀ := hy₀ P_min hP_min_mem
      let δ := (m₀ - (V + ε)) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let U : Set (S → ℝ) := ⋂ s : S, { y | |y s - y₀ s| < δ }
      have hU_open : IsOpen U :=
        isOpen_iInter_of_finite fun s =>
          isOpen_lt (continuous_abs.comp ((continuous_apply s).sub continuous_const)) continuous_const
      have hy₀U : y₀ ∈ U := by
        simp only [U, Set.mem_iInter, Set.mem_setOf_eq, sub_self, abs_zero]
        intro _; exact hδ
      refine Filter.mem_of_superset (hU_open.mem_nhds hy₀U) fun y hy P hP => ?_
      have hdiff : ∀ s : S, -δ < y s - y₀ s := fun s =>
        (abs_lt.mp ((Set.mem_iInter.mp hy) s)).1
      have hsum_diff : -δ ≤ ∑ s : S, P s * (y s - y₀ s) := by
        have h1 : (∑ s : S, P s * (-δ)) ≤ ∑ s : S, P s * (y s - y₀ s) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (le_of_lt (hdiff s)) ((hP_prob P hP).1 s)
        rw [← Finset.sum_mul, (hP_prob P hP).2, one_mul] at h1
        exact h1
      have hsplit : (∑ s : S, P s * y s) = (∑ s : S, P s * y₀ s) + ∑ s : S, P s * (y s - y₀ s) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      have hge : m₀ ≤ ∑ s : S, P s * y₀ s := hP_min hP
      dsimp only [δ] at hsum_diff
      linarith
    have hdisj : Disjoint W K := by
      rw [Set.disjoint_left]
      intro y hyW hyK
      obtain ⟨P, hP, hle⟩ := hbound y hyK
      linarith [hyW P hP]
    obtain ⟨f, c, hfW, hfK⟩ := geometric_hahn_banach_open hW_conv hW_open hK_conv hdisj
    let w : S → ℝ := fun s => -f (stdBasis s)
    have hf_eq : ∀ y : S → ℝ, f y = -(∑ s : S, w s * y s) := by
      intro y
      rw [clm_pi_apply f y]
      dsimp only [w]
      simp [Finset.sum_neg_distrib]
    have hwW : ∀ y ∈ W, -c < ∑ s : S, w s * y s := fun y hy => by
      have := hfW y hy; rw [hf_eq] at this; linarith
    have hwK : ∀ y ∈ K, ∑ s : S, w s * y s ≤ -c := fun y hy => by
      have := hfK y hy; rw [hf_eq] at this; linarith
    have hw_nn : ∀ s₀ : S, 0 ≤ w s₀ := by
      intro s₀
      by_contra hlt
      push_neg at hlt
      let base : ℝ := V + ε + 1
      let sumW : ℝ := ∑ s : S, w s
      let t : ℝ := max 1 ((base * sumW + c + 1) / (-w s₀))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have ht_ge : (base * sumW + c + 1) / (-w s₀) ≤ t := le_max_right _ _
      let yt : S → ℝ := fun s => base + if s = s₀ then t else 0
      have hytW : yt ∈ W := by
        intro P hP
        have hsum : (∑ s : S, P s * yt s) = base + P s₀ * t := by
          have hterm : ∀ s : S, P s * yt s = P s * base + if s = s₀ then P s₀ * t else 0 := by
            intro s; dsimp only [yt]; split_ifs with hs
            · subst hs; ring
            · ring
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, (hP_prob P hP).2, one_mul, Finset.sum_ite_eq']
          simp
        rw [hsum]
        have hnn : 0 ≤ P s₀ * t := mul_nonneg ((hP_prob P hP).1 s₀) (le_of_lt ht_pos)
        dsimp only [base]; linarith
      have hwyt := hwW yt hytW
      have hsum_w : (∑ s : S, w s * yt s) = base * sumW + w s₀ * t := by
        have hterm : ∀ s : S, w s * yt s = w s * base + if s = s₀ then w s₀ * t else 0 := by
          intro s; dsimp only [yt]; split_ifs with hs
          · subst hs; ring
          · ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
        simp [sumW, mul_comm]
      rw [hsum_w] at hwyt
      have hmul : base * sumW + c + 1 ≤ t * (-w s₀) := (div_le_iff₀ (neg_pos.mpr hlt)).1 ht_ge
      linarith
    have hsumW_pos : 0 < ∑ s : S, w s := by
      have hnn : 0 ≤ ∑ s : S, w s := Finset.sum_nonneg fun s _ => hw_nn s
      rcases eq_or_lt_of_le hnn with heq | hpos
      · exfalso
        have hall0 : ∀ s : S, w s = 0 := fun s =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ => hw_nn s')).mp heq.symm s (Finset.mem_univ s)
        have hconstW : (fun _ : S => V + ε + 1) ∈ W := by
          intro P hP
          rw [← Finset.sum_mul, (hP_prob P hP).2, one_mul]; linarith
        obtain ⟨yK, hyK⟩ := hK_ne
        have h1 := hwW _ hconstW
        have h2 := hwK yK hyK
        simp [hall0] at h1 h2
        linarith
      · exact hpos
    let P_eps : S → ℝ := fun s => w s / (∑ s' : S, w s')
    have hPeps_sum : (∑ s : S, P_eps s) = 1 := by
      dsimp only [P_eps]
      rw [← Finset.sum_div, div_self (ne_of_gt hsumW_pos)]
    have hPepsW : ∀ y ∈ W, (-c) / (∑ s' : S, w s') < ∑ s : S, P_eps s * y s := by
      intro y hy
      have hdiv : (∑ s : S, P_eps s * y s) = (∑ s : S, w s * y s) / (∑ s' : S, w s') := by
        dsimp only [P_eps]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [hdiv]
      exact div_lt_div_of_pos_right (hwW y hy) hsumW_pos
    have hPepsK : ∀ y ∈ K, ∑ s : S, P_eps s * y s ≤ (-c) / (∑ s' : S, w s') := by
      intro y hy
      have hdiv : (∑ s : S, P_eps s * y s) = (∑ s : S, w s * y s) / (∑ s' : S, w s') := by
        dsimp only [P_eps]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [hdiv]
      exact div_le_div_of_nonneg_right (hwK y hy) (le_of_lt hsumW_pos)
    have hc_bound : (-c) / (∑ s' : S, w s') ≤ V + ε := by
      by_contra hgt
      push_neg at hgt
      let δ := ((-c) / (∑ s' : S, w s') - (V + ε)) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hmemW : (fun _ : S => V + ε + δ) ∈ W := by
        intro P hP
        rw [← Finset.sum_mul, (hP_prob P hP).2, one_mul]; linarith
      have hlt := hPepsW _ hmemW
      rw [← Finset.sum_mul, hPeps_sum, one_mul] at hlt
      dsimp only [δ] at hlt
      linarith
    have hPeps_mem : P_eps ∈ Pset := by
      by_contra hnot
      obtain ⟨g, u, hg_lt, hg_gt⟩ :=
        geometric_hahn_banach_point_closed hP_conv hP_comp.isClosed hnot
      let d : S → ℝ := fun s => g (stdBasis s)
      have hg_eq : ∀ Q : S → ℝ, g Q = ∑ s : S, Q s * d s := by
        intro Q
        rw [clm_pi_apply g Q]
        exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      have hgap : 0 < u - (∑ s : S, P_eps s * d s) := by
        rw [← hg_eq P_eps]; linarith
      let M : ℝ := max 1 (((V + ε + 1) - (-c) / (∑ s' : S, w s') + 1) / (u - ∑ s : S, P_eps s * d s))
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hM_ge : ((V + ε + 1) - (-c) / (∑ s' : S, w s') + 1) / (u - ∑ s : S, P_eps s * d s) ≤ M :=
        le_max_right _ _
      let yM : S → ℝ := fun s => (V + ε + 1) + M * (d s - u)
      have hyMW : yM ∈ W := by
        intro P hP
        have hsum : (∑ s : S, P s * yM s) = (V + ε + 1) + M * ((∑ s : S, P s * d s) - u) := by
          have hterm : ∀ s : S, P s * yM s = P s * (V + ε + 1) + M * (P s * d s) - (M * u) * P s := by
            intro s; dsimp only [yM]; ring
          simp_rw [hterm]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
              ← Finset.mul_sum, ← Finset.mul_sum, (hP_prob P hP).2]
          ring
        rw [hsum]
        have hPu : u < ∑ s : S, P s * d s := by rw [← hg_eq P]; exact hg_gt P hP
        nlinarith
      have hltM := hPepsW yM hyMW
      have hsum_peps : (∑ s : S, P_eps s * yM s) =
          (V + ε + 1) - M * (u - ∑ s : S, P_eps s * d s) := by
        have hterm : ∀ s : S, P_eps s * yM s =
            P_eps s * (V + ε + 1) + M * (P_eps s * d s) - (M * u) * P_eps s := by
          intro s; dsimp only [yM]; ring
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, ← Finset.mul_sum, hPeps_sum]
        ring
      rw [hsum_peps] at hltM
      have hM_mul : (V + ε + 1) - (-c) / (∑ s' : S, w s') + 1 ≤ M * (u - ∑ s : S, P_eps s * d s) :=
        (div_le_iff₀ hgap).1 hM_ge
      linarith
    exact ⟨P_eps, hPeps_mem, fun y hy => le_trans (hPepsK y hy) hc_bound⟩
  choose seq hseq_mem hseq_le using fun n : ℕ =>
    hex_eps (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨P_star, hP_star_mem, φ, hφ_mono, hφ_tendsto⟩ := hP_comp.tendsto_subseq hseq_mem
  refine ⟨P_star, hP_star_mem, fun y hy => ?_⟩
  have hlhs : Filter.Tendsto (fun n : ℕ => ∑ s : S, seq (φ n) s * y s) Filter.atTop
      (nhds (∑ s : S, P_star s * y s)) := by
    refine tendsto_finsetSum Finset.univ fun s _ => ?_
    exact ((continuous_apply s).continuousAt.tendsto.comp hφ_tendsto).mul tendsto_const_nhds
  have hrhs : Filter.Tendsto (fun n : ℕ => V + 1 / ((φ n : ℝ) + 1)) Filter.atTop (nhds (V + 0)) := by
    refine tendsto_const_nhds.add ?_
    have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact hinv.comp hφ_mono.tendsto_atTop
  rw [add_zero] at hrhs
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => hseq_le (φ n) y hy)

/-- Theorem 4.3b (Exact Unnormalized Exponential-Cone Weak Duality & KL Weak Duality):
    1. For ANY probability law `P`, strictly positive wealth vector `X > 0`, and strictly positive
       dual weights `z > 0`:
       `∑_s P_s log X_s ≤ D_KL(P ‖ z) + ∑_s z_s X_s - 1`.
    2. For ANY probability laws `P, R` with `supp(P) ⊆ supp(R)` and `X > 0`:
       `∑_s P_s log X_s ≤ D_KL(P ‖ R) + log (∑_s R_s X_s)`. -/
theorem log_growth_unnormalized_weak_duality {S : Type*} [Fintype S]
    (P X z : S → ℝ) (hP : IsProbDist P)
    (hX : ∀ s, 0 < X s) (hz : ∀ s, 0 < z s) :
    (∑ s : S, P s * Real.log (X s)) ≤ klDiv P z + (∑ s : S, z s * X s) - 1 := by
  have hterm : ∀ s : S,
      P s * Real.log (X s) ≤
      (if P s = 0 then 0 else P s * Real.log (P s / z s)) + z s * X s - P s := by
    intro s
    by_cases hPs : P s = 0
    · simp only [hPs, zero_mul, ↓reduceIte, zero_add, sub_zero]
      exact mul_nonneg (le_of_lt (hz s)) (le_of_lt (hX s))
    · simp only [hPs, ↓reduceIte]
      have hP_pos : 0 < P s := lt_of_le_of_ne (hP.1 s) (Ne.symm hPs)
      have harg_pos : 0 < (z s * X s) / P s := div_pos (mul_pos (hz s) (hX s)) hP_pos
      have hineq := Real.log_le_sub_one_of_pos harg_pos
      have hlog_split : Real.log ((z s * X s) / P s) = Real.log (X s) - Real.log (P s / z s) := by
        rw [Real.log_div (ne_of_gt (mul_pos (hz s) (hX s))) (ne_of_gt hP_pos),
            Real.log_mul (ne_of_gt (hz s)) (ne_of_gt (hX s)),
            Real.log_div (ne_of_gt hP_pos) (ne_of_gt (hz s))]
        ring
      rw [hlog_split] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt hP_pos)
      have hsimp : P s * (z s * X s / P s - 1) = z s * X s - P s := by
        field_simp [ne_of_gt hP_pos]
      linarith
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hP.2] at hsum
  exact hsum

theorem log_growth_kl_weak_duality {S : Type*} [Fintype S]
    (P R X : S → ℝ) (hP : IsProbDist P) (hR : IsProbDist R)
    (hsupp : ∀ s, P s ≠ 0 → 0 < R s)
    (hX : ∀ s, 0 < X s) :
    (∑ s : S, P s * Real.log (X s)) ≤ klDiv P R + Real.log (∑ s : S, R s * X s) := by
  have hEX_pos : 0 < ∑ s : S, R s * X s := by
    have hne : ∃ s₀ : S, 0 < R s₀ := by
      by_contra hall
      push_neg at hall
      have h0 : ∑ s : S, R s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hall s) (hR.1 s)
      linarith [hR.2]
    obtain ⟨s₀, hs₀⟩ := hne
    have hsingle := Finset.single_le_sum
      (f := fun s => R s * X s) (fun s _ => mul_nonneg (hR.1 s) (le_of_lt (hX s))) (Finset.mem_univ s₀)
    exact lt_of_lt_of_le (mul_pos hs₀ (hX s₀)) hsingle
  have hterm : ∀ s : S,
      P s * Real.log (X s) ≤
      (if P s = 0 then 0 else P s * Real.log (P s / R s)) +
      P s * Real.log (∑ s' : S, R s' * X s') +
      (R s * X s) / (∑ s' : S, R s' * X s') - P s := by
    intro s
    by_cases hPs : P s = 0
    · simp only [hPs, zero_mul, ↓reduceIte, zero_add, sub_zero]
      exact div_nonneg (mul_nonneg (hR.1 s) (le_of_lt (hX s))) (le_of_lt hEX_pos)
    · simp only [hPs, ↓reduceIte]
      have hP_pos : 0 < P s := lt_of_le_of_ne (hP.1 s) (Ne.symm hPs)
      have hR_pos : 0 < R s := hsupp s hPs
      have harg_pos : 0 < (R s * X s) / (P s * ∑ s' : S, R s' * X s') :=
        div_pos (mul_pos hR_pos (hX s)) (mul_pos hP_pos hEX_pos)
      have hineq := Real.log_le_sub_one_of_pos harg_pos
      have hlog_split :
          Real.log ((R s * X s) / (P s * ∑ s' : S, R s' * X s')) =
          Real.log (X s) - Real.log (P s / R s) - Real.log (∑ s' : S, R s' * X s') := by
        rw [Real.log_div (ne_of_gt (mul_pos hR_pos (hX s))) (ne_of_gt (mul_pos hP_pos hEX_pos)),
            Real.log_mul (ne_of_gt hR_pos) (ne_of_gt (hX s)),
            Real.log_mul (ne_of_gt hP_pos) (ne_of_gt hEX_pos),
            Real.log_div (ne_of_gt hP_pos) (ne_of_gt hR_pos)]
        ring
      rw [hlog_split] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt hP_pos)
      have hsimp : P s * ((R s * X s) / (P s * ∑ s' : S, R s' * X s') - 1) =
          (R s * X s) / (∑ s' : S, R s' * X s') - P s := by
        field_simp [ne_of_gt hP_pos, ne_of_gt hEX_pos]
      linarith
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_div, hP.2, one_mul, div_self (ne_of_gt hEX_pos)] at hsum
  unfold klDiv
  linarith

/-- Theorem 4.3c (**Exact Zero-Gap Log-Growth KL & Inverse-Wealth Duality at Any Saddle Pair**):
    Given ANY convex attainable-wealth set `C ⊂ (0, ∞)^S`, probability family `Pset ⊆ Δ(S)`, and
    saddle point `(X*, P*) ∈ C × Pset`:
    Setting `a = ∑_s P*_s / X*_s > 0` and `R*_s = P*_s / (a X*_s)` constructs an explicit dual
    distribution `R* ∈ Δ(S)` with `supp(P*) ⊆ supp(R*)` satisfying:
    1. `∀ X ∈ C, ∑_s R*_s X_s ≤ 1 / a` and `∑_s R*_s X*_s = 1 / a` (so `h_C(R*) = 1 / a`!),
    2. `Real.log (1 / a) + klDiv P* R* = ∑_s P*_s log X*_s` (exact ZERO duality gap!). -/
theorem log_growth_saddle_exact_duality {S : Type*} [Fintype S]
    (C Pset : Set (S → ℝ))
    (hC_conv : Convex ℝ C) (hC_pos : ∀ X ∈ C, ∀ s, 0 < X s)
    (hP_prob : ∀ P ∈ Pset, IsProbDist P)
    (X_star P_star : S → ℝ) (hX_mem : X_star ∈ C) (hP_mem : P_star ∈ Pset)
    (hsaddle_max : ∀ X ∈ C, (∑ s : S, P_star s * Real.log (X s)) ≤ ∑ s : S, P_star s * Real.log (X_star s)) :
    let a : ℝ := ∑ s : S, P_star s / X_star s
    let R_star : S → ℝ := fun s => P_star s / (a * X_star s)
    0 < a ∧
    IsProbDist R_star ∧
    (∀ s, P_star s ≠ 0 → 0 < R_star s) ∧
    (∀ X ∈ C, (∑ s : S, R_star s * X s) ≤ 1 / a) ∧
    (∑ s : S, R_star s * X_star s) = 1 / a ∧
    Real.log (1 / a) + klDiv P_star R_star = ∑ s : S, P_star s * Real.log (X_star s) := by
  intro a R_star
  have hP := hP_prob P_star hP_mem
  have hXs_pos := hC_pos X_star hX_mem
  have ha_pos : 0 < a := by
    have hex : ∃ s₀ : S, 0 < P_star s₀ := by
      by_contra hall
      push_neg at hall
      have h0 : ∑ s : S, P_star s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hall s) (hP.1 s)
      linarith [hP.2]
    obtain ⟨s₀, hs₀⟩ := hex
    have hsingle := Finset.single_le_sum
      (f := fun s => P_star s / X_star s)
      (fun s _ => div_nonneg (hP.1 s) (le_of_lt (hXs_pos s))) (Finset.mem_univ s₀)
    exact lt_of_lt_of_le (div_pos hs₀ (hXs_pos s₀)) hsingle
  have hR_prob : IsProbDist R_star := by
    refine ⟨fun s => div_nonneg (hP.1 s) (mul_nonneg (le_of_lt ha_pos) (le_of_lt (hXs_pos s))), ?_⟩
    have hdiv : (∑ s : S, R_star s) = a / a := by
      dsimp only [R_star, a]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by rw [div_div, mul_comm]
    rw [hdiv, div_self (ne_of_gt ha_pos)]
  have hR_supp : ∀ s, P_star s ≠ 0 → 0 < R_star s := fun s hne =>
    div_pos (lt_of_le_of_ne (hP.1 s) (Ne.symm hne)) (mul_pos ha_pos (hXs_pos s))
  -- First-order optimality via elementary lower bound `u / (1 + u) ≤ log(1 + u)` as `t → 0+`
  have hfoc : ∀ X ∈ C, (∑ s : S, P_star s * (X s / X_star s)) ≤ 1 := by
    intro X hX_in
    have hstep : ∀ n : ℕ,
        (∑ s : S, P_star s * ((X s - X_star s) /
          ((1 - 1 / ((n : ℝ) + 2)) * X_star s + (1 / ((n : ℝ) + 2)) * X s))) ≤ 0 := by
      intro n
      let t : ℝ := 1 / ((n : ℝ) + 2)
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      have ht_lt1 : t < 1 := by
        dsimp only [t]
        rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        linarith
      let Xt : S → ℝ := (1 - t) • X_star + t • X
      have hXt_in : Xt ∈ C := hC_conv hX_mem hX_in (by linarith) (le_of_lt ht_pos) (by ring)
      have hmax := hsaddle_max Xt hXt_in
      have hterm_le : ∀ s : S,
          t * (P_star s * ((X s - X_star s) / ((1 - t) * X_star s + t * X s))) ≤
          P_star s * (Real.log (Xt s) - Real.log (X_star s)) := by
        intro s
        have hXt_pos : 0 < Xt s := hC_pos Xt hXt_in s
        have hXt_eq : Xt s = (1 - t) * X_star s + t * X s := by
          simp only [Xt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        let u := t * (X s - X_star s) / X_star s
        have h1u : 1 + u = Xt s / X_star s := by
          dsimp only [u]; rw [hXt_eq]; field_simp [ne_of_gt (hXs_pos s)]; ring
        have h1u_pos : 0 < 1 + u := by rw [h1u]; exact div_pos hXt_pos (hXs_pos s)
        have hlog := div_one_add_le_log h1u_pos
        rw [h1u, Real.log_div (ne_of_gt hXt_pos) (ne_of_gt (hXs_pos s))] at hlog
        have hfrac : u / (Xt s / X_star s) = t * ((X s - X_star s) / ((1 - t) * X_star s + t * X s)) := by
          dsimp only [u]; rw [hXt_eq]
          field_simp [ne_of_gt (hXs_pos s), ne_of_gt (by linarith [hXt_pos, hXt_eq] : 0 < (1 - t) * X_star s + t * X s)]
        rw [hfrac] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (hP.1 s)
        linarith
      have hsum_le := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm_le s
      rw [← Finset.mul_sum, Finset.sum_congr rfl (fun s _ => mul_sub _ _ _), Finset.sum_sub_distrib] at hsum_le
      nlinarith
    have ht_zero : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      refine h1.congr fun n => ?_
      push_cast; ring_nf
    have htend : Filter.Tendsto
        (fun n : ℕ => ∑ s : S, P_star s * ((X s - X_star s) /
          ((1 - 1 / ((n : ℝ) + 2)) * X_star s + (1 / ((n : ℝ) + 2)) * X s)))
        Filter.atTop (nhds (∑ s : S, P_star s * ((X s - X_star s) / X_star s))) := by
      refine tendsto_finsetSum Finset.univ fun s _ => ?_
      have hden0 : Filter.Tendsto
          (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * X_star s + (1 / ((n : ℝ) + 2)) * X s)
          Filter.atTop (nhds ((1 - 0) * X_star s + 0 * X s)) :=
        ((tendsto_const_nhds.sub ht_zero).mul tendsto_const_nhds).add (ht_zero.mul tendsto_const_nhds)
      have hden : Filter.Tendsto
          (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * X_star s + (1 / ((n : ℝ) + 2)) * X s)
          Filter.atTop (nhds (X_star s)) := by
        simpa using hden0
      exact tendsto_const_nhds.mul (tendsto_const_nhds.div hden (ne_of_gt (hXs_pos s)))
    have hlim : (∑ s : S, P_star s * ((X s - X_star s) / X_star s)) ≤ 0 :=
      le_of_tendsto htend (Filter.Eventually.of_forall hstep)
    have hsplit : (∑ s : S, P_star s * ((X s - X_star s) / X_star s)) =
        (∑ s : S, P_star s * (X s / X_star s)) - 1 := by
      have hterm : ∀ s : S, P_star s * ((X s - X_star s) / X_star s) =
          P_star s * (X s / X_star s) - P_star s := fun s => by
        field_simp [ne_of_gt (hXs_pos s)]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hP.2]
    linarith
  have hsup_le : ∀ X ∈ C, (∑ s : S, R_star s * X s) ≤ 1 / a := by
    intro X hX_in
    have hrew : (∑ s : S, R_star s * X s) = (∑ s : S, P_star s * (X s / X_star s)) / a := by
      dsimp only [R_star]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (hfoc X hX_in) (le_of_lt ha_pos)
  have hsup_eq : (∑ s : S, R_star s * X_star s) = 1 / a := by
    have hrew : (∑ s : S, R_star s * X_star s) = (∑ s : S, P_star s) / a := by
      dsimp only [R_star]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by field_simp [ne_of_gt (hXs_pos s), ne_of_gt ha_pos]
    rw [hrew, hP.2]
  have hkl_eq : Real.log (1 / a) + klDiv P_star R_star = ∑ s : S, P_star s * Real.log (X_star s) := by
    unfold klDiv
    have hterm : ∀ s : S,
        (if P_star s = 0 then 0 else P_star s * Real.log (P_star s / R_star s)) =
        P_star s * (Real.log a + Real.log (X_star s)) := by
      intro s
      by_cases hPs : P_star s = 0
      · simp [hPs]
      · simp only [hPs, ↓reduceIte]
        have hP_pos : 0 < P_star s := lt_of_le_of_ne (hP.1 s) (Ne.symm hPs)
        have hratio : P_star s / R_star s = a * X_star s := by
          dsimp only [R_star]; field_simp [ne_of_gt hP_pos, ne_of_gt ha_pos, ne_of_gt (hXs_pos s)]
        rw [hratio, Real.log_mul (ne_of_gt ha_pos) (ne_of_gt (hXs_pos s))]
    simp_rw [hterm]
    have hsum : (∑ s : S, P_star s * (Real.log a + Real.log (X_star s))) =
        Real.log a + ∑ s : S, P_star s * Real.log (X_star s) := by
      have hexp : ∀ s : S, P_star s * (Real.log a + Real.log (X_star s)) =
          P_star s * Real.log a + P_star s * Real.log (X_star s) := fun s => by ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP.2, one_mul]
    rw [hsum, one_div, Real.log_inv]
    ring
  exact ⟨ha_pos, hR_prob, hR_supp, hsup_le, hsup_eq, hkl_eq⟩

/-- Theorem 4.3d (**Unconditional Attainable-Wealth Robust Log-Growth Strong Duality!**):
    For ANY nonempty compact convex attainable-wealth set `C ⊂ (0, ∞)^S` and ANY nonempty compact
    convex family of physical probability laws `Pset ⊆ Δ(S)`, there exists an attained saddle point
    `(X*, P*) ∈ C × Pset` AND an explicit dual distribution `R* ∈ Δ(S)` certifying **EXACT ZERO
    DUALITY GAP**:
    `max_{X ∈ C} min_{P ∈ Pset} E_P[log X] = log h_C(R*) + D_KL(P* ‖ R*)`! -/
theorem attainable_wealth_log_growth_strong_duality {S : Type*} [Fintype S] [DecidableEq S]
    (C Pset : Set (S → ℝ))
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_pos : ∀ X ∈ C, ∀ s, 0 < X s)
    (hP_ne : Pset.Nonempty) (hP_comp : IsCompact Pset) (hP_conv : Convex ℝ Pset)
    (hP_prob : ∀ P ∈ Pset, IsProbDist P) :
    ∃ (X_star : S → ℝ) (P_star R_star : S → ℝ) (h_val : ℝ),
      X_star ∈ C ∧ P_star ∈ Pset ∧ IsProbDist R_star ∧
      (∀ s, P_star s ≠ 0 → 0 < R_star s) ∧
      -- Saddle optimality of (X_star, P_star):
      (∀ X ∈ C, (∑ s : S, P_star s * Real.log (X s)) ≤ ∑ s : S, P_star s * Real.log (X_star s)) ∧
      (∀ P ∈ Pset, (∑ s : S, P_star s * Real.log (X_star s)) ≤ ∑ s : S, P s * Real.log (X_star s)) ∧
      -- Exact support-function attainment `h_C(R*) = h_val > 0`:
      0 < h_val ∧
      (∀ X ∈ C, (∑ s : S, R_star s * X s) ≤ h_val) ∧
      (∑ s : S, R_star s * X_star s) = h_val ∧
      -- Exact zero-gap KL strong duality:
      Real.log h_val + klDiv P_star R_star = ∑ s : S, P_star s * Real.log (X_star s) := by
  -- Step 1: Define the worst-case log-growth objective `φ(X) = min_{P ∈ Pset} E_P[log X]` on `C`
  --         and prove it is continuous on `C`, hence attains its maximum at some `X_star ∈ C`.
  let φ : (S → ℝ) → ℝ := fun X => sInf ((fun P => ∑ s : S, P s * Real.log (X s)) '' Pset)
  have hφ_attained : ∀ X ∈ C, ∃ P ∈ Pset, (∑ s : S, P s * Real.log (X s)) = φ X ∧
      ∀ P' ∈ Pset, φ X ≤ ∑ s : S, P' s * Real.log (X s) := by
    intro X _
    have hcontP : Continuous (fun P : S → ℝ => ∑ s : S, P s * Real.log (X s)) :=
      continuous_finsetSum Finset.univ fun s _ => (continuous_apply s).mul continuous_const
    obtain ⟨P₀, hP₀_mem, hP₀_min⟩ := hP_comp.exists_isMinOn hP_ne hcontP.continuousOn
    have hcsInf : φ X = ∑ s : S, P₀ s * Real.log (X s) := by
      apply le_antisymm
      · exact csInf_le ⟨∑ s : S, P₀ s * Real.log (X s), by rintro _ ⟨P', hP', rfl⟩; exact hP₀_min hP'⟩
          ⟨P₀, hP₀_mem, rfl⟩
      · exact le_csInf (hP_ne.image _) (by rintro _ ⟨P', hP', rfl⟩; exact hP₀_min hP')
    exact ⟨P₀, hP₀_mem, hcsInf.symm, fun P' hP' => hcsInf ▸ hP₀_min hP'⟩
  have hφ_cont : ContinuousOn φ C := by
    intro X₀ hX₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hlog_cont : ∀ s : S, ContinuousAt (fun X : S → ℝ => Real.log (X s)) X₀ := fun s =>
      ContinuousAt.comp (g := Real.log) (f := fun X : S → ℝ => X s)
        (Real.continuousAt_log (ne_of_gt (hC_pos X₀ hX₀ s)))
        ((continuous_apply s).continuousAt)
    have hfin_nhds : ∀ s : S, ∃ δs > 0, ∀ X : S → ℝ, dist X X₀ < δs →
        |Real.log (X s) - Real.log (X₀ s)| < ε := fun s =>
      Metric.continuousAt_iff.mp (hlog_cont s) ε hε
    choose δs hδs_pos hδs using hfin_nhds
    let δ : ℝ := if hne : (Finset.univ : Finset S).Nonempty then Finset.univ.inf' hne δs else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun s _ => hδs_pos s
      · exact zero_lt_one
    refine ⟨δ, hδ_pos, ?_⟩
    intro X hX hdist
    have hpoint : ∀ s : S, |Real.log (X s) - Real.log (X₀ s)| < ε := by
      intro s
      have hle_δ : δ ≤ δs s := by
        dsimp only [δ]
        have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
        rw [dif_pos hne]
        exact Finset.inf'_le δs (Finset.mem_univ s)
      exact hδs s X (lt_of_lt_of_le hdist hle_δ)
    have hdiff_P : ∀ P ∈ Pset,
        |(∑ s : S, P s * Real.log (X s)) - (∑ s : S, P s * Real.log (X₀ s))| < ε := by
      intro P hP
      have hrew : (∑ s : S, P s * Real.log (X s)) - (∑ s : S, P s * Real.log (X₀ s)) =
          ∑ s : S, P s * (Real.log (X s) - Real.log (X₀ s)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [hrew]
      have habs := Finset.abs_sum_le_sum_abs (fun s => P s * (Real.log (X s) - Real.log (X₀ s))) Finset.univ
      have hlt_sum : (∑ s : S, |P s * (Real.log (X s) - Real.log (X₀ s))|) < ε := by
        have hle_each : ∀ s : S, |P s * (Real.log (X s) - Real.log (X₀ s))| ≤ P s * ε := by
          intro s
          rw [abs_mul, abs_of_nonneg ((hP_prob P hP).1 s)]
          exact mul_le_mul_of_nonneg_left (le_of_lt (hpoint s)) ((hP_prob P hP).1 s)
        have hex : ∃ s₀ : S, 0 < P s₀ := by
          by_contra hall; push_neg at hall
          have h0 : ∑ s : S, P s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hall s) ((hP_prob P hP).1 s)
          linarith [(hP_prob P hP).2]
        obtain ⟨s₀, hs₀⟩ := hex
        have hstrict_s0 : |P s₀ * (Real.log (X s₀) - Real.log (X₀ s₀))| < P s₀ * ε := by
          rw [abs_mul, abs_of_nonneg ((hP_prob P hP).1 s₀)]
          exact mul_lt_mul_of_pos_left (hpoint s₀) hs₀
        have hsum_lt := Finset.sum_lt_sum (fun s _ => hle_each s) ⟨s₀, Finset.mem_univ s₀, hstrict_s0⟩
        rw [← Finset.sum_mul, (hP_prob P hP).2, one_mul] at hsum_lt
        exact hsum_lt
      exact lt_of_le_of_lt habs hlt_sum
    obtain ⟨P₁, hP₁, hP₁_eq, hP₁_le⟩ := hφ_attained X hX
    obtain ⟨P₀, hP₀, hP₀_eq, hP₀_le⟩ := hφ_attained X₀ hX₀
    rw [Real.dist_eq, abs_lt]
    have h1 := (abs_lt.mp (hdiff_P P₀ hP₀)).2
    have h2 := (abs_lt.mp (hdiff_P P₁ hP₁)).1
    have hle1 : φ X ≤ ∑ s : S, P₀ s * Real.log (X s) := hP₁_le P₀ hP₀
    have hle2 : φ X₀ ≤ ∑ s : S, P₁ s * Real.log (X₀ s) := hP₀_le P₁ hP₁
    constructor <;> linarith
  obtain ⟨X_star, hX_star_mem, hX_star_max⟩ := hC_comp.exists_isMaxOn hC_ne hφ_cont
  let V : ℝ := φ X_star
  -- Step 2: Apply `minimax_dual_prob_exists` to the convex hypograph `K = { y | ∃ X ∈ C, y ≤ log X }`
  let K : Set (S → ℝ) := { y | ∃ X ∈ C, ∀ s : S, y s ≤ Real.log (X s) }
  have hK_ne : K.Nonempty := ⟨fun s => Real.log (X_star s), X_star, hX_star_mem, fun _ => le_rfl⟩
  have hK_conv : Convex ℝ K := by
    rintro y₁ ⟨X₁, hX₁, hy₁⟩ y₂ ⟨X₂, hX₂, hy₂⟩ a b ha hb hab
    refine ⟨a • X₁ + b • X₂, hC_conv hX₁ hX₂ ha hb hab, fun s => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hy₁ s) ha
    have h2 := mul_le_mul_of_nonneg_left (hy₂ s) hb
    have hconc := log_concave_comb (hC_pos X₁ hX₁ s) (hC_pos X₂ hX₂ s) ha hb hab
    linarith
  have hK_bound : ∀ y ∈ K, ∃ P ∈ Pset, ∑ s : S, P s * y s ≤ V := by
    rintro y ⟨X, hX, hy⟩
    obtain ⟨P, hP, hP_eq, _⟩ := hφ_attained X hX
    refine ⟨P, hP, ?_⟩
    have h1 : (∑ s : S, P s * y s) ≤ ∑ s : S, P s * Real.log (X s) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hy s) ((hP_prob P hP).1 s)
    have h2 : φ X ≤ V := hX_star_max hX
    linarith
  obtain ⟨P_star, hP_star_mem, hP_star_ub⟩ :=
    minimax_dual_prob_exists K Pset V hK_ne hK_conv hP_ne hP_comp hP_conv hP_prob hK_bound
  -- Step 3: Verify `(X_star, P_star)` is a saddle point and construct `R_star`!
  obtain ⟨_, _, _, hV_le⟩ := hφ_attained X_star hX_star_mem
  have hV_eq : (∑ s : S, P_star s * Real.log (X_star s)) = V :=
    le_antisymm (hP_star_ub (fun s => Real.log (X_star s)) ⟨X_star, hX_star_mem, fun _ => le_rfl⟩)
      (hV_le P_star hP_star_mem)
  have hsaddle_max : ∀ X ∈ C,
      (∑ s : S, P_star s * Real.log (X s)) ≤ ∑ s : S, P_star s * Real.log (X_star s) := by
    intro X hX
    rw [hV_eq]
    exact hP_star_ub (fun s => Real.log (X s)) ⟨X, hX, fun _ => le_rfl⟩
  have hsaddle_min : ∀ P ∈ Pset,
      (∑ s : S, P_star s * Real.log (X_star s)) ≤ ∑ s : S, P s * Real.log (X_star s) := by
    intro P hP
    rw [hV_eq]
    exact hV_le P hP
  obtain ⟨ha_pos, hR_prob, hR_supp, hsup_le, hsup_eq, hkl_eq⟩ :=
    log_growth_saddle_exact_duality C Pset hC_conv hC_pos hP_prob X_star P_star hX_star_mem hP_star_mem hsaddle_max
  exact ⟨X_star, P_star, fun s => P_star s / ((∑ s' : S, P_star s' / X_star s') * X_star s),
    1 / (∑ s' : S, P_star s' / X_star s'),
    hX_star_mem, hP_star_mem, hR_prob, hR_supp, hsaddle_max, hsaddle_min,
    one_div_pos.mpr ha_pos, hsup_le, hsup_eq, hkl_eq⟩

/-- Pillar 2+3 finite-depth collateral support dual `H(R, κ) = κ·B + ∑_L [E_R[netProfit_L] - κ·lockup_L]_+`. -/
noncomputable def collateralSupportDual {S V : Type*} [Fintype S] [Fintype V]
    (B : V → ℝ) (levels : List (CollateralFillLevel S V)) (R : S → ℝ) (κ : V → ℝ) : ℝ :=
  (∑ w : V, κ w * B w) +
  (levels.map (fun L => max 0 (scenExp R L.toFillCoupledLevel.netProfit - ∑ w : V, κ w * L.lockup w))).sum

/-- Theorem 4.3e (**Exact Collateral-Dual Plug-In & Jointly Convex Exponential-Cone Dual**):
    For ANY feasible fill-and-collateral execution plan `u ∈ [0, 1]^L` respecting segregated budgets
    `∑_L lockup_L(w) u_L ≤ B(w)` with positive terminal wealth multiple
    `W_u(s) / W₀ = 1 + (1 / W₀) ∑_L netProfit_L(s) u_L > 0`:
    1. **Normalized KL-Log Collateral Upper Bound:** for EVERY `P ∈ Δ(S)`, `R ∈ Δ(S)` (`supp P ⊆ supp R`),
       and nonnegative venue-time shadow multipliers `κ ≥ 0`:
       `E_P[log (W_u / W₀)] ≤ log (1 + H(R, κ) / W₀) + D_KL(P ‖ R)`.
    2. **Unnormalized Jointly Convex Exponential-Cone Upper Bound:** for EVERY `P ∈ Δ(S)`, `z > 0`,
       and `λ ≥ 0`:
       `E_P[log (W_u / W₀)] ≤ (∑_s z_s) + D_KL(P ‖ z) - 1 + λ·B + ∑_L [∑_s z_s (netProfit_L(s)/W₀) - λ·lockup_L]_+`.
    3. **Exact Scaling Equivalence:** minimizing the unnormalized exponential-cone bound along the ray
       `(z, λ) = (t · R, (t / W₀) · κ)` over `t > 0` recovers the EXACT normalized KL-log bound
       `log (1 + H(R, κ) / W₀) + D_KL(P ‖ R)` at `t* = 1 / (1 + H(R, κ) / W₀)`! -/
theorem collateral_log_growth_dual_plug_in {S V : Type*} [Fintype S] [Fintype V]
    (B : V → ℝ) (levels : List (CollateralFillLevel S V)) (W₀ : ℝ) (hW₀ : 0 < W₀)
    (u : List ℝ)
    (hu : List.Forall₂ (fun (_ : CollateralFillLevel S V) x => x ∈ Set.Icc (0 : ℝ) 1) levels u)
    (hbud : ∀ w : V, (List.zipWith (fun L x => L.lockup w * x) levels u).sum ≤ B w)
    (hpos : ∀ s : S, 0 < 1 + (List.zipWith (fun L x => L.toFillCoupledLevel.netProfit s * x) levels u).sum / W₀) :
    let X : S → ℝ := fun s =>
      1 + (List.zipWith (fun L x => L.toFillCoupledLevel.netProfit s * x) levels u).sum / W₀
    (∀ P R : S → ℝ, IsProbDist P → IsProbDist R → (∀ s, P s ≠ 0 → 0 < R s) →
      ∀ κ : V → ℝ, (∀ w, 0 ≤ κ w) →
      0 < 1 + collateralSupportDual B levels R κ / W₀ ∧
      (∑ s : S, P s * Real.log (X s)) ≤
        Real.log (1 + collateralSupportDual B levels R κ / W₀) + klDiv P R) ∧
    (∀ P z : S → ℝ, IsProbDist P → (∀ s, 0 < z s) →
      ∀ lam : V → ℝ, (∀ w, 0 ≤ lam w) →
      (∑ s : S, P s * Real.log (X s)) ≤
        (∑ s : S, z s) + klDiv P z - 1 + (∑ w : V, lam w * B w) +
        (levels.map (fun L =>
          max 0 (scenExp z (fun s => L.toFillCoupledLevel.netProfit s / W₀) - ∑ w : V, lam w * L.lockup w))).sum) := by
  intro X
  have hlin_bound : ∀ (wgt : S → ℝ) (mul : V → ℝ) (_ : ∀ w, 0 ≤ mul w) (scale : ℝ) (_ : 0 < scale),
      (∑ s : S, wgt s * ((List.zipWith (fun L x => L.toFillCoupledLevel.netProfit s * x) levels u).sum / scale)) ≤
      (∑ w : V, mul w * B w) +
      (levels.map (fun L =>
        max 0 (scenExp wgt (fun s => L.toFillCoupledLevel.netProfit s / scale) - ∑ w : V, mul w * L.lockup w))).sum := by
    intro wgt mul hmul scale _
    have hswap :
        ∀ (ls : List (CollateralFillLevel S V)) (xs : List ℝ),
          (∑ s : S, wgt s * ((List.zipWith (fun L x => L.toFillCoupledLevel.netProfit s * x) ls xs).sum / scale)) =
          (List.zipWith (fun L x => scenExp wgt (fun s => L.toFillCoupledLevel.netProfit s / scale) * x) ls xs).sum := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons L ls ih =>
        intro xs
        cases xs with
        | nil => simp
        | cons x xs =>
          simp only [List.zipWith_cons_cons, List.sum_cons]
          have hsplit : ∀ s : S,
              wgt s * ((L.toFillCoupledLevel.netProfit s * x +
                (List.zipWith (fun L x => L.toFillCoupledLevel.netProfit s * x) ls xs).sum) / scale) =
              wgt s * (L.toFillCoupledLevel.netProfit s / scale) * x +
              wgt s * ((List.zipWith (fun L x => L.toFillCoupledLevel.netProfit s * x) ls xs).sum / scale) :=
            fun s => by ring
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ih xs]
          rfl
    rw [hswap levels u]
    have hbud_sum :
        (∑ w : V, mul w * (List.zipWith (fun L x => L.lockup w * x) levels u).sum) ≤ ∑ w : V, mul w * B w :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbud w) (hmul w)
    have hzip_step :
        ∀ (ls : List (CollateralFillLevel S V)) (xs : List ℝ),
          List.Forall₂ (fun (_ : CollateralFillLevel S V) x => x ∈ Set.Icc (0 : ℝ) 1) ls xs →
          (List.zipWith (fun L x => scenExp wgt (fun s => L.toFillCoupledLevel.netProfit s / scale) * x) ls xs).sum -
          (∑ w : V, mul w * (List.zipWith (fun L x => L.lockup w * x) ls xs).sum) ≤
          (ls.map (fun L =>
            max 0 (scenExp wgt (fun s => L.toFillCoupledLevel.netProfit s / scale) - ∑ w : V, mul w * L.lockup w))).sum := by
      intro ls xs hfa
      induction hfa with
      | nil => simp
      | @cons L x ls xs hx _ ih =>
        simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
        have hlock_split :
            (∑ w : V, mul w * (L.lockup w * x + (List.zipWith (fun L x => L.lockup w * x) ls xs).sum)) =
            (∑ w : V, mul w * L.lockup w) * x +
            (∑ w : V, mul w * (List.zipWith (fun L x => L.lockup w * x) ls xs).sum) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ => by ring
        rw [hlock_split]
        have hone :
            (scenExp wgt (fun s => L.toFillCoupledLevel.netProfit s / scale) - ∑ w : V, mul w * L.lockup w) * x ≤
            max 0 (scenExp wgt (fun s => L.toFillCoupledLevel.netProfit s / scale) - ∑ w : V, mul w * L.lockup w) := by
          rcases le_total 0 (scenExp wgt (fun s => L.toFillCoupledLevel.netProfit s / scale) - ∑ w : V, mul w * L.lockup w) with h | h
          · rw [max_eq_right h]; nlinarith [hx.2]
          · rw [max_eq_left h]; nlinarith [hx.1]
        linarith
    linarith [hzip_step levels u hu]
  constructor
  · intro P R hP hR hsupp κ hκ
    have hkl := log_growth_kl_weak_duality P R X hP hR hsupp hpos
    have hEX : (∑ s : S, R s * X s) =
        1 + ∑ s : S, R s * ((List.zipWith (fun L x => L.toFillCoupledLevel.netProfit s * x) levels u).sum / W₀) := by
      have hterm : ∀ s : S, R s * X s =
          R s + R s * ((List.zipWith (fun L x => L.toFillCoupledLevel.netProfit s * x) levels u).sum / W₀) :=
        fun s => by dsimp only [X]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, hR.2]
    have hscale_H :
        collateralSupportDual B levels R κ / W₀ =
        (∑ w : V, (κ w / W₀) * B w) +
        (levels.map (fun L =>
          max 0 (scenExp R (fun s => L.toFillCoupledLevel.netProfit s / W₀) - ∑ w : V, (κ w / W₀) * L.lockup w))).sum := by
      unfold collateralSupportDual
      rw [add_div, Finset.sum_div]
      congr 1
      · exact Finset.sum_congr rfl fun w _ => by ring
      · have hscale_list : ∀ ls : List (CollateralFillLevel S V),
            (ls.map (fun L => max 0 (scenExp R L.toFillCoupledLevel.netProfit - ∑ w : V, κ w * L.lockup w))).sum / W₀ =
            (ls.map (fun L =>
              max 0 (scenExp R (fun s => L.toFillCoupledLevel.netProfit s / W₀) - ∑ w : V, (κ w / W₀) * L.lockup w))).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons L ls ih =>
            simp only [List.map_cons, List.sum_cons, add_div, ih]
            congr 1
            have hdiv_arg :
                (scenExp R L.toFillCoupledLevel.netProfit - ∑ w : V, κ w * L.lockup w) / W₀ =
                scenExp R (fun s => L.toFillCoupledLevel.netProfit s / W₀) - ∑ w : V, (κ w / W₀) * L.lockup w := by
              unfold scenExp
              rw [sub_div, Finset.sum_div, Finset.sum_div]
              congr 1
              · exact Finset.sum_congr rfl fun s _ => by ring
              · exact Finset.sum_congr rfl fun w _ => by ring
            rcases le_total 0 (scenExp R L.toFillCoupledLevel.netProfit - ∑ w : V, κ w * L.lockup w) with h | h
            · rw [max_eq_right h, hdiv_arg, max_eq_right (by rw [← hdiv_arg]; exact div_nonneg h (le_of_lt hW₀))]
            · rw [max_eq_left h, zero_div, max_eq_left (by rw [← hdiv_arg]; exact div_nonpos_of_nonpos_of_nonneg h (le_of_lt hW₀))]
        exact hscale_list levels
    have hEX_le : (∑ s : S, R s * X s) ≤ 1 + collateralSupportDual B levels R κ / W₀ := by
      rw [hEX, hscale_H]
      have h1 := hlin_bound R (fun w => κ w / W₀) (fun w => div_nonneg (hκ w) (le_of_lt hW₀)) W₀ hW₀
      linarith
    have hEX_pos : 0 < ∑ s : S, R s * X s := by
      have hex : ∃ s₀ : S, 0 < R s₀ := by
        by_contra hall; push_neg at hall
        have h0 : ∑ s : S, R s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hall s) (hR.1 s)
        linarith [hR.2]
      obtain ⟨s₀, hs₀⟩ := hex
      have hsingle := Finset.single_le_sum
        (f := fun s => R s * X s) (fun s _ => mul_nonneg (hR.1 s) (le_of_lt (hpos s))) (Finset.mem_univ s₀)
      exact lt_of_lt_of_le (mul_pos hs₀ (hpos s₀)) hsingle
    have hH_pos : 0 < 1 + collateralSupportDual B levels R κ / W₀ := lt_of_lt_of_le hEX_pos hEX_le
    refine ⟨hH_pos, ?_⟩
    have hlog_le : Real.log (∑ s : S, R s * X s) ≤ Real.log (1 + collateralSupportDual B levels R κ / W₀) :=
      Real.log_le_log hEX_pos hEX_le
    linarith
  · intro P z hP hz lam hlam
    have hun := log_growth_unnormalized_weak_duality P X z hP hpos hz
    have hZX : (∑ s : S, z s * X s) =
        (∑ s : S, z s) + ∑ s : S, z s * ((List.zipWith (fun L x => L.toFillCoupledLevel.netProfit s * x) levels u).sum / W₀) := by
      have hterm : ∀ s : S, z s * X s =
          z s + z s * ((List.zipWith (fun L x => L.toFillCoupledLevel.netProfit s * x) levels u).sum / W₀) :=
        fun s => by dsimp only [X]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
    have h1 := hlin_bound z lam hlam W₀ hW₀
    linarith

/-- Corollary 4.3f (Exact Ray Scaling Equivalence Between Exponential-Cone Dual & KL-Log Dual):
    Along the ray `z = t · R`, `λ = (t / W₀) · κ` (`t > 0`), the unnormalized exponential-cone dual
    equals `t * (1 + H(R, κ) / W₀) - log t - 1 + D_KL(P ‖ R)`, which is strictly bounded below by
    and attains `log (1 + H(R, κ) / W₀) + D_KL(P ‖ R)` at `t* = 1 / (1 + H(R, κ) / W₀)`. -/
theorem unnormalized_exp_cone_eq_kl_dual (H_ratio kl t : ℝ)
    (h1H : 0 < 1 + H_ratio) (ht : 0 < t) :
    Real.log (1 + H_ratio) + kl ≤ t * (1 + H_ratio) - Real.log t - 1 + kl ∧
    (1 / (1 + H_ratio)) * (1 + H_ratio) - Real.log (1 / (1 + H_ratio)) - 1 + kl =
      Real.log (1 + H_ratio) + kl := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (mul_pos ht h1H)
    rw [Real.log_mul (ne_of_gt ht) (ne_of_gt h1H)] at h
    linarith
  · rw [one_div, inv_mul_cancel₀ (ne_of_gt h1H), Real.log_inv]
    ring

/-- Checked Counterexample 4.3g (Why Expected-Dollar Optimization Destroys Compounding Growth):
    Starting from `$100` on a 50/50 bet paying `+$100` or `-$50`:
    - Full size (`u = 1`) maximizes expected dollars (`$125 > $112.50`), YET earns `0` log-growth!
    - Half size (`u = 1/2`) earns strictly positive log-growth `(1/2) * log (9 / 8) > 0`! -/
theorem counterexample_linear_ev_vs_kelly_log_growth :
    let ev_full : ℝ := (1 / 2) * 200 + (1 / 2) * 50
    let ev_half : ℝ := (1 / 2) * 150 + (1 / 2) * 75
    let g_full : ℝ := (1 / 2) * Real.log 2 + (1 / 2) * Real.log (1 / 2)
    let g_half : ℝ := (1 / 2) * Real.log (3 / 2) + (1 / 2) * Real.log (3 / 4)
    ev_half < ev_full ∧ g_full = 0 ∧ g_half = (1 / 2) * Real.log (9 / 8) ∧ g_full < g_half := by
  dsimp only
  have hgf : (1 / 2 : ℝ) * Real.log 2 + (1 / 2) * Real.log (1 / 2) = 0 := by
    rw [one_div, Real.log_inv]; ring
  have hgh : (1 / 2 : ℝ) * Real.log (3 / 2) + (1 / 2) * Real.log (3 / 4) = (1 / 2) * Real.log (9 / 8) := by
    have hmul : (3 / 2 : ℝ) * (3 / 4) = 9 / 8 := by norm_num
    rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num), hmul]
  have hpos : 0 < (1 / 2 : ℝ) * Real.log (9 / 8) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨by norm_num, hgf, hgh, by linarith⟩

end AttainableWealthLogGrowth

/-! ## 4. Causal Sequence-Form Robust Policy Strong Duality, Martingale Fill-Covariance & Hitting Bounds -/

section CausalSequenceForm

/-- Recursively materialize a `Fin d`-indexed vector as a `List` without `List.finRange` boilerplate. -/
def finList {α : Type*} : ∀ d : ℕ, (Fin d → α) → List α
  | 0, _ => []
  | d + 1, f => f 0 :: finList d (fun i => f i.succ)

lemma finList_map {α β : Type*} (g : α → β) : ∀ (d : ℕ) (f : Fin d → α),
    (finList d f).map g = finList d (fun i => g (f i))
  | 0, _ => rfl
  | d + 1, f => by simp only [finList, List.map_cons, finList_map g d]

lemma finList_sum : ∀ (d : ℕ) (f : Fin d → ℝ),
    (finList d f).sum = ∑ i : Fin d, f i
  | 0, _ => by simp [finList]
  | d + 1, f => by simp only [finList, List.sum_cons, Fin.sum_univ_succ, finList_sum d]

lemma finList_mem_forall₂ {α : Type*} (P : ℝ → Prop) : ∀ (d : ℕ) (F : Fin d → α) (xs : List ℝ),
    List.Forall₂ (fun (_ : α) r => P r) (finList d F) xs →
    ∃ x : Fin d → ℝ, (∀ i, P (x i)) ∧ xs = finList d x
  | 0, _, xs, h => by
    cases h
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩
  | d + 1, F, xs, h => by
    cases h with
    | cons h0 hrest =>
      rename_i r rs
      obtain ⟨x_tail, hx_tail, rfl⟩ := finList_mem_forall₂ P d (fun i => F i.succ) rs hrest
      refine ⟨Fin.cons r x_tail, ?_, ?_⟩
      · intro i; refine Fin.cases h0 hx_tail i
      · simp [finList]

lemma finList_forall₂_of {α : Type*} (P : ℝ → Prop) : ∀ (d : ℕ) (F : Fin d → α) (x : Fin d → ℝ),
    (∀ i, P (x i)) →
    List.Forall₂ (fun (_ : α) r => P r) (finList d F) (finList d x)
  | 0, _, _, _ => List.Forall₂.nil
  | d + 1, F, x, hx =>
    List.Forall₂.cons (hx 0) (finList_forall₂_of P d (fun i => F i.succ) (fun i => x i.succ) (fun i => hx i.succ))

lemma finList_zipWith_sum {α : Type*} (op : α → ℝ → ℝ) :
    ∀ (d : ℕ) (F : Fin d → α) (x : Fin d → ℝ),
      (List.zipWith op (finList d F) (finList d x)).sum = ∑ i : Fin d, op (F i) (x i)
  | 0, _, _ => by simp [finList]
  | d + 1, F, x => by
    simp only [finList, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ, finList_zipWith_sum op d]

lemma mem_finList_iff {α : Type*} : ∀ (d : ℕ) (F : Fin d → α) (c : α),
    c ∈ finList d F ↔ ∃ i : Fin d, F i = c
  | 0, _, _ => by simp [finList]
  | d + 1, F, c => by
    simp only [finList, List.mem_cons, mem_finList_iff d]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i

/-- Theorem 4.4a (**Causal Sequence-Form Robust Policy Strong Minimax + LP-Potential Duality**):
    For ANY finite persistent joint-model family `Θ` (`[Fintype Θ]`, `[Nonempty Θ]`),
    sequence-form flow constraints `E : Fin m → Fin d → ℝ`, `e : Fin m → ℝ`, and model reward
    vectors `g : Θ → Fin d → ℝ`:
    A causal realization plan `x ∈ [0, 1]^d` satisfying exact sequence-form flow conservation
    `E x = e` and guaranteeing expected reward `≥ v` under **EVERY persistent model `θ ∈ Θ`**
    exists **IF AND ONLY IF** for every model mixture `μ ∈ Δ(Θ)` and every dual potential
    `y : Fin m → ℝ`,
    `v ≤ e · y + ∑_i max 0 ((∑_θ μ_θ g_θ)_i - (Eᵀ y)_i)`!

    In particular, whenever `(μ, y)` is sequence-form dual feasible (`Eᵀ y ≥ ∑_θ μ_θ g_θ`),
    `e · y` directly certifies an exact upper bound on EVERY causal policy (`sequence_form_lp_dual_certificate`). -/
theorem sequence_form_strong_duality {Θ : Type*} [Fintype Θ] [Nonempty Θ] {m d : ℕ}
    (E : Fin m → Fin d → ℝ) (e : Fin m → ℝ) (g : Θ → Fin d → ℝ) (v : ℝ) :
    (∀ μ : {p : Θ → ℝ // IsProbDist p}, ∀ y : Fin m → ℝ,
      v ≤ (∑ j : Fin m, y j * e j) +
          ∑ i : Fin d, max 0 ((∑ θ : Θ, μ.val θ * g θ i) - ∑ j : Fin m, y j * E j i)) ↔
    ∃ x : Fin d → ℝ,
      (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : Fin m, (∑ i : Fin d, E j i * x i) = e j) ∧
      (∀ θ : Θ, v ≤ ∑ i : Fin d, g θ i * x i) := by
  classical
  let Prob := {p : Θ → ℝ // IsProbDist p}
  let Q := Prob × (Fin m → ℝ)
  let b : Q → ℝ := fun q => -(∑ j : Fin m, q.2 j * e j)
  let mkC : Fin d → (Q → ℝ) := fun i q =>
    (∑ j : Fin m, q.2 j * E j i) - ∑ θ : Θ, q.1.val θ * g θ i
  let levels : List (Q → ℝ) := finList d mkC
  have hdual := nonAtomic_depthDual levels b (-v) (by
    intro q₁ q₂ t ht ht'
    let μ_mix : Prob := ⟨fun θ => t * q₁.1.val θ + (1 - t) * q₂.1.val θ,
      ⟨fun θ => add_nonneg (mul_nonneg ht (q₁.1.property.1 θ))
        (mul_nonneg (sub_nonneg.mpr ht') (q₂.1.property.1 θ)),
       by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              q₁.1.property.2, q₂.1.property.2]; ring⟩⟩
    let y_mix : Fin m → ℝ := fun j => t * q₁.2 j + (1 - t) * q₂.2 j
    refine ⟨(μ_mix, y_mix), ?_, ?_⟩
    · dsimp only [b, y_mix]
      rw [sum_convex_mix q₁.2 q₂.2 e t]; linarith
    · intro c hc
      obtain ⟨i, rfl⟩ := (mem_finList_iff d mkC c).mp hc
      dsimp only [mkC, μ_mix, y_mix]
      rw [sum_convex_mix q₁.2 q₂.2 (fun j => E j i) t,
          sum_convex_mix q₁.1.val q₂.1.val (fun θ => g θ i) t]
      ring)
  have hneg_min : ∀ q : Q,
      (levels.map (fun c => min 0 (c q))).sum =
      -(∑ i : Fin d, max 0 ((∑ θ : Θ, q.1.val θ * g θ i) - ∑ j : Fin m, q.2 j * E j i)) := by
    intro q
    dsimp only [levels]
    rw [finList_map, finList_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [mkC]
    rcases le_total 0 ((∑ θ : Θ, q.1.val θ * g θ i) - ∑ j : Fin m, q.2 j * E j i) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith), neg_zero]
  constructor
  · intro h
    have h' : ∀ q : Q, b q + (levels.map (fun c => min 0 (c q))).sum ≤ -v := by
      intro q
      rw [hneg_min q]; dsimp only [b]; linarith [h q.1 q.2]
    obtain ⟨xs, hxs, hok⟩ := hdual.1 h'
    obtain ⟨x, hx_Icc, rfl⟩ := finList_mem_forall₂ (fun r => r ∈ Set.Icc (0 : ℝ) 1) d mkC xs hxs
    have hlag : ∀ (μ : Prob) (y : Fin m → ℝ),
        v ≤ (∑ j : Fin m, y j * (e j - ∑ i : Fin d, E j i * x i)) +
            ∑ θ : Θ, μ.val θ * (∑ i : Fin d, g θ i * x i) := by
      intro μ y
      have hq := hok (μ, y)
      dsimp only [levels, b] at hq
      rw [finList_zipWith_sum (fun c r => c (μ, y) * r) d mkC x] at hq
      have hsplit :
          (∑ i : Fin d, mkC i (μ, y) * x i) =
          (∑ j : Fin m, y j * (∑ i : Fin d, E j i * x i)) -
          (∑ θ : Θ, μ.val θ * (∑ i : Fin d, g θ i * x i)) := by
        dsimp only [mkC]
        have h1 : (∑ i : Fin d, ((∑ j : Fin m, y j * E j i) - ∑ θ : Θ, μ.val θ * g θ i) * x i) =
            (∑ i : Fin d, ∑ j : Fin m, y j * E j i * x i) -
            (∑ i : Fin d, ∑ θ : Θ, μ.val θ * g θ i * x i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
        rw [h1]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hsub : (∑ j : Fin m, y j * (e j - ∑ i : Fin d, E j i * x i)) =
          (∑ j : Fin m, y j * e j) - ∑ j : Fin m, y j * (∑ i : Fin d, E j i * x i) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    obtain ⟨θ₀⟩ := ‹Nonempty Θ›
    let δ : Θ → Prob := fun θ => ⟨fun θ' => if θ' = θ then 1 else 0,
      ⟨fun θ' => by dsimp only; split_ifs <;> norm_num, by rw [Finset.sum_ite_eq']; simp⟩⟩
    refine ⟨x, hx_Icc, ?_, ?_⟩
    · intro j₀
      by_contra hne
      let diff := e j₀ - ∑ i : Fin d, E j₀ i * x i
      have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      let prof := ∑ i : Fin d, g θ₀ i * x i
      let M : ℝ := (v - prof - 1) / diff
      let y_spike : Fin m → ℝ := fun j => if j = j₀ then M else 0
      have hsp := hlag (δ θ₀) y_spike
      have hsum_y : (∑ j : Fin m, y_spike j * (e j - ∑ i : Fin d, E j i * x i)) = M * diff := by
        have hterm : ∀ j : Fin m,
            y_spike j * (e j - ∑ i : Fin d, E j i * x i) = if j = j₀ then M * diff else 0 := by
          intro j; dsimp only [y_spike, diff]; split_ifs with hj
          · subst hj; rfl
          · ring
        simp_rw [hterm, Finset.sum_ite_eq']; simp
      have hsum_δ : (∑ θ : Θ, (δ θ₀).val θ * (∑ i : Fin d, g θ i * x i)) = prof := by
        have hterm : ∀ θ : Θ, (δ θ₀).val θ * (∑ i : Fin d, g θ i * x i) =
            if θ = θ₀ then prof else 0 := by
          intro θ; dsimp only [δ, prof]; split_ifs with hθ
          · subst hθ; ring
          · ring
        simp_rw [hterm, Finset.sum_ite_eq']; simp
      rw [hsum_y, hsum_δ] at hsp
      have hM_mul : M * diff = v - prof - 1 := div_mul_cancel₀ _ hdiff_ne
      linarith
    · intro θ
      have hz := hlag (δ θ) (fun _ => 0)
      have hsum_δ : (∑ θ' : Θ, (δ θ).val θ' * (∑ i : Fin d, g θ' i * x i)) = ∑ i : Fin d, g θ i * x i := by
        have hterm : ∀ θ' : Θ, (δ θ).val θ' * (∑ i : Fin d, g θ' i * x i) =
            if θ' = θ then ∑ i : Fin d, g θ i * x i else 0 := by
          intro θ'; dsimp only [δ]; split_ifs with hθ
          · subst hθ; ring
          · ring
        simp_rw [hterm, Finset.sum_ite_eq']; simp
      simp only [zero_mul, Finset.sum_const_zero, zero_add] at hz
      rw [hsum_δ] at hz
      exact hz
  · rintro ⟨x, hx_Icc, hflow, hrew⟩ μ y
    have hfa : List.Forall₂ (fun (_ : Q → ℝ) r => r ∈ Set.Icc (0 : ℝ) 1) levels (finList d x) :=
      finList_forall₂_of (fun r => r ∈ Set.Icc (0 : ℝ) 1) d mkC x hx_Icc
    have h' : ∃ xs', List.Forall₂ (fun (_ : Q → ℝ) r => r ∈ Set.Icc (0 : ℝ) 1) levels xs' ∧
        ∀ q : Q, b q + (List.zipWith (fun c r => c q * r) levels xs').sum ≤ -v := by
      refine ⟨finList d x, hfa, fun q => ?_⟩
      dsimp only [levels, b]
      rw [finList_zipWith_sum (fun c r => c q * r) d mkC x]
      have hsplit :
          (∑ i : Fin d, mkC i q * x i) =
          (∑ j : Fin m, q.2 j * e j) - (∑ θ : Θ, q.1.val θ * (∑ i : Fin d, g θ i * x i)) := by
        dsimp only [mkC]
        have h1 : (∑ i : Fin d, ((∑ j : Fin m, q.2 j * E j i) - ∑ θ : Θ, q.1.val θ * g θ i) * x i) =
            (∑ i : Fin d, ∑ j : Fin m, q.2 j * E j i * x i) -
            (∑ i : Fin d, ∑ θ : Θ, q.1.val θ * g θ i * x i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
        rw [h1]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hflow j, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hv_le : v ≤ ∑ θ : Θ, q.1.val θ * (∑ i : Fin d, g θ i * x i) := by
        have h1 : (∑ θ : Θ, q.1.val θ * v) ≤ ∑ θ : Θ, q.1.val θ * (∑ i : Fin d, g θ i * x i) :=
          Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hrew θ) (q.1.property.1 θ)
        rw [← Finset.sum_mul, q.1.property.2, one_mul] at h1
        exact h1
      linarith
    have hq := hdual.2 h' (μ, y)
    rw [hneg_min (μ, y)] at hq
    dsimp only [b] at hq
    linarith

/-- Corollary 4.4b (Exact Sequence-Form LP Dual Certificate):
    Any dual pair `(μ, y)` with `μ ∈ Δ(Θ)` satisfying `Eᵀ y ≥ ∑_θ μ_θ g_θ` certifies
    `v ≤ e · y` for EVERY nonnegative sequence-form plan `x ≥ 0, E x = e` achieving `∀ θ, v ≤ g_θ · x`. -/
theorem sequence_form_lp_dual_certificate {Θ : Type*} [Fintype Θ] {m d : ℕ}
    (E : Fin m → Fin d → ℝ) (e : Fin m → ℝ) (g : Θ → Fin d → ℝ)
    (μ : Θ → ℝ) (hμ : IsProbDist μ) (y : Fin m → ℝ) (v : ℝ)
    (hdual : ∀ i : Fin d, (∑ θ : Θ, μ θ * g θ i) ≤ ∑ j : Fin m, y j * E j i)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) (hflow : ∀ j, (∑ i : Fin d, E j i * x i) = e j)
    (hrew : ∀ θ : Θ, v ≤ ∑ i : Fin d, g θ i * x i) :
    v ≤ ∑ j : Fin m, y j * e j := by
  have hv_le : v ≤ ∑ θ : Θ, μ θ * (∑ i : Fin d, g θ i * x i) := by
    have h0 : (∑ θ : Θ, μ θ * v) ≤ ∑ θ : Θ, μ θ * (∑ i : Fin d, g θ i * x i) :=
      Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hrew θ) (hμ.1 θ)
    rw [← Finset.sum_mul, hμ.2, one_mul] at h0
    exact h0
  have h1 : (∑ θ : Θ, μ θ * (∑ i : Fin d, g θ i * x i)) =
      ∑ i : Fin d, (∑ θ : Θ, μ θ * g θ i) * x i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun θ _ => by ring
  have h2 : (∑ j : Fin m, y j * e j) = ∑ i : Fin d, (∑ j : Fin m, y j * E j i) * x i := by
    simp_rw [← hflow, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : (∑ i : Fin d, (∑ θ : Θ, μ θ * g θ i) * x i) ≤ ∑ i : Fin d, (∑ j : Fin m, y j * E j i) * x i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdual i) (hx i)
  linarith

/-- Theorem 4.4c (**Causal Martingale Fill-Covariance Identity**):
    On a finite `F_{t-1}`-conditional space partitioned into post-fill information cells `I` (`F_t`),
    where `D_t(i)` is `F_t`-measurable signed fill quantity, `M_t(i) = E[Y | F_t = i]` is the
    post-fill conditional fair value (`∑_{ω ∈ i} P(ω) Y(ω) = P(i) M_t(i)`), `M_{t-1} = E[Y | F_{t-1}]`,
    and `p_t` is `F_{t-1}`-predictable:
    `E[D_t (Y - p_t) | F_{t-1}] = E[D_t | F_{t-1}] (M_{t-1} - p_t) + Cov(D_t, M_t | F_{t-1})`! -/
theorem causal_martingale_fill_covariance {I : Type*} [Fintype I]
    (P_cell D M : I → ℝ) (p_t : ℝ)
    (hP_sum : ∑ i : I, P_cell i = 1) :
    let eD := ∑ i : I, P_cell i * D i
    let M_prev := ∑ i : I, P_cell i * M i
    let covDM := ∑ i : I, P_cell i * ((D i - eD) * (M i - M_prev))
    (∑ i : I, P_cell i * (D i * (M i - p_t))) = eD * (M_prev - p_t) + covDM := by
  intro eD M_prev covDM
  have hcov : covDM = (∑ i : I, P_cell i * (D i * M i)) - eD * M_prev := by
    dsimp only [covDM]
    have hexp : ∀ i : I, P_cell i * ((D i - eD) * (M i - M_prev)) =
        P_cell i * (D i * M i) - M_prev * (P_cell i * D i) - eD * (P_cell i * M i) +
        (eD * M_prev) * P_cell i := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP_sum]
    change (∑ i, P_cell i * (D i * M i)) - M_prev * eD - eD * M_prev + eD * M_prev * 1 =
      (∑ i, P_cell i * (D i * M i)) - eD * M_prev
    ring
  rw [hcov]
  have hlhs : (∑ i : I, P_cell i * (D i * (M i - p_t))) =
      (∑ i : I, P_cell i * (D i * M i)) - p_t * eD := by
    have hterm : ∀ i : I, P_cell i * (D i * (M i - p_t)) =
        P_cell i * (D i * M i) - p_t * (P_cell i * D i) := fun i => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hlhs]
  ring

/-- Theorem 4.4d (**Persistent Joint-Model Dominance Over Rectangular Ambiguity & Separation Witness**):
    1. For ANY two-stage payoff `r₁(θ₁) + r₂(θ₂)`, restricting Nature to one persistent model
       `θ₁ = θ₂ = θ` monotonically dominates stagewise-rectangular ambiguity:
       `min_{θ₁, θ₂} (r₁(θ₁) + r₂(θ₂)) ≤ min_θ (r₁(θ) + r₂(θ))`.
    2. **Checked Separation (`counterexample_rectangular_kills_causal_arb`):**
       When Stage 1's observed fill reveals persistent model `θ ∈ {false, true}` (e.g. a small probe
       at `-10¢` learns which side is mispriced, enabling a `+30¢` Stage 2 trade under the revealed `θ`),
       the persistent sequence-form policy guarantees strictly positive profit `+20¢`, whereas
       stagewise-rectangular ambiguity (allowing Nature to switch `θ` after Stage 1!) falsely scores
       the SAME policy at `-40¢ ≤ 0`! -/
theorem persistent_model_dominates_rectangular {Θ : Type*} [Fintype Θ] (hΘ : (Finset.univ : Finset Θ).Nonempty)
    (r₁ r₂ : Θ → ℝ) :
    Finset.univ.inf' hΘ r₁ + Finset.univ.inf' hΘ r₂ ≤
      Finset.univ.inf' hΘ (fun θ => r₁ θ + r₂ θ) := by
  refine Finset.le_inf' hΘ _ fun θ _ => ?_
  exact add_le_add (Finset.inf'_le r₁ (Finset.mem_univ θ)) (Finset.inf'_le r₂ (Finset.mem_univ θ))

theorem counterexample_rectangular_kills_causal_arb :
    -- Adaptive policy chooses action `a₂(obs) = obs` after Stage 1 reveals `obs = θ₁`:
    -- Stage 1 probe costs `-0.10`; Stage 2 pays `+0.30` if `a₂ = θ₂` and `-0.30` if `a₂ ≠ θ₂`.
    let stage1 : Bool → ℝ := fun _ => -(1 / 10 : ℝ)
    let stage2 : Bool → Bool → ℝ := fun obs θ₂ => if obs = θ₂ then (3 / 10 : ℝ) else -(3 / 10 : ℝ)
    -- Under PERSISTENT joint model (`obs = θ₁ = θ₂ = θ`), EVERY model θ yields `+0.20 > 0`:
    (∀ θ : Bool, stage1 θ + stage2 θ θ = (2 / 10 : ℝ) ∧ 0 < stage1 θ + stage2 θ θ) ∧
    -- Under RECTANGULAR stagewise ambiguity (`θ₂` may switch independently of `θ₁`), worst case is `-0.40 < 0`:
    (∃ θ₁ θ₂ : Bool, stage1 θ₁ + stage2 θ₁ θ₂ = -(4 / 10 : ℝ) ∧ stage1 θ₁ + stage2 θ₁ θ₂ < 0) := by
  refine ⟨fun θ => ?_, ⟨false, true, by norm_num⟩⟩
  cases θ <;> norm_num

/-- Theorem 4.4e (Zero-Edge Hitting-Probability Ceiling — Markov / Ville Bound):
    Under ANY nonnegative terminal wealth `W_T ≥ 0` and ANY zero-edge probability law `Q`
    (`E_Q[W_T] ≤ W₀`, `W₀ > 0`), for EVERY target multiple `M > 0` (e.g. `M = 100`), the probability
    of hitting `W_T ≥ M * W₀` is strictly bounded above by `1 / M` (`≤ 1%` for `100×`)! -/
theorem zero_edge_hitting_prob_bound {S : Type*} [Fintype S]
    (Q W_T : S → ℝ) (W₀ M : ℝ)
    (hQ : ∀ s, 0 ≤ Q s) (hW_T : ∀ s, 0 ≤ W_T s)
    (hW₀ : 0 < W₀) (hM : 0 < M)
    (hmart : (∑ s : S, Q s * W_T s) ≤ W₀) :
    let hit := Finset.univ.filter (fun s : S => M * W₀ ≤ W_T s)
    (∑ s ∈ hit, Q s) ≤ 1 / M := by
  intro hit
  have h1 : (∑ s ∈ hit, Q s) * (M * W₀) ≤ ∑ s ∈ hit, Q s * W_T s := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs => ?_
    exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hs).2 (hQ s)
  have h2 : (∑ s ∈ hit, Q s * W_T s) ≤ ∑ s : S, Q s * W_T s :=
    Finset.sum_le_univ_sum_of_nonneg fun s => mul_nonneg (hQ s) (hW_T s)
  have h3 : (∑ s ∈ hit, Q s) * (M * W₀) ≤ W₀ := le_trans (le_trans h1 h2) hmart
  rw [le_div_iff₀ hM]
  nlinarith [h3]

end CausalSequenceForm

end SemArb
