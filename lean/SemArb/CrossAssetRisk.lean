import SemArb.NormativeClash

/-!
# Wave 3B Formal Soundness: Separate-(P, Q) Cross-Asset Option Bounds, Finite-Depth Conjugate
# Hedge Upper Certificates, Adapted American Snell Nonanticipation, and PQD Submodularity

Formally proves four core cross-asset risk-transfer theorems with zero `sorry`s:

1. `model_free_option_es_bound`: Stage 11 Contribution 11.1 — under any Radon–Nikodym
   ceiling `P ω ≤ Λ_bar * Q ω` and tail level `β > 0`, every dual-feasible tail
   allocation `r ∈ R_β(P)` obeys
   `∑ ω, r ω * (S₀ - S_T ω) ≤ (S₀ - K) + (Λ_bar / β) * ∑ ω, Q ω * max 0 (K - S_T ω)`
   for every strike `K : ℝ` (zero parametric assumptions!).
2. `finite_depth_conjugate_hedge_upper`: Stage 11 finite-depth conjugate upper certificate —
   for any dual-feasible tail `u ∈ R_β(P)`, baseline ES `es0`, protected ES `esH`
   dominating `u`'s linear expectation, and cost-conjugate bound `U_C`,
   `es0 - esH ≤ es0 - ∑ ω, u ω * X ω + U_C`.
3. `adapted_snell_le_clairvoyant`: Stage 11 Theorem 4.6 — exact nonanticipation inequality
   proving adapted pre-revelation American exercise `max e₀ (∑ Q ω * V₁ ω)` is always
   `≤` the clairvoyant per-world average `∑ Q ω * max e₀ (V₁ ω)`.
4. `pqd_submodular_step_inequality`: Exact submodularity kernel of the hinge tail excess
   `f(x, y) = max 0 (x + c - h * y - t)` for `h ≥ 0`: whenever `x₁ ≤ x₂` and `y₁ ≤ y₂`,
   `f(x₂, y₂) + f(x₁, y₁) ≤ f(x₂, y₁) + f(x₁, y₂)` (grounding the PQD Lower-Bound Theorem).

All proofs compile with zero `sorry`s.
-/

namespace SemArb

open scoped BigOperators

section CrossAssetRisk

variable {Ω : Type*} [Fintype Ω]
variable {n : ℕ}

/-- Theorem 3B.1 (Model-Free Option-Chain Expected Shortfall Upper Bound):
    Under physical law `P` and pricing law `Q` with Radon–Nikodym ceiling
    `∀ ω, P ω ≤ Λ_bar * Q ω` (`0 < Λ_bar`), tail fraction `0 < β`, spot `S₀`,
    terminal price `S_T`, and ANY put strike `K : ℝ`, every dual-feasible ES tail
    allocation `r` (`0 ≤ r`, `∑ r = 1`, `β * r ≤ P`) satisfies:
    `∑ ω, r ω * (S₀ - S_T ω) ≤ (S₀ - K) + (Λ_bar / β) * ∑ ω, Q ω * max 0 (K - S_T ω)`. -/
theorem model_free_option_es_bound
    (P Q r : Ω → ℝ)
    (hr_nonneg : ∀ ω, 0 ≤ r ω)
    (hr_sum : ∑ ω : Ω, r ω = 1)
    (β Λ_bar : ℝ) (hβ_pos : 0 < β)
    (hr_cap : ∀ ω, β * r ω ≤ P ω)
    (hRN : ∀ ω, P ω ≤ Λ_bar * Q ω)
    (S₀ K : ℝ) (S_T : Ω → ℝ) :
    (∑ ω : Ω, r ω * (S₀ - S_T ω)) ≤
      (S₀ - K) + (Λ_bar / β) * (∑ ω : Ω, Q ω * max 0 (K - S_T ω)) := by
  have hpoint : ∀ ω : Ω,
      r ω * (S₀ - S_T ω) ≤ r ω * (S₀ - K) + (Λ_bar / β) * (Q ω * max 0 (K - S_T ω)) := by
    intro ω
    have hloss : S₀ - S_T ω ≤ (S₀ - K) + max 0 (K - S_T ω) := by
      have hm : K - S_T ω ≤ max 0 (K - S_T ω) := le_max_right 0 (K - S_T ω)
      linarith
    have hstep1 : r ω * (S₀ - S_T ω) ≤ r ω * (S₀ - K) + r ω * max 0 (K - S_T ω) := by
      have := mul_le_mul_of_nonneg_left hloss (hr_nonneg ω)
      linarith
    have hr_le : r ω ≤ (Λ_bar / β) * Q ω := by
      have h1 : β * r ω ≤ Λ_bar * Q ω := le_trans (hr_cap ω) (hRN ω)
      have h2 : r ω ≤ (Λ_bar * Q ω) / β := (le_div_iff₀' hβ_pos).mpr h1
      simpa [div_mul_eq_mul_div, mul_div_assoc] using h2
    have hstep2 : r ω * max 0 (K - S_T ω) ≤ (Λ_bar / β) * (Q ω * max 0 (K - S_T ω)) := by
      have hmax_nn : 0 ≤ max 0 (K - S_T ω) := le_max_left 0 (K - S_T ω)
      have := mul_le_mul_of_nonneg_right hr_le hmax_nn
      simpa [mul_assoc] using this
    linarith
  calc
    (∑ ω : Ω, r ω * (S₀ - S_T ω))
        ≤ ∑ ω : Ω, (r ω * (S₀ - K) + (Λ_bar / β) * (Q ω * max 0 (K - S_T ω))) :=
          Finset.sum_le_sum fun ω _ => hpoint ω
    _ = (∑ ω : Ω, r ω * (S₀ - K)) + (Λ_bar / β) * (∑ ω : Ω, Q ω * max 0 (K - S_T ω)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (S₀ - K) + (Λ_bar / β) * (∑ ω : Ω, Q ω * max 0 (K - S_T ω)) := by
          rw [← Finset.sum_mul, hr_sum, one_mul]

/-- Theorem 3B.2 (Finite-Depth Conjugate Hedge Improvement Upper Bound):
    For any dual-feasible tail `u` with `∑ u = 1`, protected ES `esH` bounded below by
    `u`'s expected protected loss `∑ ω, u ω * (X ω + C h - ∑ i, h i * H ω i)`, and
    cost-conjugate upper bound `U_C` satisfying
    `(∑ i, h i * (∑ ω, u ω * H ω i)) - C h ≤ U_C`,
    the ES improvement satisfies `es0 - esH ≤ es0 - ∑ ω, u ω * X ω + U_C`. -/
theorem finite_depth_conjugate_hedge_upper
    (X : Ω → ℝ) (H : Ω → Fin n → ℝ)
    (u : Ω → ℝ) (hu_sum : ∑ ω : Ω, u ω = 1)
    (C : (Fin n → ℝ) → ℝ) (h : Fin n → ℝ)
    (es0 esH U_C : ℝ)
    (hesH : (∑ ω : Ω, u ω * (X ω + C h - ∑ i : Fin n, h i * H ω i)) ≤ esH)
    (hconj : (∑ i : Fin n, h i * (∑ ω : Ω, u ω * H ω i)) - C h ≤ U_C) :
    es0 - esH ≤ es0 - (∑ ω : Ω, u ω * X ω) + U_C := by
  have hexpand :
      (∑ ω : Ω, u ω * (X ω + C h - ∑ i : Fin n, h i * H ω i)) =
      (∑ ω : Ω, u ω * X ω) + C h - (∑ i : Fin n, h i * (∑ ω : Ω, u ω * H ω i)) := by
    have h1 :
        (∑ ω : Ω, u ω * (X ω + C h - ∑ i : Fin n, h i * H ω i)) =
        (∑ ω : Ω, u ω * X ω) + (∑ ω : Ω, u ω * C h) -
        (∑ ω : Ω, u ω * (∑ i : Fin n, h i * H ω i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    have hcost : (∑ ω : Ω, u ω * C h) = C h := by
      rw [← Finset.sum_mul, hu_sum, one_mul]
    have hswap :
        (∑ ω : Ω, u ω * (∑ i : Fin n, h i * H ω i)) =
        ∑ i : Fin n, h i * (∑ ω : Ω, u ω * H ω i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [h1, hcost, hswap]
  linarith

/-- Theorem 3B.3 (Adapted Dated American Snell Nonanticipation Inequality):
    Under any pricing distribution `Q ∈ Δ(Ω)`, a nonanticipative pre-revelation exercise
    decision `max e₀ (∑ Q ω * V₁ ω)` never exceeds the clairvoyant per-world average
    `∑ Q ω * max e₀ (V₁ ω)`. -/
theorem adapted_snell_le_clairvoyant
    (Q : Ω → ℝ) (hQ_nonneg : ∀ ω, 0 ≤ Q ω) (hQ_sum : ∑ ω : Ω, Q ω = 1)
    (e₀ : ℝ) (V₁ : Ω → ℝ) :
    max e₀ (∑ ω : Ω, Q ω * V₁ ω) ≤ ∑ ω : Ω, Q ω * max e₀ (V₁ ω) := by
  refine max_le ?_ ?_
  · calc
      e₀ = (∑ ω : Ω, Q ω) * e₀ := by rw [hQ_sum, one_mul]
      _ = ∑ ω : Ω, Q ω * e₀ := by rw [Finset.sum_mul]
      _ ≤ ∑ ω : Ω, Q ω * max e₀ (V₁ ω) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hQ_nonneg ω)
  · exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hQ_nonneg ω)

omit [Fintype Ω] in
/-- Theorem 3B.4 (PQD Hinge Submodularity Kernel):
    For any `h ≥ 0` and constants `c, t`, the tail-excess loss function
    `f(x, y) := max 0 (x + c - h * y - t)` is submodular in `(x, y)`:
    for all `x₁ ≤ x₂` and `y₁ ≤ y₂`, `f(x₂, y₂) + f(x₁, y₁) ≤ f(x₂, y₁) + f(x₁, y₂)`. -/
theorem pqd_submodular_step_inequality
    (h c t x₁ x₂ y₁ y₂ : ℝ)
    (hh : 0 ≤ h) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    max 0 (x₂ + c - h * y₂ - t) + max 0 (x₁ + c - h * y₁ - t) ≤
    max 0 (x₂ + c - h * y₁ - t) + max 0 (x₁ + c - h * y₂ - t) := by
  have hhy : h * y₁ ≤ h * y₂ := mul_le_mul_of_nonneg_left hy hh
  -- Split cleanly on the four sign combinations of the two LHS max terms!
  rcases le_total 0 (x₂ + c - h * y₂ - t) with h22 | h22 <;>
  rcases le_total 0 (x₁ + c - h * y₁ - t) with h11 | h11
  · -- Both LHS terms nonnegative: use x₂-y₁ >= x₂-y₂ >= 0 and x₁-y₂ + x₂-y₁ = x₂-y₂ + x₁-y₁
    have h21 : 0 ≤ x₂ + c - h * y₁ - t := by linarith
    have r21 : max 0 (x₂ + c - h * y₁ - t) = x₂ + c - h * y₁ - t := max_eq_right h21
    have r12 : x₁ + c - h * y₂ - t ≤ max 0 (x₁ + c - h * y₂ - t) := le_max_right _ _
    rw [max_eq_right h22, max_eq_right h11, r21]
    linarith
  · -- First nonnegative, second nonpositive: LHS = (x₂+c-h*y₂-t) + 0 <= (x₂+c-h*y₁-t) + 0
    have h21 : 0 ≤ x₂ + c - h * y₁ - t := by linarith
    have r21 : max 0 (x₂ + c - h * y₁ - t) = x₂ + c - h * y₁ - t := max_eq_right h21
    have r12 : 0 ≤ max 0 (x₁ + c - h * y₂ - t) := le_max_left _ _
    rw [max_eq_right h22, max_eq_left h11, r21]
    linarith
  · -- First nonpositive, second nonnegative: LHS = 0 + (x₁+c-h*y₁-t) <= (x₂+c-h*y₁-t) + 0
    have h21 : 0 ≤ x₂ + c - h * y₁ - t := by linarith
    have r21 : max 0 (x₂ + c - h * y₁ - t) = x₂ + c - h * y₁ - t := max_eq_right h21
    have r12 : 0 ≤ max 0 (x₁ + c - h * y₂ - t) := le_max_left _ _
    rw [max_eq_left h22, max_eq_right h11, r21]
    linarith
  · -- Both LHS terms nonpositive: LHS = 0 <= RHS
    have r21 : 0 ≤ max 0 (x₂ + c - h * y₁ - t) := le_max_left _ _
    have r12 : 0 ≤ max 0 (x₁ + c - h * y₂ - t) := le_max_left _ _
    rw [max_eq_left h22, max_eq_left h11]
    linarith

end CrossAssetRisk

end SemArb
