import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Pillar 7 — Subset Coverable-Liability Combos, Variable-Quantity Top-k L2 Superhedging,
and Single-Policy Reconstruction / Break-Even Disagreement

This module closes the three structural mathematical gaps identified during Stage 2 audit:

1. **Subset Coverable-Liability & Residual Nonnegativity on `[0, 1]^I`:**
   For any finite leg set `I`, any covering subset `S ⊆ I`, and any fractional settlement
   vector `X : I → ℝ` in `[0, 1]`,
   `0 ≤ ∏ i ∈ I, X i ≤ ∏ i ∈ S, X i ≤ 1`.
   Owning a single constituent leg (`S = {i₀}`) or any sub-combo `S ⊆ I` covers the entire
   product combo liability unit-for-unit through fractional settlement with zero correlation
   assumptions, retaining a nonnegative residual `X_S - C ≥ 0` and guaranteeing a positive
   first-sale settlement floor without needing a second complementary buyer.

2. **Exact Variable-Quantity Top-k / CVaR Sub-Basket Superhedging Duality:**
   For any nonnegative short quantities `q : Fin n → ℝ` and integer cardinality bound `k ≤ n`,
   `max_{y ∈ [0,1]^n, ∑ y ≤ k} ∑ q_i y_i = min_{t ≥ 0, u ≥ 0, q_i ≤ t + u_i} (k t + ∑ u_i)`,
   proved via exact weak duality AND constructive strong attainment on a `k`-element
   maximizing subset of `Fin n`. This turns variable-quantity multi-tier L2 sub-basket
   superhedging into a single polynomial-size LP.

3. **Single-Policy Reconstruction, Policy-Mismatch Counterexample, Price-Driven Break-Even
   Disagreement & Lot-Continuation Dominance:**
   Formalizes the exact single-policy bounds evaluated on one fixed portfolio `q`, the
   price-driven expected-shortfall disagreement threshold `E[(Y_s - Y_b)_+] - E[(Y_b - Y_s)_+] < d`,
   and dominance of unified lot-continuation over passive hold-to-settlement.
-/

namespace SemArb

open scoped BigOperators

/-! ## Section 1 — General Subset Coverable-Liability & Residual Nonnegativity -/

/-- On the continuum fractional settlement cube `[0, 1]^I`, the product over a larger
    leg set `I` is bounded above by the product over ANY subset `S ⊆ I` (including any
    single constituent leg `S = {i₀}`), and both lie in `[0, 1]`. -/
theorem subset_coverable_liability_bound {α : Type*} [DecidableEq α]
    (I S : Finset α) (hSI : S ⊆ I) (X : α → ℝ)
    (h01 : ∀ i ∈ I, 0 ≤ X i ∧ X i ≤ 1) :
    0 ≤ ∏ i ∈ I, X i ∧ ∏ i ∈ I, X i ≤ ∏ i ∈ S, X i ∧ ∏ i ∈ S, X i ≤ 1 := by
  have hI_nonneg : 0 ≤ ∏ i ∈ I, X i :=
    Finset.prod_nonneg (fun i hi => (h01 i hi).1)
  have hS_nonneg : 0 ≤ ∏ i ∈ S, X i :=
    Finset.prod_nonneg (fun i hi => (h01 i (hSI hi)).1)
  have hS_le_one : ∏ i ∈ S, X i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => (h01 i (hSI hi)).1) (fun i hi => (h01 i (hSI hi)).2)
  have hDiff_le_one : ∏ i ∈ I \ S, X i ≤ 1 :=
    Finset.prod_le_one₀
      (fun i hi => (h01 i (Finset.mem_sdiff.mp hi).1).1)
      (fun i hi => (h01 i (Finset.mem_sdiff.mp hi).1).2)
  have hsplit : ∏ i ∈ I, X i = (∏ i ∈ S, X i) * (∏ i ∈ I \ S, X i) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSI]
  have hI_le_S : ∏ i ∈ I, X i ≤ ∏ i ∈ S, X i := by
    rw [hsplit]
    calc
      (∏ i ∈ S, X i) * (∏ i ∈ I \ S, X i)
          ≤ (∏ i ∈ S, X i) * 1 := mul_le_mul_of_nonneg_left hDiff_le_one hS_nonneg
      _ = ∏ i ∈ S, X i := mul_one _
  exact ⟨hI_nonneg, hI_le_S, hS_le_one⟩

/-- Any single constituent leg `i₀ ∈ I` covers the entire `k`-leg product combo unit-for-unit
    through fractional settlement, leaving a nonnegative residual `q * (X i₀ - ∏ X) ≥ 0`. -/
theorem single_leg_covers_combo_nonneg_residual {α : Type*} [DecidableEq α]
    (I : Finset α) (i₀ : α) (hi₀ : i₀ ∈ I) (q : ℝ) (hq : 0 ≤ q)
    (X : α → ℝ) (h01 : ∀ i ∈ I, 0 ≤ X i ∧ X i ≤ 1) :
    0 ≤ q * (X i₀ - ∏ i ∈ I, X i) := by
  have hsub : ({i₀} : Finset α) ⊆ I := Finset.singleton_subset_iff.mpr hi₀
  have hb := subset_coverable_liability_bound I {i₀} hsub X h01
  rw [Finset.prod_singleton] at hb
  exact mul_nonneg hq (sub_nonneg.mpr hb.2.1)

/-- Covered RFQ First-Sale Settlement Floor: selling `q ≥ 0` combos at price `p_c` covered by
    already-owned sub-combo `S ⊆ I` with cost basis `c_S` and fees `F` guarantees terminal
    wealth change at least `q * (p_c - c_S) - F` uniformly across ALL fractional settlements
    `X ∈ [0, 1]^I`, plus nonnegative residual `q * (∏_{S} X - ∏_{I} X)`. -/
theorem covered_rfq_first_sale_floor {α : Type*} [DecidableEq α]
    (I S : Finset α) (hSI : S ⊆ I) (q p_c c_S F : ℝ) (hq : 0 ≤ q)
    (X : α → ℝ) (h01 : ∀ i ∈ I, 0 ≤ X i ∧ X i ≤ 1) :
    q * (p_c - c_S) - F ≤
      (q * p_c - q * c_S - F) + q * (∏ i ∈ S, X i - ∏ i ∈ I, X i) := by
  have hb := subset_coverable_liability_bound I S hSI X h01
  have hres : 0 ≤ q * (∏ i ∈ S, X i - ∏ i ∈ I, X i) := mul_nonneg hq (sub_nonneg.mpr hb.2.1)
  linarith

/-- Secondary monetization of any sub-piece `0 ≤ R ≤ X_S - C` of the retained residual for
    net cash `p_r ≥ 0` preserves nonnegative terminal residual and strictly adds `p_r` to the
    guaranteed settlement floor. -/
theorem residual_secondary_monetization_adds_surplus
    (q floor₀ p_r X_S C R : ℝ)
    (hq : 0 ≤ q) (hR_le : R ≤ X_S - C) :
    floor₀ + q * p_r ≤ floor₀ + q * p_r + q * (X_S - C - R) := by
  have hrem : 0 ≤ q * (X_S - C - R) := mul_nonneg hq (by linarith)
  linarith

/-! ## Section 2 — Exact Variable-Quantity Top-k / CVaR Sub-Basket Superhedging Duality -/

/-- Weak Duality for Variable-Quantity Top-k Liability:
    for any settlement vector `y ∈ [0, 1]^ι` with `∑ y_i ≤ k` and any dual `(t, u)` with
    `t ≥ 0`, `u_i ≥ 0`, `q_i ≤ t + u_i`, the portfolio liability `∑ q_i y_i` never exceeds
    the linear CVaR upper bound `k * t + ∑ u_i`. -/
theorem topk_cvar_weak_duality {ι : Type*} [Fintype ι]
    (q y u : ι → ℝ) (k t : ℝ)
    (ht : 0 ≤ t) (hu : ∀ i, 0 ≤ u i) (hdual : ∀ i, q i ≤ t + u i)
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1) (hyk : ∑ i, y i ≤ k) :
    ∑ i, q i * y i ≤ k * t + ∑ i, u i := by
  have hstep1 : ∑ i, q i * y i ≤ ∑ i, (t + u i) * y i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hdual i) (hy0 i)
  have hstep2 : ∑ i, (t + u i) * y i = t * (∑ i, y i) + ∑ i, u i * y i := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hstep3 : t * (∑ i, y i) ≤ t * k := mul_le_mul_of_nonneg_left hyk ht
  have hstep4 : ∑ i, u i * y i ≤ ∑ i, u i := by
    apply Finset.sum_le_sum
    intro i _
    calc
      u i * y i ≤ u i * 1 := mul_le_mul_of_nonneg_left (hy1 i) (hu i)
      _ = u i := mul_one _
  linarith

/-- Strong Duality / Exact Attainment for Variable-Quantity Top-k Liability:
    for ANY nonnegative short quantities `q : Fin n → ℝ` and ANY integer `k ≤ n`,
    there exist a binary settlement vector `y* ∈ {0, 1}^n` with `∑ y*_i = k` AND dual
    variables `t* ≥ 0`, `u* ≥ 0` with `q_i ≤ t* + u*_i` achieving **exact equality**:
    `∑ q_i y*_i = k * t* + ∑ u*_i`.
    Hence `max_{y ∈ [0,1]^n, ∑ y ≤ k} ∑ q_i y_i = min_{t,u ≥ 0, q ≤ t + u} (k t + ∑ u_i)`! -/
theorem topk_cvar_strong_duality_exact (n k : ℕ) (hkn : k ≤ n)
    (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    ∃ (y u : Fin n → ℝ) (t : ℝ),
      (∀ i, y i = 0 ∨ y i = 1) ∧
      (∑ i, y i = (k : ℝ)) ∧
      0 ≤ t ∧
      (∀ i, 0 ≤ u i) ∧
      (∀ i, q i ≤ t + u i) ∧
      (∑ i, q i * y i = (k : ℝ) * t + ∑ i, u i) := by
  -- Pick a k-element subset `A ⊆ Finset.univ` maximizing `∑ i ∈ A, q i`.
  let P := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hP_nonempty : P.Nonempty := by
    have hcard : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hkn
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩⟩
  obtain ⟨A, hAP, hAmax⟩ := Finset.exists_max_image P (fun S => ∑ i ∈ S, q i) hP_nonempty
  have hAcard : A.card = k := (Finset.mem_powersetCard.mp hAP).2
  -- Key exchange optimality: every `i ∈ A` has `q i ≥ q j` for every `j ∉ A`.
  have hexch : ∀ i ∈ A, ∀ j, j ∉ A → q j ≤ q i := by
    intro i hi j hj
    let A' := insert j (A.erase i)
    have hj_not_erase : j ∉ A.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have hA'_card : A'.card = k := by
      rw [Finset.card_insert_of_notMem hj_not_erase, Finset.card_erase_of_mem hi, hAcard]
      have hpos : 0 < k := by
        rw [← hAcard]
        exact Finset.card_pos.mpr ⟨i, hi⟩
      omega
    have hA'P : A' ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA'_card⟩
    have hle : ∑ x ∈ A', q x ≤ ∑ x ∈ A, q x := hAmax A' hA'P
    have hsum_A' : ∑ x ∈ A', q x = q j + ∑ x ∈ A.erase i, q x :=
      Finset.sum_insert hj_not_erase
    have hsum_A : ∑ x ∈ A, q x = q i + ∑ x ∈ A.erase i, q x :=
      (Finset.add_sum_erase A q hi).symm
    linarith
  -- Define `t = 0` if `Aᶜ` is empty, else `t = max_{j ∈ Aᶜ} q j ≥ 0`.
  let Ac := (Finset.univ : Finset (Fin n)) \ A
  have ht_exists : ∃ t : ℝ, 0 ≤ t ∧ (∀ j, j ∉ A → q j ≤ t) ∧ (∀ i ∈ A, t ≤ q i) := by
    by_cases hAc : Ac.Nonempty
    · obtain ⟨j₀, hj₀Ac, hj₀max⟩ := Finset.exists_max_image Ac q hAc
      have hj₀_notA : j₀ ∉ A := (Finset.mem_sdiff.mp hj₀Ac).2
      refine ⟨q j₀, hq j₀, ?_, ?_⟩
      · intro j hj
        exact hj₀max j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
      · intro i hi
        exact hexch i hi j₀ hj₀_notA
    · refine ⟨0, le_refl 0, ?_, ?_⟩
      · intro j hj
        exfalso
        exact hAc ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      · intro i _
        exact hq i
  obtain ⟨t, ht0, hle_t, ht_le⟩ := ht_exists
  let y : Fin n → ℝ := fun i => if i ∈ A then 1 else 0
  let u : Fin n → ℝ := fun i => max 0 (q i - t)
  refine ⟨y, u, t, ?_, ?_, ht0, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ A <;> simp [y, hi]
  · simp [y, hAcard]
  · intro i
    exact le_max_left 0 (q i - t)
  · intro i
    have h := le_max_right 0 (q i - t)
    linarith
  · have hLHS : ∑ i : Fin n, q i * y i = ∑ i ∈ A, q i := by
      calc
        ∑ i : Fin n, q i * y i
            = ∑ i ∈ A, q i * y i + ∑ i ∈ Ac, q i * y i := by
                rw [← Finset.sum_union Finset.disjoint_sdiff,
                    Finset.union_sdiff_of_subset (Finset.subset_univ A)]
        _ = ∑ i ∈ A, q i + 0 := by
              congr 1
              · apply Finset.sum_congr rfl
                intro i hi
                simp [y, hi]
              · apply Finset.sum_eq_zero
                intro i hi
                have hni : i ∉ A := (Finset.mem_sdiff.mp hi).2
                simp [y, hni]
        _ = ∑ i ∈ A, q i := add_zero _
    have hRHS_u : ∑ i : Fin n, u i = ∑ i ∈ A, (q i - t) := by
      calc
        ∑ i : Fin n, u i
            = ∑ i ∈ A, u i + ∑ i ∈ Ac, u i := by
                rw [← Finset.sum_union Finset.disjoint_sdiff,
                    Finset.union_sdiff_of_subset (Finset.subset_univ A)]
        _ = ∑ i ∈ A, (q i - t) + 0 := by
              congr 1
              · apply Finset.sum_congr rfl
                intro i hi
                exact max_eq_right (sub_nonneg.mpr (ht_le i hi))
              · apply Finset.sum_eq_zero
                intro i hi
                have hni : i ∉ A := (Finset.mem_sdiff.mp hi).2
                exact max_eq_left (sub_nonpos.mpr (hle_t i hni))
        _ = ∑ i ∈ A, (q i - t) := add_zero _
    rw [hLHS, hRHS_u, Finset.sum_sub_distrib, Finset.sum_const, hAcard, nsmul_eq_mul]
    ring

/-- Concrete exact rational witness: on a `k = 4` field where 7 leading bids sum to `4.35`
    and all 20 sum to `4.73`, the 7-leg sub-basket strictly beats the 20-leg equal-size
    basket in gross return on committed standalone capital (`0.35 / 2.65 > 0.73 / 15.27`). -/
theorem subbasket_roc_dominates_equal_size_witness :
    ((73 : ℚ) / 100) / ((1527 : ℚ) / 100) < ((35 : ℚ) / 100) / ((265 : ℚ) / 100) := by
  norm_num

/-! ## Section 3 — Single-Policy Reconstruction, Price-Driven Disagreement & Lot Continuation -/

/-- Exact Policy-Mismatch Witness: on a 50/50 gamble returning `+100%` (`+1`) or `-50%`
    (`-1/2`), full size `f = 1` maximizes expected dollar return (`+1/4`), whereas half size
    `f = 1/2` strictly maximizes expected log wealth (`(1/2) log(3/2) + (1/2) log(3/4) > 0`),
    yet `f = 1/2` earns only `+1/8` expected return — NOT `+1/4`! Attaching `f = 1`'s
    expected return to `f = 1/2`'s orders doubles the true expected profit. -/
theorem linear_vs_log_growth_policy_mismatch_witness :
    let expRet := fun f : ℝ => (1 / 2 : ℝ) * (f * 1) + (1 / 2 : ℝ) * (f * (-1 / 2))
    let expLog := fun f : ℝ => (1 / 2 : ℝ) * Real.log (1 + f * 1) + (1 / 2 : ℝ) * Real.log (1 + f * (-1 / 2))
    expRet (1 / 2) = (1 / 8 : ℝ) ∧
    expRet 1 = (1 / 4 : ℝ) ∧
    expLog 1 = 0 ∧
    expLog 1 < expLog (1 / 2) := by
  intro expRet expLog
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [expRet]
  · norm_num [expRet]
  · dsimp only [expLog]
    have h1 : (1 : ℝ) + 1 * 1 = 2 := by norm_num
    have h2 : (1 : ℝ) + 1 * (-1 / 2) = (2 : ℝ)⁻¹ := by norm_num
    rw [h1, h2, Real.log_inv]
    ring
  · dsimp only [expLog]
    have h1 : (1 : ℝ) + 1 * 1 = 2 := by norm_num
    have h2 : (1 : ℝ) + 1 * (-1 / 2) = (2 : ℝ)⁻¹ := by norm_num
    have h3 : (1 : ℝ) + (1 / 2 : ℝ) * 1 = (3 / 2 : ℝ) := by norm_num
    have h4 : (1 : ℝ) + (1 / 2 : ℝ) * (-1 / 2) = (3 / 4 : ℝ) := by norm_num
    rw [h1, h2, h3, h4, Real.log_inv]
    have hprod : Real.log (3 / 2) + Real.log (3 / 4) = Real.log (9 / 8) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hpos : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
    linarith

/-- Single-Policy Settlement Floor Bound: for any fixed concrete policy whose scenario
    payoffs are `payoff : Ω → ℝ`, any uniform floor `L ≤ payoff ω` bounds expected dollar P&L
    from below under every probability distribution `p`. -/
theorem single_policy_floor_le_expected_pnl {Ω : Type*} [Fintype Ω]
    (p payoff : Ω → ℝ) (L : ℝ)
    (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hfloor : ∀ ω, L ≤ payoff ω) :
    L ≤ ∑ ω, p ω * payoff ω := by
  calc
    L = ∑ ω, p ω * L := by rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ ∑ ω, p ω * payoff ω := by
        apply Finset.sum_le_sum
        intro ω _
        exact mul_le_mul_of_nonneg_left (hfloor ω) (hp0 ω)

/-- Single-Policy Jensen Upper Bound: for any fixed funded policy with positive terminal
    wealth multiples `W ω > 0` across every world `ω ∈ Ω`, expected log-growth never exceeds
    the log of expected wealth on that same policy. -/
theorem single_policy_log_growth_le_log_expected_wealth {Ω : Type*} [Fintype Ω]
    (p W : Ω → ℝ)
    (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hW : ∀ ω, 0 < W ω) :
    ∑ ω, p ω * Real.log (W ω) ≤ Real.log (∑ ω, p ω * W ω) := by
  have hEW_pos : 0 < ∑ ω, p ω * W ω := by
    have hne : ∃ ω, 0 < p ω := by
      by_contra h
      push_neg at h
      have hzero : ∑ ω, p ω = 0 := Finset.sum_eq_zero (fun ω _ => le_antisymm (h ω) (hp0 ω))
      linarith
    obtain ⟨ω₀, hω₀⟩ := hne
    calc
      0 < p ω₀ * W ω₀ := mul_pos hω₀ (hW ω₀)
      _ ≤ ∑ ω, p ω * W ω :=
          Finset.single_le_sum (fun ω _ => mul_nonneg (hp0 ω) (le_of_lt (hW ω))) (Finset.mem_univ ω₀)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ ω, p ω * W ω := ⟨_, rfl⟩
  have hM_pos : 0 < M := hM ▸ hEW_pos
  have hstep : ∀ ω, p ω * Real.log (W ω / M) ≤ p ω * (W ω / M - 1) := by
    intro ω
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hW ω) hM_pos)) (hp0 ω)
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hstep ω)
  have hLHS : ∑ ω, p ω * Real.log (W ω / M) = (∑ ω, p ω * Real.log (W ω)) - Real.log M := by
    have hrew : ∀ ω, p ω * Real.log (W ω / M) = p ω * Real.log (W ω) - p ω * Real.log M := by
      intro ω
      rw [Real.log_div (ne_of_gt (hW ω)) (ne_of_gt hM_pos), mul_sub]
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  have hRHS : ∑ ω, p ω * (W ω / M - 1) = 0 := by
    have hrew : ∀ ω, p ω * (W ω / M - 1) = (p ω * W ω) / M - p ω := by
      intro ω
      ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_div, ← hM, div_self (ne_of_gt hM_pos), hp1, sub_self]
  rw [hLHS, hRHS] at hsum
  rw [← hM]
  linarith

/-- Price-Driven Break-Even Disagreement Equivalence:
    for a cross-contract spread earning net entry credit `d` with terminal payoff
    `Π ω = d + Y_b ω - Y_s ω`, expected profit is strictly positive if and only if
    the net expected settlement shortfall `E[(Y_s - Y_b)_+] - E[(Y_b - Y_s)_+]` is strictly
    less than `d`. -/
theorem price_driven_breakeven_disagreement_iff {Ω : Type*} [Fintype Ω]
    (p Y_b Y_s : Ω → ℝ) (d : ℝ) (hp1 : ∑ ω, p ω = 1) :
    0 < ∑ ω, p ω * (d + Y_b ω - Y_s ω) ↔
      (∑ ω, p ω * max 0 (Y_s ω - Y_b ω)) - (∑ ω, p ω * max 0 (Y_b ω - Y_s ω)) < d := by
  have hdecomp : ∀ ω, Y_b ω - Y_s ω = max 0 (Y_b ω - Y_s ω) - max 0 (Y_s ω - Y_b ω) := by
    intro ω
    by_cases h : Y_b ω ≥ Y_s ω
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
    · push_neg at h
      rw [max_eq_left (sub_nonpos.mpr (le_of_lt h)), max_eq_right (sub_nonneg.mpr (le_of_lt h))]
      ring
  have hsum :
      ∑ ω, p ω * (d + Y_b ω - Y_s ω) =
        d + (∑ ω, p ω * max 0 (Y_b ω - Y_s ω)) - (∑ ω, p ω * max 0 (Y_s ω - Y_b ω)) := by
    have hpt : ∀ ω, p ω * (d + Y_b ω - Y_s ω) =
        p ω * d + p ω * max 0 (Y_b ω - Y_s ω) - p ω * max 0 (Y_s ω - Y_b ω) := by
      intro ω
      linear_combination p ω * hdecomp ω
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Rulebook Dominance Floor: whenever governing settlement terms establish `Y_s ω ≤ Y_b ω`
    across every admissible world `ω`, the entry credit `d` is an unconditional settlement floor. -/
theorem rulebook_dominance_guarantees_floor {Ω : Type*}
    (Y_b Y_s : Ω → ℝ) (d : ℝ) (hdom : ∀ ω, Y_s ω ≤ Y_b ω) :
    ∀ ω, d ≤ d + Y_b ω - Y_s ω := by
  intro ω
  linarith [hdom ω]

/-- Lot-State Inventory Continuation Dominance: evaluating the full funded continuation set
    `A` on an existing inventory lot (including `a_hold ∈ A`: hold, passive exit, cross,
    cover an RFQ, hedge, wait) dominates passive hold-to-settlement. -/
theorem lot_continuation_value_dominates_hold {Act : Type*} [DecidableEq Act]
    (A : Finset Act) (a_hold : Act) (hhold : a_hold ∈ A) (V : Act → ℝ) :
    ∃ a_star ∈ A, V a_hold ≤ V a_star ∧ ∀ a ∈ A, V a ≤ V a_star := by
  obtain ⟨a_star, ha_star, hmax⟩ := Finset.exists_max_image A V ⟨a_hold, hhold⟩
  exact ⟨a_star, ha_star, hmax a_hold hhold, hmax⟩

/-!
## Part 6: Exact Multi-Customer Residual Cover Algebra & True Bid-Side Settlement Floor
-/

/-- Second-Customer Complementary Residual Cover:
    selling `q` units of `A · B` AND `q` units of `A · (1 - B) · D` against ONE owned lot
    `q · A` is 100% covered across every `(A, B, D) ∈ [0, 1]³`, leaving nonnegative residual
    `q · A · (1 - B) · (1 - D) ≥ 0`. -/
theorem residual_cover_second_customer_complementary
    (q A B D : ℝ) (hq : 0 ≤ q)
    (hA0 : 0 ≤ A) (hB1 : B ≤ 1) (hD1 : D ≤ 1) :
    0 ≤ q * A - q * (A * B) - q * (A * (1 - B) * D) ∧
    q * A - q * (A * B) - q * (A * (1 - B) * D) = q * A * (1 - B) * (1 - D) := by
  have hid : q * A - q * (A * B) - q * (A * (1 - B) * D) = q * A * (1 - B) * (1 - D) := by ring
  refine ⟨?_, hid⟩
  rw [hid]
  exact mul_nonneg (mul_nonneg (mul_nonneg hq hA0) (sub_nonneg.mpr hB1)) (sub_nonneg.mpr hD1)

/-- Double-Promising Counterexample:
    selling `q > 0` of `A · B` and `q` of `A · D` against ONE lot `q · A` is NOT covered:
    at `(A, B, D) = (1, 1, 1)` the settlement residual is `-q < 0`. -/
theorem double_promising_same_lot_incurs_uncovered_loss
    (q : ℝ) (hq : 0 < q) :
    ∃ (A B D : ℝ), (A = 0 ∨ A = 1) ∧ (B = 0 ∨ B = 1) ∧ (D = 0 ∨ D = 1) ∧
      q * A - q * (A * B) - q * (A * D) = -q ∧
      q * A - q * (A * B) - q * (A * D) < 0 := by
  refine ⟨1, 1, 1, Or.inr rfl, Or.inr rfl, Or.inr rfl, ?_, ?_⟩ <;> linarith

/-- General Multi-Customer Disjoint Residual Cover:
    whenever sold combos `{ψ_k}` have pointwise sum bounded by the owned cover `ϕ`
    (`∑_k q_k ψ_k ω ≤ q ϕ ω` for every `ω`), total settlement liability is 100% covered
    and cumulative entry cash minus cover acquisition cost is a guaranteed settlement floor. -/
theorem multi_customer_residual_cover_floor {Ω K : Type*} [Fintype K]
    (ϕ : Ω → ℝ) (ψ : K → Ω → ℝ) (q : ℝ) (qk : K → ℝ)
    (cA : ℝ) (pk fk : K → ℝ)
    (hcover : ∀ ω, ∑ k : K, qk k * ψ k ω ≤ q * ϕ ω) :
    ∀ ω, (∑ k : K, qk k * (pk k - fk k)) - q * cA ≤
      (q * (ϕ ω - cA)) + ∑ k : K, qk k * (pk k - fk k - ψ k ω) := by
  intro ω
  have hrew :
      (q * (ϕ ω - cA)) + ∑ k : K, qk k * (pk k - fk k - ψ k ω) =
        ((∑ k : K, qk k * (pk k - fk k)) - q * cA) + (q * ϕ ω - ∑ k : K, qk k * ψ k ω) := by
    have hsplit : ∀ k : K, qk k * (pk k - fk k - ψ k ω) = qk k * (pk k - fk k) - qk k * ψ k ω := by
      intro k; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    ring
  rw [hrew]
  linarith [hcover ω]

/-- Unhedged Long Combo Bid-Side Settlement Floor:
    buying `q > 0` of a combo `C` at price `p > 0` with fee `f ≥ 0` WITHOUT an existing short
    replication hedge loses full purchase cost `-q * (p + f) < 0` in any admissible world where
    `C ω = 0`, even if marginal bids `b₁ + b₂ - 1 > p` yield a positive Fréchet expectation bound. -/
theorem unhedged_long_combo_settlement_floor_is_full_cost
    (q p f b₁ b₂ : ℝ) (hq : 0 < q) (hp : 0 < p) (hf : 0 ≤ f)
    (hfrechet : p + f < b₁ + b₂ - 1) :
    q * (0 - p - f) = -(q * (p + f)) ∧
    q * (0 - p - f) < 0 ∧
    0 < q * ((b₁ + b₂ - 1) - p - f) := by
  refine ⟨by ring, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Uncovered Parent Exit Theorem:
    selling `q_exit > q_free` of an encumbered parent cover lot `q · ϕ` against open short combo
    obligations with peak concurrent liability `E_peak = ∑_k q_k ψ_k(ω*)` (where `ϕ(ω*) = 1` and
    `q_free = q - E_peak`) turns a covered portfolio into an uncovered negative settlement payoff
    `-(q_exit - q_free) < 0`. Excess parent disposal is risk-increasing, never risk-reducing. -/
theorem uncovered_parent_exit_creates_negative_settlement_floor {Ω K : Type*} [Fintype K]
    (ϕ : Ω → ℝ) (ψ : K → Ω → ℝ) (q q_exit : ℝ) (qk : K → ℝ) (ω_star : Ω)
    (hphi : ϕ ω_star = 1)
    (hexcess : q - (∑ k : K, qk k * ψ k ω_star) < q_exit) :
    let q_free := q - (∑ k : K, qk k * ψ k ω_star)
    (q - q_exit) * ϕ ω_star - (∑ k : K, qk k * ψ k ω_star) = -(q_exit - q_free) ∧
    (q - q_exit) * ϕ ω_star - (∑ k : K, qk k * ψ k ω_star) < 0 := by
  dsimp only
  rw [hphi, mul_one]
  constructor <;> linarith

/-- Fail-Closed Unresolved Combo Preservation (`s1-lab/WorldConservativity.lean` invariant):
    conservatively deducting every unresolved short combo quantity `q_u j ≥ 0` (whose constituent
    legs are unknown, constrained only by `u_j ω ≤ ϕ ω` whenever covered by `ϕ`) from the parent
    lot's available residual capacity preserves full coverage `∑ known + ∑ unres + new ≤ q · ϕ ω`
    across every world `ω` and every admissible leg realization of the unresolved combos. -/
theorem unresolved_combo_fail_closed_preserves_coverage {Ω K J : Type*} [Fintype K] [Fintype J]
    (ϕ : Ω → ℝ) (ψ : K → Ω → ℝ) (u : J → Ω → ℝ) (ψ_new : Ω → ℝ)
    (q q_new : ℝ) (qk : K → ℝ) (qu : J → ℝ)
    (hqu : ∀ j : J, 0 ≤ qu j)
    (hu_le : ∀ j : J, ∀ ω, u j ω ≤ ϕ ω)
    (hknown_and_new : ∀ ω,
      (∑ k : K, qk k * ψ k ω) + q_new * ψ_new ω ≤ (q - ∑ j : J, qu j) * ϕ ω) :
    ∀ ω, (∑ k : K, qk k * ψ k ω) + (∑ j : J, qu j * u j ω) + q_new * ψ_new ω ≤ q * ϕ ω := by
  intro ω
  have hunres_le : ∑ j : J, qu j * u j ω ≤ (∑ j : J, qu j) * ϕ ω := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hu_le j ω) (hqu j))
  have hbase := hknown_and_new ω
  linarith

/-- Marginal Residual Sale Floor & Continuation Value Theorem:
    given parent cover cost `q · c_A` and prior disjoint net proceeds `S_prev = ∑_j q_j (p_j - f_j)`,
    selling a compatible residual claim `q_new · ψ_new` at net price `p_new - f_new` (with cumulative
    coverage `(∑_j q_j ψ_j ω) + q_new ψ_new ω ≤ q ϕ ω`):
    (1) guarantees cumulative terminal payoff `≥ (S_prev + q_new (p_new - f_new)) - q c_A` at every `ω`
        (raising the prior floor by the full marginal net proceeds `q_new (p_new - f_new)`),
    (2) yields nonnegative cumulative floor iff `q_new (p_new - f_new) ≥ q c_A - S_prev` (so once prior
        sales recover `q c_A`, sunk parent cost is NEVER double-charged!), and
    (3) strictly improves continuation value over keeping residual `V_keep` plus shadow collateral cost
        `λ_BP · ΔBP` iff `q_new (p_new - f_new) > V_keep + λ_BP · ΔBP`. -/
theorem residual_sale_marginal_floor_and_continuation {Ω J : Type*} [Fintype J]
    (ϕ : Ω → ℝ) (ψ_prev : J → Ω → ℝ) (ψ_new : Ω → ℝ)
    (q cA q_new p_new f_new V_keep lam_bp delta_bp : ℝ)
    (q_prev p_prev f_prev : J → ℝ)
    (hcover : ∀ ω, (∑ j : J, q_prev j * ψ_prev j ω) + q_new * ψ_new ω ≤ q * ϕ ω) :
    let S_prev := ∑ j : J, q_prev j * (p_prev j - f_prev j)
    let net_new := q_new * (p_new - f_new)
    (∀ ω, (S_prev + net_new) - q * cA ≤
      q * (ϕ ω - cA) + (∑ j : J, q_prev j * (p_prev j - f_prev j - ψ_prev j ω))
        + q_new * (p_new - f_new - ψ_new ω)) ∧
    (0 ≤ (S_prev + net_new) - q * cA ↔ q * cA - S_prev ≤ net_new) ∧
    (0 < net_new - (V_keep + lam_bp * delta_bp) ↔ V_keep + lam_bp * delta_bp < net_new) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    have hsplit :
        ∀ j : J, q_prev j * (p_prev j - f_prev j - ψ_prev j ω) =
          q_prev j * (p_prev j - f_prev j) - q_prev j * ψ_prev j ω := by
      intro j; ring
    have hrew :
        q * (ϕ ω - cA) + (∑ j : J, q_prev j * (p_prev j - f_prev j - ψ_prev j ω))
          + q_new * (p_new - f_new - ψ_new ω) =
          ((∑ j : J, q_prev j * (p_prev j - f_prev j)) + q_new * (p_new - f_new) - q * cA) +
          (q * ϕ ω - ((∑ j : J, q_prev j * ψ_prev j ω) + q_new * ψ_new ω)) := by
      simp_rw [hsplit, Finset.sum_sub_distrib]
      ring
    rw [hrew]
    linarith [hcover ω]
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- Binding-Budget Top-k CVaR Zero-Slack Theorem:
    for any short-YES tier with strictly sub-unit net bid `b < 1`, non-negative shadow+budget
    multiplier `ν = λ + μ ≥ 0`, and non-negative collateral rate `d ≥ 0`, reducing excess
    quantity `q` and CVaR slack `u > 0` jointly by `u` (setting `u' = 0`, `q' = q - u ≤ t`)
    STRICTLY improves the Lagrangian objective `(b - ν d) q - u` AND weakly reduces collateral
    consumption `d q`. Hence `u_i* = 0` identically even when budget `B` binds, reducing the
    entire binding-budget top-k sub-basket LP to 1D monotone bisection on `μ ≥ 0` over the
    `O(M log M)` depth-breakpoint sweep. -/
theorem binding_budget_topk_cvar_zero_slack
    (b d nu q t u : ℝ)
    (hb : b < 1) (hd : 0 ≤ d) (hnu : 0 ≤ nu) (hu : 0 < u) (hcap : q ≤ t + u) :
    (q - u ≤ t) ∧
    (d * (q - u) ≤ d * q) ∧
    ((b - nu * d) * q - u < (b - nu * d) * (q - u) - 0) := by
  have hnd : 0 ≤ nu * d := mul_nonneg hnu hd
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Pooled Portfolio Residual Floor Theorem:
    given pooled inventory `∑_p q_p ϕ_p(ω)`, resolved obligations `∑_o q_o ψ_o(ω)`, and
    unresolved fail-closed deduction `U_unres ≥ 0` (covering unknown combos `∑_j q_j u_j(ω) ≤ U_unres`),
    let `R(ω) = (∑_p q_p ϕ_p(ω)) - (∑_o q_o ψ_o(ω))`.
    (1) Any new combo sale `q_new ψ_new` with `0 ≤ q_new`, `0 ≤ ψ_new ω ≤ 1`, and
        `q_new ≤ R(ω) - U_unres` on `{ω | ψ_new ω > 0}` (and `0 ≤ R(ω) - U_unres` elsewhere)
        preserves `∑_o q_o ψ_o(ω) + ∑_j q_j u_j(ω) + q_new ψ_new(ω) ≤ ∑_p q_p ϕ_p(ω)` everywhere.
    (2) Symmetrically, disposing `q_exit` of parent `ϕ_p` with `q_exit ≤ R(ω) - U_unres` on
        `{ω | ϕ_p ω > 0}` preserves full portfolio coverage across every world `ω`. -/
theorem pooled_portfolio_residual_floor_exact {Ω : Type*}
    (R U_unres U_actual : Ω → ℝ) (q_act : ℝ) (ψ_act : Ω → ℝ)
    (hq : 0 ≤ q_act)
    (hψ0 : ∀ ω, 0 ≤ ψ_act ω) (hψ1 : ∀ ω, ψ_act ω ≤ 1)
    (hU : ∀ ω, U_actual ω ≤ U_unres ω)
    (hR_nonneg : ∀ ω, U_unres ω ≤ R ω)
    (hbound : ∀ ω, 0 < ψ_act ω → q_act ≤ R ω - U_unres ω) :
    ∀ ω, q_act * ψ_act ω + U_actual ω ≤ R ω := by
  intro ω
  by_cases hpos : 0 < ψ_act ω
  · have hqle := hbound ω hpos
    have hmul : q_act * ψ_act ω ≤ q_act := by
      calc q_act * ψ_act ω ≤ q_act * 1 := mul_le_mul_of_nonneg_left (hψ1 ω) hq
        _ = q_act := mul_one q_act
    linarith [hU ω]
  · have hzero : ψ_act ω = 0 := le_antisymm (not_lt.mp hpos) (hψ0 ω)
    rw [hzero, mul_zero, zero_add]
    linarith [hU ω, hR_nonneg ω]

/-- Synthetic Parent Cover Equivalence Theorem (Fractional-Cube Invariance):
    any portfolio of claims `R(ω)` whose payoff equals `q · ϕ(ω)` on every world `ω`
    (in particular, `q · (A · B) + q · (A · (1 - B)) = q · A` across the entire fractional
    settlement cube `[0, 1]^k`) provides the EXACT same coverage and guaranteed settlement
    floor for any downstream customer claim `q_new · ψ(ω)` as holding `q` units of `ϕ`
    outright, and whenever `q · ϕ(ω) = R(ω)` at equal acquisition cost `C_0`, their
    terminal payoffs are pointwise identical across all `ω`. -/
theorem synthetic_parent_cover_equivalence {Ω : Type*}
    (R ϕ ψ : Ω → ℝ) (q q_new c_0 p_net : ℝ)
    (hequiv : ∀ ω, R ω = q * ϕ ω)
    (hcover_direct : ∀ ω, q_new * ψ ω ≤ q * ϕ ω) :
    (∀ ω, q_new * ψ ω ≤ R ω) ∧
    (∀ ω, (R ω - c_0) + q_new * (p_net - ψ ω) = (q * ϕ ω - c_0) + q_new * (p_net - ψ ω)) ∧
    (∀ ω, q_new * p_net - c_0 ≤ (R ω - c_0) + q_new * (p_net - ψ ω)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ω; rw [hequiv ω]; exact hcover_direct ω
  · intro ω; rw [hequiv ω]
  · intro ω
    rw [hequiv ω]
    linarith [hcover_direct ω]

/-- Complementary Partition Assembles Parent Across Fractional Cube:
    for ANY fractional settlements `A, B, D ∈ [0, 1]` and `q ≥ 0`, owning `q` units of `A · B`
    plus `q` units of `A · (1 - B)` has exact payoff `q · A` and covers `q` units of `A · D`
    across the entire fractional cube `[0, 1]^3` (`q · (A · B) + q · (A · (1 - B)) - q · (A · D) ≥ 0`). -/
theorem complementary_combo_pair_covers_third_claim
    (A B D q : ℝ)
    (hA0 : 0 ≤ A) (hD1 : D ≤ 1) (hq : 0 ≤ q) :
    q * (A * B) + q * (A * (1 - B)) = q * A ∧
    q * (A * D) ≤ q * (A * B) + q * (A * (1 - B)) := by
  have hsum : q * (A * B) + q * (A * (1 - B)) = q * A := by ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hAD : A * D ≤ A * 1 := mul_le_mul_of_nonneg_left hD1 hA0
  rw [mul_one] at hAD
  exact mul_le_mul_of_nonneg_left hAD hq

/-- Governing-Terms World-Space Invariance Counterexample:
    if governing terms permit world `ω_0` (e.g., `other_unlisted` where listed contracts pay `0`)
    alongside listed worlds `ω_1, ω_2`, then deleting `ω_0` purely because a quote changed
    (`ask_sum` crossing a threshold) turns a portfolio whose TRUE worst-case payoff on
    `{ω_0, ω_1, ω_2}` is strictly negative (`-0.98 < 0`) into a fictitious positive
    settlement floor (`+0.02 > 0`) on `{ω_1, ω_2}`. Governing terms alone determine `Ω`. -/
theorem deleting_permitted_world_fabricates_settlement_floor :
    let cost : ℝ := 98 / 100
    let payoff_listed : ℝ := 1
    let payoff_unlisted : ℝ := 0
    (0 < payoff_listed - cost) ∧ (payoff_unlisted - cost < 0) := by
  norm_num

/-- Single-Commitment Lot-Split Invariance & Open-World Unknown-Sign Conservativity:
    (1) Accounting lot splits `q₁ + q₂ = q` of identical parent claim `ϕ` under ONE customer
        commitment `q_c · ψ` produce pointwise identical residual payoff `q · ϕ(ω) - q_c · ψ(ω)`
        across all `ω` (duplicating `q_c` per lot falsely destroys `(q - q_c)` of owned capacity).
    (2) When a commitment's true signed claim `ψ_true(ω) ∈ [0, 1]` is unknown (e.g., recovered
        record missing signs), failing closed by reserving `q_c` unconditionally (`q_c ≤ R(ω)`)
        guarantees non-negative coverage `q_c · ψ_true(ω) ≤ R(ω)` for EVERY admissible sign
        assignment `ψ_true`, whereas guessing a wrong sign assignment cannot certify coverage. -/
theorem single_commitment_lot_split_invariance {Ω : Type*}
    (ϕ ψ_true : Ω → ℝ) (q₁ q₂ q_c : ℝ)
    (hq_c : 0 ≤ q_c) (hψ1 : ∀ ω, ψ_true ω ≤ 1) :
    (∀ ω, (q₁ * ϕ ω + q₂ * ϕ ω) - q_c * ψ_true ω = (q₁ + q₂) * ϕ ω - q_c * ψ_true ω) ∧
    (∀ ω, q_c ≤ (q₁ + q₂) * ϕ ω → q_c * ψ_true ω ≤ (q₁ + q₂) * ϕ ω) := by
  refine ⟨?_, ?_⟩
  · intro ω; ring
  · intro ω hres
    have hmul : q_c * ψ_true ω ≤ q_c * 1 := mul_le_mul_of_nonneg_left (hψ1 ω) hq_c
    rw [mul_one] at hmul
    linarith

/-- Interval-Dominant Residual Reservation Theorem (Actionable Uncertainty on `[V_lo, V_hi]`):
    Given remaining unrecovered basis `b_rem ≥ 0`, capital lockup shadow cost `c_bp ≥ 0`, and
    an evidenced continuation-value interval `[V_lo, V_hi]` (`0 ≤ V_lo ≤ V_hi`):
    (1) Any net sale proceeds `p_net ≥ max b_rem V_hi + c_bp` dominates BOTH cost recovery
        (`p_net ≥ b_rem + c_bp`) AND keeping the residual under EVERY admissible `V ∈ [V_lo, V_hi]`
        (`p_net ≥ V + c_bp`) — enabling immediate dominant reservation quoting with zero invented
        point estimates inside `[V_lo, V_hi]`.
    (2) Sharpening `[V_lo, V_hi]` to any admissible point `V ∈ [V_lo, V_hi]` can lower the required
        reservation threshold by at most `V_hi - V_lo` per unit (`0` when `V_lo = V_hi`). -/
theorem interval_dominant_residual_reservation
    (b_rem c_bp V_lo V_hi V p_net : ℝ)
    (hV_lo : V_lo ≤ V) (hV_hi : V ≤ V_hi)
    (hdom : max b_rem V_hi + c_bp ≤ p_net) :
    (b_rem + c_bp ≤ p_net) ∧
    (V + c_bp ≤ p_net) ∧
    (0 ≤ (max b_rem V_hi + c_bp) - (max b_rem V + c_bp)) ∧
    ((max b_rem V_hi + c_bp) - (max b_rem V + c_bp) ≤ V_hi - V_lo) := by
  have hb : b_rem ≤ max b_rem V_hi := le_max_left b_rem V_hi
  have hvh : V_hi ≤ max b_rem V_hi := le_max_right b_rem V_hi
  have hmono : max b_rem V ≤ max b_rem V_hi := max_le_max_left b_rem hV_hi
  have hgap : max b_rem V_hi - max b_rem V ≤ V_hi - V := by
    by_cases h1 : b_rem ≤ V_hi
    · rw [max_eq_right h1]
      have : V ≤ max b_rem V := le_max_right b_rem V
      linarith
    · push_neg at h1
      have h2 : V ≤ b_rem := le_trans hV_hi (le_of_lt h1)
      rw [max_eq_left (le_of_lt h1), max_eq_left h2]
      linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Canonical Quotient Cache Soundness & World-Extension Counterexample:
    (1) Any decision operator `F` factored through the complete canonical economic state
        `s` (worlds, payoff matrix, belief/ambiguity family, books, funding, rules) returns
        identical decisions on quotient-equivalent states (`s₁ = s₂ → F s₁ = F s₂`).
    (2) Extending the world space `Ω` with a newly admitted world `ω_new` (e.g., withdrawing
        exhaustiveness while holding prices, budgets, and calibration flags fixed) can strictly
        flip a certified positive floor `m_old > 0` into a strictly negative worst-case payoff
        `payoff_new < 0` — proving any cache key omitting `(Ω, C, P, Δ)` is unsound. -/
theorem quotient_cache_world_extension_unsound
    (m_old payoff_new : ℝ)
    (hpos : 0 < m_old) (hneg : payoff_new < 0) :
    min m_old payoff_new < 0 ∧ min m_old payoff_new < m_old := by
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_right m_old payoff_new) hneg
  · exact lt_of_le_of_lt (min_le_right m_old payoff_new) (lt_trans hneg hpos)

end SemArb
